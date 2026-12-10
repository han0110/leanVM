//! WHIR with affine folds and masked lanes: the opening of one weighted claim on a committed stack.

use lean_pcs_verifier::ZkLevel;
use pcs::{Dense, ProverData, dot_par, fold_rounds, induce_basis, sample_queries, x_at};
use primitives::field::{F128, dot, powers};
use primitives::multilinear::{eq_table, product_sumcheck};
use primitives::transcript::ProverState;
use rand::{CryptoRng, Rng};
use verifier::{FOLD_GRINDING_BITS, OOD_GRINDING_BITS, QUERY_GRINDING_BITS};

use crate::vendor::whir::commit_ext;
use crate::whir_lanes::{MaskedLaneRounds, lane_parity, mask_cells, mask_sum};

/// Elements a task of a parallel pass takes.
const CHUNK: usize = 1 << 12;

/// The lanes of a level after level 0 as [`Dense`] holds them, coefficient `c` of lane `u` at `c 2^fold + u`: `p` and
/// `pad`, then from `rho` on the mask cells, uniform seeds, and zeros up to `2^kbar` coefficients.
fn level_lanes(mut p: Vec<F128>, pad: F128, zk_level: &ZkLevel, rng: &mut impl CryptoRng) -> Vec<F128> {
    let (fold, rho, cols) = (zk_level.fold, zk_level.rho(), zk_level.lane_cols());
    let cells = mask_cells(rng, fold, zk_level.last);
    p.push(pad);
    assert!(p.len() <= rho << fold, "the carried message and its pad fit the lanes");
    p.resize(rho << fold, F128::ZERO);
    p.extend((0..4).flat_map(|q| cells.iter().map(move |cells| cells[q])));
    p.resize(cols << fold, F128::ZERO);
    for (u, c) in (0..1 << fold).flat_map(|u| (rho + 4..cols).map(move |c| (u, c))) {
        p[(c << fold) + u] = rng.random();
    }
    p.resize(1 << (zk_level.kbar() + fold), F128::ZERO);
    p
}

/// Prove the weighted claim `<W, f>` on the stack `f` committed in `committed`, `level0` holding its lanes and the
/// weight `W` as terms. The caller has bound the commitment and every claim the weight batches.
pub(crate) fn open(
    ps: &mut ProverState,
    levels: &[ZkLevel],
    mut level0: MaskedLaneRounds,
    committed: ProverData,
    rng: &mut impl CryptoRng,
) {
    fold_rounds(ps, &mut level0, 0, levels[0].fold);
    // `p`: the folded lane `P`; `w`: the weight over its coefficients below `rho` and its mask coefficients.
    let (mut p, mut w) = level0.finish();
    let mut oracle = committed;
    let mut sigma_star = Vec::new();
    for (level, zk_level) in levels.iter().enumerate() {
        if level > 0 {
            let mut dense = Dense {
                f: p,
                w,
                stride: 1 << zk_level.fold,
            };
            fold_rounds(ps, &mut dense, level, zk_level.fold);
            (p, w) = (dense.f, dense.w);
        }
        let (mu, k) = (zk_level.kbar(), zk_level.k());
        let block_len = oracle.block_len();

        if zk_level.last {
            let _span = tracing::info_span!("Final level").entered();
            let xp: Vec<F128> = (0..k).map(|c| x_at(&p, c)).collect();
            ps.add_scalars(&[dot(&w, &sigma_star[..w.len()]), dot(&w, &xp[..w.len()])]);
            ps.grind(FOLD_GRINDING_BITS);
            let (alpha_star, beta_star) = (ps.sample(), ps.sample());
            let mut answer: Vec<F128> = (0..k)
                .map(|c| sigma_star[c] + alpha_star * p.get(c).copied().unwrap_or(F128::ZERO) + beta_star * xp[c])
                .collect();
            ps.add_scalars(&answer);
            ps.grind(QUERY_GRINDING_BITS);
            let queries = sample_queries(ps, block_len, zk_level.queries);
            ps.add_merkle_opening(oracle.open(&queries));
            answer.resize(1 << mu, F128::ZERO);
            w.resize(1 << mu, F128::ZERO);
            tracing::info_span!("Tail").in_scope(|| product_sumcheck(ps, answer, w, 1, F128::ONE));
            return;
        }

        // (commit) The next level's lanes are its message, with `sigma*` beside them at the last level.
        let next_zk_level = &levels[level + 1];
        let pad = rng.random();
        if next_zk_level.last {
            sigma_star = (0..next_zk_level.k()).map(|_| rng.random()).collect();
            sigma_star.resize(1 << next_zk_level.kbar(), F128::ZERO);
        }
        let mut message = level_lanes(p, pad, next_zk_level, rng);
        let (n_lanes, rho) = (1 << next_zk_level.fold, next_zk_level.rho());
        let next = tracing::info_span!("Commit", level = level + 1).in_scope(|| match next_zk_level.last {
            false => commit_ext(&message, 2 * n_lanes, next_zk_level),
            true => {
                let rows = message.chunks_exact(n_lanes).zip(&sigma_star);
                let message: Vec<F128> = rows.flat_map(|(row, s)| row.iter().chain([s])).copied().collect();
                commit_ext(&message, 2 * n_lanes + 2, next_zk_level)
            }
        });
        ps.add_root(&next.root());
        ps.add_scalar(mask_sum(next_zk_level.fold, rho, 1, |u, c| message[c * n_lanes + u]));

        // (ood) The message's value at a point the next level's list is bound by, the pad under `pad_weight`.
        // The pad hides the value only under a nonzero weight. A verifier accepts any passing nonce, so the prover
        // grinds on while `pad_weight` is in `K`.
        let pad_weight = ps.grind_sample(OOD_GRINDING_BITS, |c| c.to_limbs()[1] != 0);
        let eq = eq_table(&ps.sample_vec(mu));
        ps.add_scalar(dot_par(&message[..k], &eq[..k]) + pad_weight * pad);

        // (query) The queries and lambda, one message; then the oracle's rows there.
        ps.grind(QUERY_GRINDING_BITS);
        let queries = sample_queries(ps, block_len, zk_level.queries);
        let lambda = ps.sample();
        ps.add_merkle_opening(oracle.open(&queries));
        oracle = next;

        // (next level) `W = lambda W + lambda^2 (eq(z, .) + pad_weight e_k) + sum_q lambda^(q+3) W_(x_q)` and the masks'.
        let points: Vec<usize> = queries.iter().map(|&q| block_len + q).collect();
        let scalars = &powers(lambda, queries.len() + 3)[3..];
        let induced = tracing::info_span!("Induce", level).in_scope(|| induce_basis(mu, &points, scalars));
        let lambda2 = lambda * lambda;
        w.resize((rho + 4) * n_lanes, F128::ZERO);
        parallel::chunks_mut(&mut w[..k], CHUNK, |i, w| {
            let at = i * CHUNK;
            for (j, w) in w.iter_mut().enumerate() {
                *w = lambda * *w + lambda2 * eq[at + j] + induced[at + j];
            }
        });
        w[k] = lambda2 * pad_weight;
        for u in 0..n_lanes {
            (w[(rho + 1) * n_lanes + u], w[(rho + 3) * n_lanes + u]) = (F128::ONE, lane_parity(u));
        }
        message.truncate(next_zk_level.lane_cols() * n_lanes);
        p = message;
    }
}

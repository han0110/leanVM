//! The commitment to a stack and its opening: every point claim on the committed stack in one masked WHIR opening.
//! Lane `u` of level 0 holds block `u` of the stack, the mask cells as two `K` limbs and, in the oracle, uniform seeds.

use lean_pcs_verifier::{PointClaim, ZkLevel, in_oracle, statement_scalars, zk_levels};
use pcs::{LaneRounds, Lanes, ProverData, StackClaim, initial_basis};
use primitives::field::{F64, F128, powers};
use primitives::multilinear::mle_eval_par;
use primitives::transcript::ProverState;
use rand::{CryptoRng, Rng};
use verifier::{BATCH_GRINDING_BITS, Digest, E, MAX_STACKED_CLAIMS, OOD_GRINDING_BITS};

use crate::whir_lanes::{MaskedLaneRounds, mask_cells, mask_sum};
use crate::{vendor, whir};

/// A committed stack: its levels, the lanes of level 0, the oracle and the OOD sample's claim, which [`open`] takes last.
pub struct Committed {
    levels: Vec<ZkLevel>,
    lanes: Vec<F64>,
    prover_data: ProverData,
    ood: StackClaim,
}

/// Commit to the `2^log_n`-word stack whose lane blocks that carry data are `stack` at rate `2^-log_inv_rate`, send
/// the root, and take the OOD sample. Zero knowledge needs fresh randomness from `rng` that no other call uses.
pub fn commit(
    ps: &mut ProverState,
    stack: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    rng: &mut impl CryptoRng,
) -> Committed {
    let levels = zk_levels(log_n, log_inv_rate).expect("a shape of the table");
    let zk_level = &levels[0];
    let (fold, rho, cols) = (zk_level.fold, zk_level.rho(), zk_level.lane_cols());
    let nrows = stack.len() / rho;
    assert!(
        stack.len() == nrows * rho && (1..=1 << fold).contains(&nrows) && rho == 1 << zk_level.kappa,
        "the stack is whole lane blocks"
    );
    let cells = mask_cells(rng, fold, false);
    let mut lanes = parallel::filled(cols << fold, F64::ZERO);
    parallel::chunks_mut(&mut lanes, cols, |u, lane| {
        if let Some(block) = stack.get(u * rho..(u + 1) * rho) {
            lane[..rho].copy_from_slice(block);
        }
        for (q, word) in lane[rho..rho + 8].iter_mut().enumerate() {
            *word = F64(cells[u][q % 4].to_limbs()[q / 4]);
        }
    });
    for u in (0..1 << fold).filter(|&u| in_oracle(fold, nrows, u)) {
        lanes[u * cols + rho + 8..(u + 1) * cols].fill_with(|| rng.random());
    }
    let prover_data = vendor::whir::commit(&lanes, zk_level, nrows);
    ps.add_root(&prover_data.root());
    ps.grind(OOD_GRINDING_BITS);
    let low_point = ps.sample_vec(log_n);
    ps.add_scalar(tracing::info_span!("OOD").in_scope(|| mle_eval_par(stack, &low_point)));
    Committed {
        levels,
        lanes,
        prover_data,
        ood: StackClaim { offset: 0, low_point },
    }
}

/// Open the committed stack at every point claim, then the OOD sample's. The caller has bound the commitment and every
/// claim's slice and value in the transcript. Zero knowledge needs fresh randomness from `rng` that no other call uses.
pub fn open(ps: &mut ProverState, committed: Committed, point_claims: &[StackClaim], rng: &mut impl CryptoRng) {
    let point_claims = [point_claims, &[committed.ood]].concat();
    let zk_level = &committed.levels[0];
    let (rho, cols, log_n) = (zk_level.rho(), zk_level.lane_cols(), zk_level.kappa + zk_level.fold);
    for StackClaim { offset, low_point } in &point_claims {
        let len = 1 << low_point.len();
        assert!(
            offset.is_multiple_of(len) && offset + len <= 1 << log_n,
            "every claim is an aligned slice of the stack"
        );
    }
    // The mask takes one of the batched claims.
    assert!(point_claims.len() < MAX_STACKED_CLAIMS);
    ps.add_scalar(mask_sum(zk_level.fold, rho, 2, |u, c| {
        F128::from(committed.lanes[u * cols + c])
    }));
    ps.grind(BATCH_GRINDING_BITS);
    let lambdas = &powers(ps.sample(), point_claims.len() + 1)[1..];
    let (terms, a) =
        tracing::info_span!("Basis").in_scope(|| initial_basis(log_n, zk_level.kappa, &point_claims, lambdas, 0, &[]));
    let level0 = MaskedLaneRounds {
        rounds: LaneRounds {
            terms,
            a,
            lanes: Lanes::Stack {
                words: committed.lanes,
                len: cols,
            },
            p: Vec::new(),
            pxf: Vec::new(),
        },
        rho,
        alpha_sum: F128::ZERO,
    };
    whir::open(ps, &committed.levels, level0, committed.prover_data, rng);
}

/// The proof of the point claims of `stack` as `lean_pcs_verifier::verify_point_claims` reads it, with the claims:
/// [`commit`], the statement's scalars, [`open`], and the proof bytes without those scalars.
pub fn prove_point_claims(
    stack: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    point_claims: &[StackClaim],
    rng: &mut impl CryptoRng,
) -> (Vec<u8>, Vec<PointClaim>) {
    let nrows = stack.len() >> zk_levels(log_n, log_inv_rate).expect("a shape of the table")[0].kappa;
    let iv = Digest::from_halves(E::new(log_n as u64, log_inv_rate as u64), E::new(nrows as u64, 0));
    let mut ps = ProverState::new(iv.words(), [0; 4]);
    let committed = commit(&mut ps, stack, log_n, log_inv_rate, rng);
    let at = |i: usize| i.min(stack.len());
    let claims: Vec<PointClaim> = point_claims
        .iter()
        .map(|StackClaim { offset, low_point }| PointClaim {
            offset: *offset,
            point: low_point.iter().map(|&p| E::from(p)).collect(),
            value: E::from(mle_eval_par(
                &stack[at(*offset)..at(offset + (1 << low_point.len()))],
                low_point,
            )),
        })
        .collect();
    let scalars: Vec<F128> = statement_scalars(&claims).into_iter().map(F128::from).collect();
    ps.add_scalars(&scalars);
    open(&mut ps, committed, point_claims, rng);
    let proof = ps.into_proof();
    ([&proof[..64], &proof[64 + 16 * scalars.len()..]].concat(), claims)
}

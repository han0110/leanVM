//! Zero-knowledge WHIR opening.

use std::iter;

use verifier::{
    Digest, E, FOLD_GRINDING_BITS, FoldRound, INITIAL_FOLDING_FACTOR, K, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE,
    MIN_STACKED_LOG, OOD_GRINDING_BITS, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG, RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR, Subspace, Transcript, VerifierError, eq_eval,
    ext_row, fold_row, multilinear_eval, novel_eval, powers, require, sample_queries, selector_point, sumcheck,
};

/// The largest stack size `log_n` of the table.
pub const MAX_ZK_STACKED_LOG: usize = 32;

/// `formal/lean_pcs/LeanPcs/Params/Table.lean`, pinned by the test `whir_table`.
#[rustfmt::skip]
const ZK_WHIR_QUERIES: [[&[usize]; MAX_ZK_STACKED_LOG - MIN_STACKED_LOG + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[229,63,44], &[229,63,44], &[230,63,44], &[230,63,44], &[223,59,41,44], &[220,57,37,36], &[219,56,34,31], &[218,55,33,27], &[218,55,32,26,27], &[218,55,32,24,24], &[218,55,32,23,21], &[218,55,32,23,20], &[218,55,32,23,19,19], &[218,55,32,23,19,18], &[218,55,32,23,18,17], &[218,55,32,23,18,16], &[218,55,32,23,18,16,16]],
    [&[111,47,36], &[111,47,36], &[111,47,36], &[111,47,36], &[110,46,34,36], &[109,45,31,31], &[109,44,30,27], &[109,44,29,24], &[109,44,28,23,24], &[109,44,28,22,21], &[109,44,28,21,19], &[109,44,28,21,18], &[109,44,28,21,18,18], &[109,44,28,21,17,17], &[109,44,28,21,17,16], &[109,44,28,21,17,16], &[109,44,28,21,17,15,15]],
    [&[73,39,31], &[73,39,31], &[73,39,31], &[73,39,31], &[73,38,29,31], &[73,37,27,27], &[73,37,26,24], &[73,37,26,22], &[73,37,25,21,21], &[73,37,25,20,19], &[73,37,25,20,18], &[73,37,25,19,17], &[73,37,25,19,17,17], &[73,37,25,19,17,16], &[73,37,25,19,16,15], &[73,37,25,19,16,15], &[73,37,25,19,16,15,15]],
    [&[55,33,27], &[55,33,27], &[55,33,27], &[55,33,27], &[55,32,26,27], &[55,32,24,24], &[55,32,23,21], &[55,32,23,20], &[55,32,23,19,19], &[55,32,23,19,18], &[55,32,23,18,17], &[55,32,23,18,16], &[55,32,23,18,16,16], &[55,32,23,18,16,15], &[55,32,23,18,16,15], &[55,32,23,18,16,15], &[55,32,23,18,16,15,14]],
];

/// One level of the opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLevel {
    /// `l_i`: the lane variables.
    pub fold: usize,
    pub log_inv_rate: usize,
    /// `kappa_i`: the message variables after the folds.
    pub kappa: usize,
    /// The length of a lane of the carried message.
    pub rows: usize,
    /// `m_i`: the coefficients of a lane's mask block.
    pub mask: usize,
    pub queries: usize,
    pub last: bool,
}

impl ZkLevel {
    /// The part of a lane from the mask block on.
    fn window(&self) -> usize {
        self.mask + self.queries + 1 + self.fold + usize::from(self.last)
    }

    /// `rho_i`: the index of the first mask coefficient.
    pub fn rho(&self) -> usize {
        self.rows.next_multiple_of(self.window().next_power_of_two())
    }

    /// `k_i`: the lane length.
    pub fn k(&self) -> usize {
        self.rho() + self.window()
    }

    /// The coefficient variables of a weight of the level.
    pub fn kbar(&self) -> usize {
        self.k().next_power_of_two().trailing_zeros() as usize
    }

    /// The coefficients of a lane before the folds.
    pub fn lane_cols(&self) -> usize {
        self.rho() + self.mask + self.queries + 1
    }

    /// The domain is the coset `e_depth + U_depth`.
    pub fn depth(&self) -> usize {
        self.kappa + self.log_inv_rate
    }
}

/// The levels of a stack of `2^log_n` words at the rate `2^-log_inv_rate`, `None` outside the table.
pub fn zk_levels(log_n: usize, log_inv_rate: usize) -> Option<Vec<ZkLevel>> {
    let queries = ZK_WHIR_QUERIES
        .get(log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?)?
        .get(log_n.checked_sub(MIN_STACKED_LOG)?)?;
    // `kappa_0 >= 13`.
    let first = INITIAL_FOLDING_FACTOR.min(log_n - 13);
    let mut folds = vec![first];
    let mut log_inv_rates = vec![log_inv_rate];
    let mut remaining = log_n - first;
    while remaining > RESIDUAL_MAX_LOG {
        // `R_1 = R_0 + 3`.
        let reduction = if folds.len() == 1 {
            first - (INITIAL_FOLDING_FACTOR - RS_DOMAIN_INITIAL_REDUCTION_FACTOR)
        } else {
            RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
        };
        log_inv_rates.push(log_inv_rates[log_inv_rates.len() - 1] + folds[folds.len() - 1] - reduction);
        let fold = SUBSEQUENT_FOLDING_FACTOR.min(remaining);
        remaining -= fold;
        folds.push(fold);
    }
    assert_eq!(queries.len(), folds.len(), "a query count per level");
    let mut levels: Vec<ZkLevel> = Vec::with_capacity(folds.len());
    let mut kappa = log_n;
    for (i, ((&fold, &log_inv_rate), &queries)) in folds.iter().zip(&log_inv_rates).zip(*queries).enumerate() {
        kappa -= fold;
        let rows = levels
            .last()
            .map_or(1 << kappa, |previous| (previous.k() + 1).div_ceil(1 << fold));
        levels.push(ZkLevel {
            fold,
            log_inv_rate,
            kappa,
            rows,
            mask: if i == 0 { 8 } else { 4 },
            queries,
            last: i == folds.len() - 1,
        });
    }
    Some(levels)
}

/// Lane `u` of level 0 is committed: a lane of the stack, the last lane, or the lane of a mask.
pub fn in_oracle(fold: usize, nrows: usize, u: usize) -> bool {
    u < nrows || u == (1 << fold) - 1 || (0..fold).any(|j| u == (1 << fold) - 1 - (1 << j))
}

/// The committed lanes of level 0 in leaf order, the last lane first.
pub fn oracle_leaf_lanes(fold: usize, nrows: usize) -> Vec<usize> {
    (0..1 << fold).rev().filter(|&u| in_oracle(fold, nrows, u)).collect()
}

/// `mle(phi|_n)(point)` for the tensor `phi(u) = prod_b phi_b(u_b)` cut to its first `n` entries, `factors` giving
/// `(phi_b(0), phi_b(1))`. Bit by bit, `cut` extends `phi` cut to the low bits of `n`, and `whole` extends `phi`.
fn truncated_tensor(n: usize, factors: impl Iterator<Item = (E, E)>, point: &[E]) -> E {
    let (mut cut, mut whole) = (E::ZERO, E::ONE);
    let factors = factors.chain(iter::repeat((E::ONE, E::ZERO)));
    for (b, (&r, (zero, one))) in point.iter().zip(factors).enumerate() {
        let (low, high) = ((E::ONE + r) * zero, r * one);
        cut = if n >> b & 1 == 1 {
            low * whole + high * cut
        } else {
            low * cut
        };
        whole *= low + high;
    }
    cut
}

/// The mask weight `sum_b y^b (eq(rho + 4b + 1, c) + eq(rho + 4b + 3, c) (u_1 + ... + u_fold))` at lanes `u` and
/// coefficients `c`.
fn mask_weight_at(level: &ZkLevel, point: &[E]) -> E {
    let (lanes, coefficients) = point.split_at(level.fold);
    let eq_at = |index: usize| eq_eval(&selector_point(index as u64, coefficients.len()), coefficients);
    let parity: E = lanes.iter().sum();
    let rho = level.rho();
    (0..level.mask / 4)
        .map(|b| E::new(0, 1).pow(b as u64) * (eq_at(rho + 4 * b + 1) + eq_at(rho + 4 * b + 3) * parity))
        .sum()
}

/// `eq(0, point)`.
fn eq_zero(point: &[E]) -> E {
    point.iter().map(|&r| E::ONE + r).product()
}

type WeightAt<'a> = Box<dyn Fn(&[E]) -> E + 'a>;

/// Verify the opening of a stack of `2^log_n` words in `nrows` lanes, committed at `root`, against `target`, with
/// `evaluate_basis` the batched claims' weight at a point of the stack.
pub fn verify_zk_whir(
    transcript: &mut Transcript,
    log_n: usize,
    nrows: usize,
    log_inv_rate: usize,
    target: E,
    root: Digest,
    evaluate_basis: &dyn Fn(&[E]) -> E,
) -> Result<(), VerifierError> {
    let levels = zk_levels(log_n, log_inv_rate).ok_or(VerifierError::WhirShape)?;
    let first = levels[0];
    let leaf_lanes = oracle_leaf_lanes(first.fold, nrows);

    let mut claim = target;
    let mut current_root = root;
    // `W^(0,0)`: the mask weight, and the claims at the stack point extended by zeros.
    let mut weight: WeightAt = Box::new(move |point| {
        let (lanes, coefficients) = point.split_at(first.fold);
        let (stack, zeros) = coefficients.split_at(first.kappa);
        mask_weight_at(&first, point) + evaluate_basis(&[stack, lanes].concat()) * eq_zero(zeros)
    });

    for (index, level) in levels.iter().enumerate() {
        let mut alphas = Vec::with_capacity(level.fold);
        let mut rounds = Vec::with_capacity(level.fold);
        for _ in 0..level.fold {
            let table = transcript.next_scalars(4)?;
            let (u0, w, c0, c1) = (table[0], table[1], table[2], table[3]);
            transcript.grind_check(FOLD_GRINDING_BITS)?;
            let alpha = transcript.sample();
            let beta = transcript.sample();
            claim = u0 + beta * c0 + alpha * (u0 + claim + alpha * w + beta * (c0 + c1));
            alphas.push(alpha);
            rounds.push(FoldRound { alpha, beta });
        }

        let mu = level.kbar();
        let block_length = 1u64 << level.depth();
        // The final leaf also holds `O*`.
        let leaf_words = if index == 0 {
            leaf_lanes.len()
        } else {
            (2 << level.fold) + 2 * usize::from(level.last)
        };
        // The opened rows' lanes in eq_kernel order, zero for a lane that is not committed.
        let lanes_of = |row: &[K]| -> Vec<E> {
            if index == 0 {
                let mut lanes = vec![E::ZERO; 1 << level.fold];
                for (&u, &word) in leaf_lanes.iter().zip(row) {
                    lanes[u] = E::from(word);
                }
                lanes
            } else {
                ext_row(row)
            }
        };

        if level.last {
            let c_star = transcript.next_scalar()?;
            let v_x = transcript.next_scalar()?;
            transcript.grind_check(FOLD_GRINDING_BITS)?;
            let alpha_star = transcript.sample();
            let beta_star = transcript.sample();
            let mut answer = transcript.next_scalars(level.k())?;
            transcript.grind_check(QUERY_GRINDING_BITS)?;
            let queries = sample_queries(transcript, block_length, level.queries)?;
            let words = transcript.merkle(current_root, block_length, &queries, leaf_words, leaf_words)?;
            if transcript.checked() {
                let subspace = Subspace::new(mu);
                for (&query, row) in queries.iter().zip(words) {
                    let x = K(block_length + query);
                    let mut values = lanes_of(&row);
                    let o_star = values.pop().expect("the value of O*");
                    let value = o_star + (alpha_star + beta_star * x) * fold_row(values, x, &rounds);
                    require(
                        value == novel_eval(&answer, &subspace.at(x)),
                        VerifierError::WhirFinalQuery,
                    )?;
                }
            }
            let start = c_star + alpha_star * claim + beta_star * v_x;
            let (tail, claim) = sumcheck(transcript, start, 3, &vec![None; mu])?;
            if !transcript.checked() {
                return Ok(());
            }
            answer.resize(1 << mu, E::ZERO);
            let terminal = weight(&[&alphas[..], &tail].concat()) * multilinear_eval(&answer, &tail)?;
            return require(terminal == claim, VerifierError::WhirTerminal);
        }

        let halves = transcript.next_scalars(2)?;
        let next_root = Digest::from_halves(halves[0], halves[1]);
        let mask_sum = transcript.next_scalar()?;
        transcript.grind_check(OOD_GRINDING_BITS)?;
        let pad_weight = transcript.sample();
        let ood_point = transcript.samples(mu);
        let ood_value = transcript.next_scalar()?;
        // The queries and lambda, one message.
        transcript.grind_check(QUERY_GRINDING_BITS)?;
        let queries = sample_queries(transcript, block_length, level.queries)?;
        let lambda = transcript.sample();
        let query_weights = powers(lambda, queries.len());
        let words = transcript.merkle(current_root, block_length, &queries, leaf_words, leaf_words)?;
        let mut batched = E::ZERO;
        for ((&query, row), &query_weight) in queries.iter().zip(words).zip(&query_weights) {
            let x = K(block_length + query);
            batched += query_weight * fold_row(lanes_of(&row), x, &rounds);
        }
        let lambda2 = lambda * lambda;
        claim = mask_sum + lambda * claim + lambda2 * ood_value + lambda2 * lambda * batched;
        // `W^(i+1,0)`: the next mask weight, the residual weight extended by zeros, `eq(z, .)|_k || pad_weight` and the
        // queries' column weights `W_x|_k`.
        let (next, k, residual) = (levels[index + 1], level.k(), weight);
        weight = Box::new(move |point| {
            let (low, high) = point.split_at(mu);
            let subspace = Subspace::new(point.len());
            let mut columns = E::ZERO;
            for (&query, &query_weight) in queries.iter().zip(&query_weights) {
                let what = subspace.at(K(block_length + query));
                columns += query_weight * truncated_tensor(k, what.into_iter().map(|w| (E::ONE, E::from(w))), point);
            }
            let ood = truncated_tensor(k, ood_point.iter().map(|&z| (E::ONE + z, z)), point);
            let pad = pad_weight * eq_eval(&selector_point(k as u64, point.len()), point);
            mask_weight_at(&next, point)
                + lambda * residual(&[&alphas[..], low].concat()) * eq_zero(high)
                + lambda2 * (ood + pad)
                + lambda2 * lambda * columns
        });
        current_root = next_root;
    }

    Err(VerifierError::WhirNoTerminalLevel)
}

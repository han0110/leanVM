//! Level 0's fold rounds: leanVM's on the weight's terms ([`LaneRounds`]), plus the mask weight, which is `y^b` at
//! `rho + 4b + 1` and `y^b (A + lane_parity)` at `rho + 4b + 3` of a lane.

use pcs::{FoldChallenges, FoldRounds, FoldTable, LaneRounds, Lanes, x_coef};
use primitives::field::F128;
use rand::{Rng, RngCore};

/// The parity of the lane bits, in `E`.
pub(crate) fn lane_parity(u: usize) -> F128 {
    if u.count_ones() % 2 == 1 { F128::ONE } else { F128::ZERO }
}

/// The mask cells of the `2^fold` lanes of a level: a uniform mask on the lane `2^fold - 1 - 2^j`,
/// `(zeta_free, zeta_fix, 0, 0)` on the last lane, `zeta_free = 0` below the last level, and zero elsewhere.
pub(crate) fn mask_cells(rng: &mut impl RngCore, fold: usize, last: bool) -> Vec<[F128; 4]> {
    let top = (1 << fold) - 1;
    let mut cells = vec![[F128::ZERO; 4]; 1 << fold];
    let free = if last { rng.random() } else { F128::ZERO };
    cells[top] = [free, rng.random(), F128::ZERO, F128::ZERO];
    for j in 0..fold {
        cells[top - (1 << j)] = rng.random();
    }
    cells
}

/// The inner product of the mask weight with `2^fold` lanes of `blocks` mask blocks, `at(u, c)` coefficient `c` of
/// lane `u`.
pub(crate) fn mask_sum(fold: usize, rho: usize, blocks: usize, at: impl Fn(usize, usize) -> F128) -> F128 {
    let ys = &[F128::ONE, F128::Y][..blocks];
    (0..1 << fold)
        .flat_map(|u| ys.iter().enumerate().map(move |(b, &y)| (u, b, y)))
        .map(|(u, b, y)| y * (at(u, rho + 4 * b + 1) + lane_parity(u) * at(u, rho + 4 * b + 3)))
        .sum()
}

pub(crate) struct MaskedLaneRounds {
    pub(crate) rounds: LaneRounds,
    pub(crate) rho: usize,
    /// `A`, the sum of the alphas so far.
    pub(crate) alpha_sum: F128,
}

impl MaskedLaneRounds {
    /// The one lane left, and the weight over its coefficients below `rho`, then the folded mask weight.
    pub(crate) fn finish(self) -> (Vec<F128>, Vec<F128>) {
        let (p, mut w) = self.rounds.finish();
        w.resize(self.rho + 8, F128::ZERO);
        for (b, y) in [F128::ONE, F128::Y].into_iter().enumerate() {
            (w[self.rho + 4 * b + 1], w[self.rho + 4 * b + 3]) = (y, y * self.alpha_sum);
        }
        (p, w)
    }
}

impl FoldRounds for MaskedLaneRounds {
    fn table(&mut self) -> FoldTable {
        let mut table = self.rounds.table();
        let lanes = &self.rounds.lanes;
        let at = |l: usize, c: usize| match lanes {
            Lanes::Stack { words, len } => F128::from(words[l * len + c]),
            Lanes::Folded { coefs, stride, .. } => coefs[l * stride + c],
        };
        // Lane `2m` is `F` and lane `2m + 1` is `G`, whose parity is one more.
        for m in 0..lanes.count() / 2 {
            let shift = self.alpha_sum + lane_parity(m);
            let (f, g) = (|c| at(2 * m, c), |c| at(2 * m + 1, c));
            for (b, y) in [F128::ONE, F128::Y].into_iter().enumerate() {
                let (c1, c3) = (self.rho + 4 * b + 1, self.rho + 4 * b + 3);
                let (xf1, xf3) = (x_coef(f, c1), x_coef(f, c3));
                table[0] += y * (g(c1) + shift * g(c3));
                table[1] += y * f(c3);
                table[2] += y * (xf1 + shift * xf3);
                table[3] += y * (xf1 + (shift + F128::ONE) * xf3);
            }
        }
        table
    }

    fn fold(&mut self, ch: &FoldChallenges) {
        self.rounds.fold(ch);
        self.alpha_sum += ch.alpha;
    }
}

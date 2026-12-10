//! The verifier of leanPCS, the leanVM PCS with honest-verifier zero knowledge, specified in Annex E
//! (`doc/leanvm/body/e-zook-adaptation.tex`).
//!
//! It follows the Lean verifier `formal/lean_pcs/LeanPcs/Protocol/Verifier.lean` function by function, on the pieces of
//! leanVM's verifier that Annex E keeps.

#![forbid(unsafe_code)]

mod whir;

pub use whir::{MAX_ZK_STACKED_LOG, ZkLevel, in_oracle, oracle_leaf_lanes, zk_levels};

use verifier::{
    BATCH_GRINDING_BITS, Digest, E, MAX_STACKED_CLAIMS, OOD_GRINDING_BITS, StackClaim, Transcript, VerifierError, dot,
    eq_eval, powers, read_ood, require, selector_point,
};
use whir::verify_zk_whir;

/// The multilinear extension of the slice `[offset, offset + 2^|point|)` of the stack is `value` at `point`.
pub struct PointClaim {
    pub offset: usize,
    pub point: Vec<E>,
    pub value: E,
}

impl PointClaim {
    /// The slice is aligned and inside a stack of `2^log_n` words, with `log_n <= MAX_ZK_STACKED_LOG`.
    pub fn fits(&self, log_n: usize) -> bool {
        let vars = self.point.len();
        log_n <= MAX_ZK_STACKED_LOG
            && vars <= log_n
            && self.offset.is_multiple_of(1 << vars)
            && self.offset >> log_n == 0
    }

    /// The weight on the stack, `eq` at `point` and the slice's selector, and the value.
    fn stack_claim(&self, log_n: usize) -> StackClaim<'static> {
        let vars = self.point.len();
        let mut point = self.point.clone();
        point.extend(selector_point((self.offset >> vars) as u64, log_n - vars));
        (Box::new(move |x| eq_eval(&point, x)), self.value)
    }
}

/// The scalars of the claims: the count as a high limb, then per claim `E::new(offset, |point|)`, the point and the
/// value.
pub fn statement_scalars(claims: &[PointClaim]) -> Vec<E> {
    let mut scalars = vec![E::new(0, claims.len() as u64)];
    for claim in claims {
        scalars.push(E::new(claim.offset as u64, claim.point.len() as u64));
        scalars.extend(&claim.point);
        scalars.push(claim.value);
    }
    scalars
}

/// Verify that `proof` shows `claims` on the stack of `2^log_n` words in `nrows` lanes committed at the rate
/// `2^-log_inv_rate`.
///
/// The proof holds no claim: the transcript reads [`statement_scalars`] after the proof's first 64 bytes, the root and
/// its OOD sample. Its IV is the shape, so a proof of one shape verifies for no other.
pub fn verify_point_claims(
    log_n: usize,
    nrows: usize,
    log_inv_rate: usize,
    claims: &[PointClaim],
    proof: &[u8],
) -> Result<(), VerifierError> {
    require(claims.len() + 2 <= MAX_STACKED_CLAIMS, VerifierError::StackedClaims)?;
    require(zk_levels(log_n, log_inv_rate).is_some(), VerifierError::WhirShape)?;
    require(
        claims.iter().all(|claim| claim.fits(log_n)),
        VerifierError::MultilinearSize,
    )?;
    let (header, opening) = proof.split_at_checked(64).ok_or(VerifierError::ProofExhausted)?;
    let scalars = statement_scalars(claims);
    let scalar_bytes: Vec<u8> = scalars
        .iter()
        .flat_map(|scalar| [scalar.c0, scalar.c1])
        .flat_map(u64::to_le_bytes)
        .collect();
    let stream = [header, &scalar_bytes, opening].concat();
    let iv = Digest::from_halves(E::new(log_n as u64, log_inv_rate as u64), E::new(nrows as u64, 0));
    let mut transcript = Transcript::new(&stream, iv, Digest([0; 32]), true);
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = read_ood(&mut transcript, log_n, OOD_GRINDING_BITS)?;
    transcript.next_scalars(scalars.len())?;
    let mut stack_claims: Vec<StackClaim> = claims.iter().map(|claim| claim.stack_claim(log_n)).collect();
    stack_claims.push(ood);
    verify_zk_stacked_opening(&mut transcript, root, log_n, nrows, log_inv_rate, &stack_claims)?;
    transcript.finish().map(drop)
}

/// Verify the opening of the stack committed at `root` at `claims`. The caller binds the claims in the transcript, puts
/// the root's OOD claim last, and then calls [`Transcript::finish`].
#[doc(hidden)]
pub fn verify_zk_stacked_opening(
    transcript: &mut Transcript,
    root: Digest,
    log_n: usize,
    nrows: usize,
    log_inv_rate: usize,
    claims: &[StackClaim],
) -> Result<(), VerifierError> {
    require(claims.len() < MAX_STACKED_CLAIMS, VerifierError::StackedClaims)?;
    let values: Vec<E> = claims.iter().map(|(_, value)| *value).collect();
    let mask_sum = transcript.next_scalar()?;
    transcript.grind_check(BATCH_GRINDING_BITS)?;
    let scales = &powers(transcript.sample(), claims.len() + 1)[1..];
    let evaluate_basis = |point: &[E]| {
        let weights: Vec<E> = claims.iter().map(|(weight, _)| weight(point)).collect();
        dot(scales, &weights)
    };
    let target = mask_sum + dot(scales, &values);
    verify_zk_whir(transcript, log_n, nrows, log_inv_rate, target, root, &evaluate_basis)
}

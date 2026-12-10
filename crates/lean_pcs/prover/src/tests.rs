use lean_pcs_verifier::{PointClaim, verify_point_claims, zk_levels};
use pcs::StackClaim;
use primitives::field::F64;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, VerifierError};

use crate::prove_point_claims;

/// `(log_n, log_inv_rate, nrows)`: first folds `3` to `6`, lanes outside the oracle, a full stack, rate exponents 1 to 4.
const SHAPES: [(usize, usize, usize); 5] = [(16, 1, 5), (18, 2, 9), (20, 1, 64), (17, 3, 12), (16, 4, 3)];

/// A proof of a random stack of the shape with claims on the whole stack and on its second quarter, and the claims.
fn prove((log_n, log_inv_rate, nrows): (usize, usize, usize), seed: u64) -> (Vec<u8>, Vec<PointClaim>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let kappa = zk_levels(log_n, log_inv_rate).unwrap()[0].kappa;
    let stack: Vec<F64> = (0..nrows << kappa).map(|_| rng.random()).collect();
    let point_claims = [(0, log_n), (1 << (log_n - 2), log_n - 2)].map(|(offset, vars)| StackClaim {
        offset,
        low_point: (0..vars).map(|_| rng.random()).collect(),
    });
    prove_point_claims(&stack, log_n, log_inv_rate, &point_claims, &mut rng)
}

fn verify(shape: (usize, usize, usize), claims: &[PointClaim], proof: &[u8]) -> Result<(), VerifierError> {
    let (log_n, log_inv_rate, nrows) = shape;
    verify_point_claims(log_n, nrows, log_inv_rate, claims, proof)
}

#[test]
fn an_honest_proof_verifies() {
    for shape in SHAPES {
        let (proof, claims) = prove(shape, shape.0 as u64);
        assert_eq!(verify(shape, &claims, &proof), Ok(()), "shape {shape:?}");
    }
}

#[test]
fn a_changed_byte_is_rejected() {
    let (proof, claims) = prove(SHAPES[0], 7);
    // The root, the OOD value, the mask sum, and bytes in the middle and at the end.
    let n = proof.len();
    for position in [0, 48, 64, n / 2, n - 300, n - 1] {
        let mut changed = proof.clone();
        changed[position] ^= 1;
        assert!(verify(SHAPES[0], &claims, &changed).is_err(), "byte {position}");
    }
}

#[test]
fn a_changed_claim_value_is_rejected() {
    let (proof, mut claims) = prove(SHAPES[0], 7);
    claims[1].value += E::ONE;
    assert!(verify(SHAPES[0], &claims, &proof).is_err());
}

#[test]
fn a_short_proof_is_rejected() {
    let (proof, claims) = prove(SHAPES[0], 7);
    assert!(verify(SHAPES[0], &claims, &proof[..proof.len() - 1]).is_err());
}

//! The prover of leanPCS, the leanVM PCS with honest-verifier zero knowledge, on the stable prover tree. The
//! specification is Annex E (`doc/leanvm/body/e-zook-adaptation.tex`).

mod stack_open;
mod vendor;
mod whir;
mod whir_lanes;

#[cfg(test)]
mod tests;

pub use stack_open::{Committed, commit, open, prove_point_claims};

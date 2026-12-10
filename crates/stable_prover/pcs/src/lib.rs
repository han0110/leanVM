// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
//! The stable prover's polynomial commitment (Annex B): the additive NTT, Merkle trees, ring switching and the
//! stacked WHIR opening. A stack of `K = GF(2^64)` words, each packing 64 witness bits, is committed and opened over
//! `E = GF(2^128)`.

mod merkle;
pub mod ntt;
mod ring_switch;
mod stack_open;
mod whir;
mod whir_induce;
mod whir_lanes;
mod xmul;

// Merkle leaves and the ring switch read words as their bytes, which are the little-endian ones the verifier hashes.
const _: () = assert!(cfg!(target_endian = "little"));

pub use stack_open::{Committed, RingSwitchOpen, StackClaim, commit, open};

// What `lean_pcs_prover` reuses of the opening.
#[doc(hidden)]
pub use merkle::{LeafHasher, MerkleTree};
#[doc(hidden)]
pub use stack_open::initial_basis;
#[doc(hidden)]
pub use whir::{Dense, FoldChallenges, FoldRounds, FoldTable, ProverData, dot_par, fold_rounds, sample_queries};
#[doc(hidden)]
pub use whir_induce::induce_basis;
#[doc(hidden)]
pub use whir_lanes::{LaneRounds, Lanes};
#[doc(hidden)]
pub use xmul::{x_at, x_coef};

/// `len` values written by the pool `N` at a time, `chunk(k)` giving values `N k..N k + N`, those past `len` dropped.
fn collect_chunks<T: Send, const N: usize>(len: usize, chunk: impl Fn(usize) -> [T; N] + Sync) -> Vec<T> {
    let mut v = parallel::map_collect(len.div_ceil(N), chunk).into_flattened();
    v.truncate(len);
    v
}

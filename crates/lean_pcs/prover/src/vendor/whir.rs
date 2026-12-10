// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT
// Vendored from `crates/stable_prover/pcs/src/whir.rs`.
//! The commitments of WHIR (Annex B) on coset domains.
//!
//! # Differences from upstream
//!
//! - Only `commit` and `commit_ext` are copied, both `pub(crate)`. Both take a level and encode on its coset.
//! - `commit` encodes the lanes in the oracle, where upstream encodes the lanes that carry data. A leaf is its row, with
//!   no zeros before it. Upstream's asserts are left out.
//! - `commit_ext` takes the row's width, which is not a power of two at the last level.

use lean_pcs_verifier::{ZkLevel, oracle_leaf_lanes};
use pcs::{LeafHasher, MerkleTree, ProverData};
use primitives::field::{F64, F128};
use primitives::hash::OUT_LEN;

use crate::vendor::ntt;

/// Commit to the level-0 message of a stack of `nrows` lane blocks: lanes of `level.lane_cols()` words end to end, one
/// codeword per lane in the oracle, and a Merkle leaf per point of the level's coset across those lanes.
pub(crate) fn commit(message: &[F64], level: &ZkLevel, nrows: usize) -> ProverData {
    let lanes = oracle_leaf_lanes(level.fold, nrows);
    let (log_domain, n_lanes) = (level.depth(), lanes.len());
    let hasher = LeafHasher::new(n_lanes, n_lanes);
    let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
    let codeword = tracing::info_span!("NTT", kind = "base encode", log_domain, lanes = n_lanes).in_scope(|| {
        ntt::encode_lane_major(
            message,
            level.lane_cols(),
            &lanes,
            log_domain - level.kbar(),
            &mut leaves,
            |rows, out| hasher.hash(rows, out),
        )
    });
    let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
    ProverData {
        codeword,
        row_words: n_lanes,
        tree,
    }
}

/// Commit to a deeper level's `E` message, `2^kbar` rows of `row_words` words.
pub(crate) fn commit_ext(message: &[F128], row_words: usize, level: &ZkLevel) -> ProverData {
    assert_eq!(2 * message.len(), row_words << level.kbar());
    let log_domain = level.depth();
    let hasher = LeafHasher::new(row_words, row_words);
    let mut leaves = parallel::filled(1 << log_domain, [0u8; OUT_LEN]);
    let codeword =
        tracing::info_span!("NTT", kind = "extension encode", log_domain, lanes = row_words / 2).in_scope(|| {
            let words = primitives::cast_slice(message);
            ntt::encode_rows(words, row_words, log_domain - level.kbar(), &mut leaves, |rows, out| {
                hasher.hash(rows, out)
            })
        });
    let tree = tracing::info_span!("Merkle").in_scope(|| MerkleTree::from_leaves(leaves));
    ProverData {
        codeword,
        row_words,
        tree,
    }
}

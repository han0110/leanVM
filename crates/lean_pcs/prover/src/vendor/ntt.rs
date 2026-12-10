// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Vendored from `crates/stable_prover/pcs/src/ntt.rs`.
//! The encodes of the additive NTT (Annex D) on a coset domain.
//!
//! The coset `e_d + U_d` is the upper half of `U_(d+1)`, block `1` of layer `1` of the transform of `d + 1` bits: layer
//! `l` and block `b` of the coset's transform are layer `l + 1` and block `2^l + b` of that table.
//!
//! # Differences from upstream
//!
//! - Only `transform`, `top_layers` and the two encoders are copied, as `pub` free functions. `CHUNK` repeats
//!   upstream's private constant.
//! - `transform` makes the table of `log_d + 1` bits and, with `top_layers`, shifts the layers and blocks as above.
//! - `encode_lane_major` encodes the lanes `lanes` of `len` words, each zero past word `len`, where upstream encodes
//!   every block in reverse order. It takes the row count from `out`.
//! - The test is not upstream's.

use pcs::ntt::{AdditiveNttF64, copy_cyclic, written};
use primitives::field::F64;
use primitives::log2_strict_usize;

/// Words of a block that a task transforms in cache and hands to the sink.
const CHUNK: usize = 1 << 14;

/// Layers `start..log_d` over `data`, `2^log_d` rows of `num_ntts` words, handing `done` each block of finished
/// rows while it is still in cache, with the run of `out`, one element per row, at the same place.
fn transform<O: Send>(
    data: &mut [F64],
    num_ntts: usize,
    start: usize,
    out: &mut [O],
    done: impl Fn(&[F64], &mut [O]) + Sync,
) {
    let log_d = log2_strict_usize(data.len() / num_ntts);
    let ntt = AdditiveNttF64::standard(log_d + 1);
    assert!(start <= log_d);
    assert_eq!(data.len(), out.len() * num_ntts, "one output per row");
    // The first layer with as many blocks as the pool has tasks, `start` for a buffer too small to share out.
    let tasks = 4 * parallel::num_threads();
    let split = if data.len() < CHUNK {
        start
    } else {
        (start..log_d).find(|&layer| 1 << layer >= tasks).unwrap_or(log_d)
    };
    top_layers(&ntt, data, num_ntts << (log_d - split), start, split);
    let rows = 1 << (log_d - split);
    let mut blocks: Vec<_> = data
        .chunks_exact_mut(rows * num_ntts)
        .zip(out.chunks_exact_mut(rows))
        .collect();
    parallel::chunks_mut(&mut blocks, 1, |b, block| {
        let (block, out) = &mut block[0];
        ntt.transform_block(block, out, num_ntts, split + 1, 1 << split | b, &done);
    });
}

/// Layers `start..split` in one pass, the blocks of `split` being `slab` words.
///
/// Those layers pair rows at one place in different blocks of `split` inside one block of `start`, so a task takes
/// the same run of words of each of those blocks and runs all the layers on it.
fn top_layers(ntt: &AdditiveNttF64, data: &mut [F64], slab: usize, start: usize, split: usize) {
    let g = split - start;
    if g == 0 {
        return;
    }
    let run = (CHUNK >> g).max(64);
    let mut tasks = Vec::new();
    for (b, block) in data.chunks_exact_mut(slab << g).enumerate() {
        let mut slabs: Vec<_> = block.chunks_exact_mut(slab).map(|s| s.chunks_mut(run)).collect();
        for _ in 0..slab.div_ceil(run) {
            let runs: Vec<&mut [F64]> = slabs.iter_mut().map(|s| s.next().expect("equal slabs")).collect();
            tasks.push((b, runs));
        }
    }
    parallel::chunks_mut(&mut tasks, 1, |_, task| {
        let (b, runs) = &mut task[0];
        ntt.layers(runs, start + 1, 1 << start | *b);
    });
}

/// The codeword of a row-major message held apart, `num_ntts` lanes a row, each block of its rows handed to `done`
/// once finished, with their outputs in `out`, one per row.
pub fn encode_rows<O: Send>(
    msg: &[F64],
    num_ntts: usize,
    log_inv_rate: usize,
    out: &mut [O],
    done: impl Fn(&[F64], &mut [O]) + Sync,
) -> Vec<F64> {
    let mut data = written(msg.len() << log_inv_rate, |w, out| copy_cyclic(msg, w, out));
    transform(&mut data, num_ntts, log_inv_rate, out, done);
    data
}

/// The codeword of the lanes `lanes` of a lane-major message of lanes of `len` words: a row of the codeword holds one
/// word of every lane, lane `lanes[t]` in place `t`. Its rows go to `done` as in [`encode_rows`].
pub fn encode_lane_major<O: Send>(
    msg: &[F64],
    len: usize,
    lanes: &[usize],
    log_inv_rate: usize,
    out: &mut [O],
    done: impl Fn(&[F64], &mut [O]) + Sync,
) -> Vec<F64> {
    let (n_lanes, msg_rows) = (lanes.len(), out.len() >> log_inv_rate);
    assert!(len <= msg_rows && msg_rows.is_power_of_two(), "a lane fits the rows");
    // A piece of the codeword reads each lane along the rows it covers: the lanes lie `len` words apart, and reading
    // them across would keep evicting each other from the cache.
    let mut data = written(out.len() * n_lanes, |w, out| {
        for (t, block) in lanes.iter().map(|&l| &msg[l * len..][..len]).enumerate() {
            for r in w / n_lanes..(w + out.len()).div_ceil(n_lanes) {
                if let Some(o) = (r * n_lanes + t).checked_sub(w).and_then(|i| out.get_mut(i)) {
                    *o = block.get(r & (msg_rows - 1)).copied().unwrap_or(F64::ZERO);
                }
            }
        }
    });
    transform(&mut data, n_lanes, log_inv_rate, out, done);
    data
}

#[cfg(test)]
mod tests {
    use crate::vendor::ntt::encode_rows;
    use pcs::ntt::AdditiveNttF64;
    use primitives::field::F64;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// The codeword on the coset is the upper half of the codeword on `U_(d+1)` at twice the inverse rate.
    #[test]
    fn coset_encode_is_the_upper_half() {
        let mut rng = StdRng::seed_from_u64(0xC05E7);
        for (log_rows, lanes, rate) in [(0usize, 1usize, 0usize), (3, 2, 0), (10, 5, 1), (12, 4, 3)] {
            let msg: Vec<F64> = (0..lanes << log_rows).map(|_| F64(rng.random())).collect();
            let mut want = vec![F64::ZERO; msg.len() << (rate + 1)];
            want[..msg.len()].copy_from_slice(&msg);
            AdditiveNttF64::standard(log_rows + rate + 1).encode_interleaved_in_place(&mut want, lanes, rate + 1);
            let got = encode_rows(&msg, lanes, rate, &mut vec![(); 1 << (log_rows + rate)], |_, _| {});
            assert_eq!(
                got,
                want[want.len() / 2..],
                "log_rows={log_rows}, lanes={lanes}, rate={rate}"
            );
        }
    }
}

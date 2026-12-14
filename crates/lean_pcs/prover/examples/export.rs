//! `cargo run --release -p lean_pcs_prover --example export -- <output dir> [mutations per case]`: exports reproducible
//! leanPCS cases for `lean-pcs-diff`, at `n = 16` and `n = 17` at each rate exponent 1 to 4, and at `n = 19` and
//! `n = 20` at the rate exponent 1 (a first fold of 6, a third code switch at `n = 20`). Per case directory
//! `<n>-<log_inv_rate>/`:
//!
//! - `shape.txt`: `n` and the rate exponent `log_inv_rate`, on one line, separated by a space.
//! - `words.bin`: the `2^n` words, 8 bytes each, little-endian.
//! - `commit_coins.bin`, `open_coins.bin`: the 64-bit draws of [`commit_at_rate`] and [`open`] from their random
//!   generator, in draw order, 8 bytes each, little-endian. They are the prover's secret coins and exist only as test
//!   data.
//! - `commitment.bin`: the root and the two out-of-domain values, as the claim holds them.
//! - `claim.bin`: the claim's bytes ([`PcsClaim::encode`]).
//! - `proof.bin`: the proof.
//! - `mutations.txt`: one mutation of the verifier's inputs and its verdict a line,
//!   `<target> <kind> <a> <b> <verdict> <name>`. The target is `proof`, `claim` or `rate`. The kind is `none` (no
//!   change), `flip` (`xor 2^b` on byte `a`), `cut` (keep the first `a` bytes), `append` (append `a` bytes of value
//!   `b`), `replace` (set byte `a` to `b`) or `set` (the rate exponent is `a`). An unused parameter is `0`. The verdict
//!   is `accept`, `reject` or `panic`. It is the verdict of [`PcsClaim::decode`] on the claim's bytes, then of
//!   [`verify_at_rate`]. The name says what the mutation changes. Line 0 is the honest proof. The run checks the counts
//!   of the required proof mutations.

use std::fs;
use std::iter::{once, repeat_n};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use lean_pcs_prover::{commit_at_rate, open};
use lean_pcs_verifier::{EXT_BYTES, PcsClaim, ladder, verify_at_rate};
use primitives::field::{F64, F192};
use rand::rngs::StdRng;
use rand::{CryptoRng, Rng, RngCore, SeedableRng};
use verifier::{E, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, Read};

/// A generator that keeps each 64-bit draw. The prover draws only 64-bit words.
struct Recorder {
    rng: StdRng,
    draws: Vec<u8>,
}

impl RngCore for Recorder {
    fn next_u32(&mut self) -> u32 {
        unreachable!("the prover draws 64-bit words")
    }

    fn next_u64(&mut self) -> u64 {
        let draw = self.rng.next_u64();
        self.draws.extend(draw.to_le_bytes());
        draw
    }

    fn fill_bytes(&mut self, _: &mut [u8]) {
        unreachable!("the prover draws 64-bit words")
    }
}

impl CryptoRng for Recorder {}

/// The input of the verifier that a mutation changes.
#[derive(Clone, Copy)]
enum Target {
    Proof,
    Claim,
    Rate,
}

#[derive(Clone, Copy)]
enum Kind {
    None,
    Flip,
    Cut,
    Append,
    Replace,
    Set,
}

#[derive(Clone, Copy)]
struct Mutation {
    target: Target,
    kind: Kind,
    a: usize,
    b: usize,
    name: &'static str,
}

const fn mutation(target: Target, kind: Kind, a: usize, b: usize, name: &'static str) -> Mutation {
    Mutation {
        target,
        kind,
        a,
        b,
        name,
    }
}

/// The bytes after the mutation.
fn apply(kind: Kind, a: usize, b: usize, bytes: &[u8]) -> Vec<u8> {
    let mut bytes = bytes.to_vec();
    match kind {
        Kind::None | Kind::Set => {}
        Kind::Flip => bytes[a] ^= 1 << b,
        Kind::Cut => bytes.truncate(a),
        Kind::Append => bytes.extend(repeat_n(b as u8, a)),
        Kind::Replace => bytes[a] = b as u8,
    }
    bytes
}

/// The verdict of the Rust verifier on the mutated inputs.
fn verdict(mutation: Mutation, claim: &[u8], log_inv_rate: usize, proof: &[u8]) -> &'static str {
    let (claim, log_inv_rate, proof) = match mutation.target {
        Target::Proof => (
            claim.to_vec(),
            log_inv_rate,
            apply(mutation.kind, mutation.a, mutation.b, proof),
        ),
        Target::Claim => (
            apply(mutation.kind, mutation.a, mutation.b, claim),
            log_inv_rate,
            proof.to_vec(),
        ),
        Target::Rate => (claim.to_vec(), mutation.a, proof.to_vec()),
    };
    let accepted = catch_unwind(AssertUnwindSafe(|| {
        PcsClaim::decode(&claim).is_some_and(|claim| verify_at_rate(&claim, log_inv_rate, &proof).is_ok())
    }));
    match accepted {
        Ok(true) => "accept",
        Ok(false) => "reject",
        Err(_) => "panic",
    }
}

/// The offset of the only occurrence of `pattern` in `proof`.
fn unique(proof: &[u8], pattern: &[u8]) -> Option<usize> {
    let mut at = proof.windows(pattern.len()).enumerate().filter(|(_, w)| *w == pattern);
    match (at.next(), at.next()) {
        (Some((offset, _)), None) => Some(offset),
        _ => None,
    }
}

/// The mutations of the encoded claim (a bit of each field, the version and `n` replaced, a wrong length) and of the
/// rate exponent.
fn claim_mutations(n: usize, log_inv_rate: usize) -> Vec<Mutation> {
    use Kind::{Append, Cut, Flip, Replace, Set};
    use Target::{Claim, Rate};
    let element = |index: usize| 34 + EXT_BYTES * index;
    let length = element(n + 3);
    vec![
        mutation(Claim, Flip, 0, 0, "version"),
        mutation(Claim, Replace, 0, 2, "version"),
        mutation(Claim, Flip, 1, 0, "n"),
        mutation(Claim, Replace, 1, 33, "n"),
        mutation(Claim, Flip, 2, 0, "root"),
        mutation(Claim, Flip, 33, 7, "root"),
        mutation(Claim, Flip, element(0) + EXT_BYTES - 1, 0, "ood_0"),
        mutation(Claim, Flip, element(1), 7, "ood_1"),
        mutation(Claim, Flip, element(2) + EXT_BYTES - 1, 0, "point_0"),
        mutation(Claim, Flip, element(n + 1) + 8, 3, "point_last"),
        mutation(Claim, Flip, element(n + 2) + EXT_BYTES - 1, 1, "value"),
        mutation(Claim, Cut, length - 1, 0, "claim_length"),
        mutation(Claim, Append, 1, 0, "claim_length"),
        mutation(Claim, Append, EXT_BYTES, 0, "claim_length"),
        mutation(Rate, Set, log_inv_rate % MAX_LOG_INV_RATE + 1, 0, "rate"),
        mutation(Rate, Set, MAX_LOG_INV_RATE + 1, 0, "rate"),
    ]
}

/// The mutations of the proof at the scalars of the front, the nonces, the first root, the rows and siblings of the
/// first and the last Merkle openings, the first main and seed cells of the base case's answer, and the length. The
/// middle and last scalars are included when their bytes occur once. It panics if a count of the nonces (one a level),
/// the root, the rows, the siblings or the answer cells is wrong.
fn proof_mutations(read: &Read, proof: &[u8], n: usize, log_inv_rate: usize) -> Vec<Mutation> {
    use Kind::{Append, Cut, Flip, Replace};
    use Target::Proof;
    let scalar = |value: &E| unique(proof, &value.to_bytes());
    let mut mutations = vec![
        mutation(Proof, Flip, 0, 0, "scalar_first"),
        mutation(Proof, Flip, EXT_BYTES + 3, 0, "scalar_second"),
        mutation(Proof, Flip, 2 * EXT_BYTES + 16, 7, "scalar_third"),
    ];
    let scalars = &read.scalars;
    for (index, name) in [(scalars.len() / 2, "scalar_middle"), (scalars.len() - 1, "scalar_last")] {
        if let Some(at) = scalar(&scalars[index]) {
            mutations.push(mutation(Proof, Flip, at + 5, 2, name));
        }
    }
    // Identify nonce candidates by their two zero high limbs.
    let nonces = scalars.iter().filter(|x| x.c1 == 0 && x.c2 == 0).filter_map(scalar);
    mutations.extend(nonces.map(|at| mutation(Proof, Flip, at, 0, "nonce")));
    let root = scalars
        .windows(2)
        .find(|pair| pair[0].c2 == 0 && pair[0].c1 != 0 && pair[1].c2 == 0);
    let root = root.map(|pair| {
        [pair[0].c0, pair[0].c1, pair[1].c0, pair[1].c1]
            .map(u64::to_le_bytes)
            .concat()
    });
    if let Some(at) = root.and_then(|root| unique(proof, &root)) {
        mutations.push(mutation(Proof, Flip, at + 31, 6, "root"));
    }
    let openings = [
        (&read.openings[0], "row_first", "sibling_first"),
        (read.openings.last().unwrap(), "row_last", "sibling_last"),
    ];
    for (paths, row, sibling) in openings {
        let path = &paths[0];
        if let Some(at) = path.leaf.iter().find_map(|word| unique(proof, &word.to_bytes())) {
            mutations.push(mutation(Proof, Flip, at + 1, 4, row));
        }
        if let Some(at) = path.siblings.iter().find_map(|node| unique(proof, node)) {
            mutations.push(mutation(Proof, Flip, at + 30, 1, sibling));
        }
    }
    // The base case reads `mu_star`, the answer, the nonce, then two scalars for each round of its sumcheck.
    let levels = ladder(n, log_inv_rate).unwrap();
    let last = levels.last().unwrap();
    let answer = scalars.len() - 2 * last.main_vars - 1 - last.lane_len();
    for (index, name) in [
        (answer, "answer_main"),
        (answer + (1 << last.main_vars), "answer_carried"),
    ] {
        if let Some(at) = scalar(&scalars[index]) {
            mutations.push(mutation(Proof, Flip, at + 9, 3, name));
        }
    }
    let count = |name: &str| mutations.iter().filter(|m| m.name == name).count();
    for (name, expected) in [
        ("nonce", levels.len()),
        ("root", 1),
        ("row_first", 1),
        ("row_last", 1),
        ("sibling_first", 1),
        ("sibling_last", 1),
        ("answer_main", 1),
        ("answer_carried", 1),
    ] {
        assert_eq!(count(name), expected, "the targets of the mutation {name}");
    }
    let length = proof.len();
    mutations.extend([
        mutation(Proof, Flip, length - 1, 7, "byte_last"),
        mutation(
            Proof,
            Replace,
            length / 3,
            usize::from(!proof[length / 3]),
            "byte_third",
        ),
        mutation(Proof, Cut, length - 1, 0, "proof_length"),
        mutation(Proof, Cut, length / 2, 0, "proof_length"),
        mutation(Proof, Cut, 0, 0, "proof_length"),
        mutation(Proof, Append, 1, 0, "proof_length"),
        mutation(Proof, Append, EXT_BYTES, 0, "proof_length"),
    ]);
    mutations
}

/// The structured mutations, then random bit flips of the proof and the claim from a fixed seed, `count` in all.
fn mutations(claim: &[u8], log_inv_rate: usize, proof: &[u8], count: usize, seed: u64) -> Vec<Mutation> {
    let read =
        verify_at_rate(&PcsClaim::decode(claim).unwrap(), log_inv_rate, proof).expect("the honest proof verifies");
    let n = usize::from(claim[1]);
    let mut mutations = claim_mutations(n, log_inv_rate);
    mutations.extend(proof_mutations(&read, proof, n, log_inv_rate));
    let mut rng = StdRng::seed_from_u64(seed);
    while mutations.len() < count {
        let (target, length) = if rng.random_ratio(1, 4) {
            (Target::Claim, claim.len())
        } else {
            (Target::Proof, proof.len())
        };
        let (a, b) = (rng.random_range(0..length), rng.random_range(0..8));
        mutations.push(mutation(target, Kind::Flip, a, b, "random"));
    }
    mutations.truncate(count);
    mutations
}

fn write_case(directory: &Path, n: usize, log_inv_rate: usize, count: usize) -> usize {
    let seed = (n << 8 | log_inv_rate) as u64;
    let mut rng = StdRng::seed_from_u64(seed);
    let words: Vec<F64> = (0..1 << n).map(|_| F64(rng.random())).collect();
    let point: Vec<E> = (0..n)
        .map(|_| E::from(F192::new(rng.random(), rng.random(), rng.random())))
        .collect();
    let mut commit_coins = Recorder {
        rng: StdRng::seed_from_u64(rng.next_u64()),
        draws: Vec::new(),
    };
    let mut open_coins = Recorder {
        rng: StdRng::seed_from_u64(rng.next_u64()),
        draws: Vec::new(),
    };
    let committed = commit_at_rate(words.clone(), log_inv_rate, &mut commit_coins);
    let (claim, proof) = open(committed, &point, &mut open_coins);
    let claim = claim.encode();
    fs::create_dir_all(directory).unwrap();
    let write = |name: &str, bytes: &[u8]| fs::write(directory.join(name), bytes).unwrap();
    write("shape.txt", format!("{n} {log_inv_rate}\n").as_bytes());
    write(
        "words.bin",
        &words.iter().flat_map(|w| w.0.to_le_bytes()).collect::<Vec<_>>(),
    );
    write("commit_coins.bin", &commit_coins.draws);
    write("open_coins.bin", &open_coins.draws);
    write("commitment.bin", &claim[2..34 + 2 * EXT_BYTES]);
    write("claim.bin", &claim);
    write("proof.bin", &proof);
    let honest = mutation(Target::Proof, Kind::None, 0, 0, "honest");
    let lines: String = once(honest)
        .chain(mutations(&claim, log_inv_rate, &proof, count, seed))
        .map(|m| {
            let target = match m.target {
                Target::Proof => "proof",
                Target::Claim => "claim",
                Target::Rate => "rate",
            };
            let kind = match m.kind {
                Kind::None => "none",
                Kind::Flip => "flip",
                Kind::Cut => "cut",
                Kind::Append => "append",
                Kind::Replace => "replace",
                Kind::Set => "set",
            };
            let verdict = verdict(m, &claim, log_inv_rate, &proof);
            format!("{target} {kind} {} {} {verdict} {}\n", m.a, m.b, m.name)
        })
        .collect();
    write("mutations.txt", lines.as_bytes());
    proof.len()
}

fn main() {
    let out = PathBuf::from(std::env::args().nth(1).expect("an output directory"));
    let count = std::env::args()
        .nth(2)
        .map_or(40, |count| count.parse().expect("a number of mutations"));
    let every_rate = MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE;
    let shapes = [16, 17]
        .into_iter()
        .flat_map(|n| every_rate.clone().map(move |log_inv_rate| (n, log_inv_rate)))
        .chain([(19, 1), (20, 1)]);
    for (n, log_inv_rate) in shapes {
        let length = write_case(&out.join(format!("{n}-{log_inv_rate}")), n, log_inv_rate, count);
        println!("{n}-{log_inv_rate}: {length} proof bytes");
    }
}

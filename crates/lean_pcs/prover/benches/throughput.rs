//! leanPCS against the leanVM PCS of the stable tree at the same first fold: each scheme commits the same random stack
//! of `2^PCS_LOG_N` `K` words at inverse rate `2^PCS_LOG_INV_RATE` with its OOD sample, opens it at one point claim on
//! the whole stack and the OOD claim, and verifies the proof. Each pass runs the leanVM PCS and then leanPCS with the
//! same IV, so drift and allocator state touch both schemes alike, and each pass has its own IV, so the proof bytes of
//! the passes are independent samples. The passes follow [`bench_harness::Plan::from_env`] (`BENCH_REPEAT`,
//! `BENCH_COOLDOWN`), and `BENCH_TRACING` prints the final pass's trace tree. leanPCS folds
//! `min(INITIAL_FOLDING_FACTOR, log_n - 13)` lanes first, so a smaller `log_n` needs a build of the stable PCS with that
//! `INITIAL_FOLDING_FACTOR`.
//!
//! ```text
//! PCS_LOG_N=20 PCS_LOG_INV_RATE=1 BENCH_REPEAT=5 cargo bench -p lean_pcs_prover --bench throughput
//! ```

use std::array::from_fn;
use std::time::Instant;

use bench_harness::{Plan, env_usize};
use pcs::{RingSwitchOpen, StackClaim};
use primitives::field::{F64, F128};
use primitives::multilinear::mle_eval_par;
use primitives::transcript::ProverState;
use rand::{Rng, SeedableRng, rngs::StdRng};
use tracing::{Span, info_span};
use verifier::{
    BATCH_GRINDING_BITS, Digest, E, INITIAL_FOLDING_FACTOR, MIN_LOG_INV_RATE, OOD_GRINDING_BITS, RING_MAP_WIDTH,
    Transcript, eq_eval, read_ood, verify_stacked_opening,
};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

/// The proof bytes and the commit, open and verify seconds of each pass of one scheme.
#[derive(Default)]
struct Samples {
    bytes: Vec<f64>,
    times: [Vec<f64>; 3],
}

/// `f` in `span`, its wall time pushed to `times`.
fn timed<T>(times: &mut Vec<f64>, span: Span, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let out = span.in_scope(f);
    times.push(t.elapsed().as_secs_f64());
    out
}

/// The `q` quantile of `xs`, linearly interpolated between the sorted samples.
fn quantile(xs: &[f64], q: f64) -> f64 {
    let mut sorted = xs.to_vec();
    sorted.sort_by(f64::total_cmp);
    let (rank, last) = (q * (sorted.len() - 1) as f64, sorted.len() - 1);
    let (low, frac) = (rank.floor() as usize, rank.fract());
    sorted[low] + frac * (sorted[(low + 1).min(last)] - sorted[low])
}

/// The mean and the sample standard deviation of `xs`.
fn mean_sd(xs: &[f64]) -> (f64, f64) {
    let mean = xs.iter().sum::<f64>() / xs.len() as f64;
    let var = xs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (xs.len() - 1).max(1) as f64;
    (mean, var.sqrt())
}

fn main() {
    bench_harness::init_tracing_from_env();

    let log_n = env_usize("PCS_LOG_N", 20);
    let log_inv_rate = env_usize("PCS_LOG_INV_RATE", MIN_LOG_INV_RATE);
    let levels = lean_pcs_verifier::zk_levels(log_n, log_inv_rate).expect("a shape of the leanPCS table");
    assert_eq!(
        levels[0].fold, INITIAL_FOLDING_FACTOR,
        "the comparison needs the same first fold"
    );
    let plan = Plan::from_env();
    let trace_span = info_span!("leanPCS against the leanVM PCS", log_n, log_inv_rate).entered();

    let mut rng = StdRng::seed_from_u64(0x0192_0000 ^ log_n as u64);
    let stack: Vec<F64> = (0..1usize << log_n).map(|_| F64(rng.random())).collect();
    let low_point: Vec<F128> = (0..log_n).map(|_| F128::new(rng.random(), rng.random())).collect();
    let point: Vec<E> = low_point.iter().map(|&p| E::from(p)).collect();
    let value = E::from(mle_eval_par(&stack, &low_point));
    let claims = [StackClaim { offset: 0, low_point }];
    let no_ring = RingSwitchOpen {
        offset: 0,
        points: Vec::new(),
    };
    let whole_stack = || -> verifier::StackClaim<'_> { (Box::new(|x: &[E]| eq_eval(&point, x)), value) };

    // The warmup pass has IV 0 and its samples are dropped below.
    let (mut leanvm, mut lean_pcs, mut pass) = (Samples::default(), Samples::default(), 0u64);
    plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        let mut iv = [0; 32];
        iv[..8].copy_from_slice(&pass.to_le_bytes());
        let iv = Digest(iv);
        pass += 1;
        {
            let _scheme = info_span!("leanVM PCS").entered();
            let [commit, open, verify] = &mut leanvm.times;
            let mut ps = ProverState::new(iv.words(), [0; 4]);
            let committed = timed(commit, info_span!("Commit"), || {
                pcs::commit(&mut ps, &stack, log_n, log_inv_rate)
            });
            let message = stack.clone();
            timed(open, info_span!("Open"), || {
                pcs::open(&mut ps, committed, message, &claims, &no_ring)
            });
            let proof = ps.into_proof();
            // `pcs::open` grinds and samples the ring switch's map challenges with no ring claim too.
            let verdict = timed(verify, info_span!("Verify"), || {
                let mut transcript = Transcript::new(&proof, iv, Digest([0; 32]), true);
                let halves = transcript.next_scalars(2)?;
                let root = Digest::from_halves(halves[0], halves[1]);
                let ood = read_ood(&mut transcript, log_n, OOD_GRINDING_BITS)?;
                transcript.grind_check(BATCH_GRINDING_BITS)?;
                transcript.samples(2 * RING_MAP_WIDTH);
                let (lanes, claims) = (1 << INITIAL_FOLDING_FACTOR, [whole_stack(), ood]);
                verify_stacked_opening(&mut transcript, root, log_n, lanes, log_inv_rate, &claims)?;
                transcript.finish().map(drop)
            });
            assert_eq!(verdict, Ok(()), "the leanVM PCS proof verifies");
            leanvm.bytes.push(proof.len() as f64);
        }
        let _scheme = info_span!("leanPCS").entered();
        let [commit, open, verify] = &mut lean_pcs.times;
        let mut ps = ProverState::new(iv.words(), [0; 4]);
        let committed = timed(commit, info_span!("Commit"), || {
            lean_pcs_prover::commit(&mut ps, &stack, log_n, log_inv_rate, &mut rng)
        });
        timed(open, info_span!("Open"), || {
            lean_pcs_prover::open(&mut ps, committed, &claims, &mut rng)
        });
        let proof = ps.into_proof();
        let verdict = timed(verify, info_span!("Verify"), || {
            let mut transcript = Transcript::new(&proof, iv, Digest([0; 32]), true);
            let halves = transcript.next_scalars(2)?;
            let root = Digest::from_halves(halves[0], halves[1]);
            let ood = read_ood(&mut transcript, log_n, OOD_GRINDING_BITS)?;
            let (nrows, claims) = (1 << INITIAL_FOLDING_FACTOR, [whole_stack(), ood]);
            lean_pcs_verifier::verify_zk_stacked_opening(&mut transcript, root, log_n, nrows, log_inv_rate, &claims)?;
            transcript.finish().map(drop)
        });
        assert_eq!(verdict, Ok(()), "the leanPCS proof verifies");
        lean_pcs.bytes.push(proof.len() as f64);
    });
    let drop_warmup = |s: Samples| Samples {
        bytes: s.bytes[1..].to_vec(),
        times: s.times.map(|t| t[1..].to_vec()),
    };
    let (leanvm, lean_pcs) = (drop_warmup(leanvm), drop_warmup(lean_pcs));

    // The trace tree renders when its root span closes: before the report.
    drop(trace_span);

    let repeat = plan.repeat;
    println!("\n2^{log_n} words, rate 1/2^{log_inv_rate}, {repeat} alternating passes, ms as median min p90/p10");
    for (name, samples) in [("leanVM PCS", &leanvm), ("leanPCS", &lean_pcs)] {
        let (mean, sd) = mean_sd(&samples.bytes);
        let [commit, open, verify] = samples.times.each_ref().map(|t| {
            let (median, min, ratio) = (quantile(t, 0.5), quantile(t, 0.0), quantile(t, 0.9) / quantile(t, 0.1));
            format!("{:.3} {:.3} {ratio:.2}", median * 1e3, min * 1e3)
        });
        println!("  {name:<10}  bytes {mean:.1} sd {sd:.1}  ms: {commit}  {open}  {verify}");
    }
    // The standard error of the ratio of the two mean byte counts, to first order, the passes independent.
    let ((base, base_sd), (zk, zk_sd)) = (mean_sd(&leanvm.bytes), mean_sd(&lean_pcs.bytes));
    let se = 100.0 * ((zk_sd.powi(2) + (zk / base * base_sd).powi(2)) / leanvm.bytes.len() as f64).sqrt() / base;
    let [commit, open, verify] =
        from_fn(|i| 100.0 * (quantile(&lean_pcs.times[i], 0.5) / quantile(&leanvm.times[i], 0.5) - 1.0));
    let bytes = 100.0 * (zk / base - 1.0);
    println!("  leanPCS overhead %: bytes {bytes:+.3} se {se:.3}  median ms: {commit:+.1}  {open:+.1}  {verify:+.1}");
}

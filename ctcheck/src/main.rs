//! Empirical constant-time tests for secp384k1.
//!
//! ```text
//! ctcheck timing [--samples N] [--threshold T] [target...]
//! ctcheck memcheck <target>          # run under: valgrind --error-exitcode=9 ...
//! ctcheck list
//! ```
//!
//! `timing` is a dudect-style test (Reparaz, Balasch and Verbauwhede, 2017):
//! it runs a function on inputs from two classes, a fixed input and random
//! inputs, in random order, and applies Welch's t-test to the two sets of
//! timings, on the raw data and after cropping the slowest measurements at
//! several percentiles. A large |t| means the running time depends on the
//! input. A small one means only that no dependence was seen in this run, on
//! this machine, with this many samples.
//!
//! `memcheck` is a ctgrind-style test (Langley, 2010). The secret is built
//! from memory that Valgrind's memcheck tracks as uninitialised. Memcheck
//! reports any conditional branch or memory address that depends on such a
//! value, which is exactly the secret-dependent control flow and indexing
//! that constant-time code must not have.
//!
//! Each target comes with a positive control (`leaky_*`) that is known to
//! leak, so that a clean result for the real targets means the tool can see
//! leaks and did not see one.

use std::alloc::{alloc, dealloc, Layout};
use std::hint::black_box;
use std::process::ExitCode;
use std::time::Instant;

use secp384k1::ct::hooks::{base_mult_blinded, base_mult_ct, field_from_limbs, scalar_from_limbs};
use secp384k1::{scalar_base_mult, Blinding, FieldVal, PrivateKey, Scalar};

// ---------------------------------------------------------------------------
// Randomness (xoshiro-style splitmix; this is a test tool, not a CSPRNG).

struct Rng(u64);

impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn bytes48(&mut self) -> [u8; 48] {
        let mut b = [0u8; 48];
        for c in b.chunks_mut(8) {
            c.copy_from_slice(&self.u64().to_le_bytes());
        }
        b
    }
    fn scalar(&mut self) -> Scalar {
        Scalar::from_bytes_reduced(&self.bytes48()).0
    }
    fn field(&mut self) -> FieldVal {
        FieldVal::from_bytes_reduced(&self.bytes48()).0
    }
}

// ---------------------------------------------------------------------------
// Targets.

/// How to draw the fixed-class input.
#[derive(Clone, Copy)]
enum Fixed {
    /// The value zero, or the scalar with no set digits.
    Zero,
    /// A value with every limb all ones.
    Ones,
    /// A small value, so that most digits are zero.
    Small,
}

/// A function under test and how to feed it.
struct Target {
    name: &'static str,
    /// Whether a leak is the expected outcome (a positive control).
    leaky: bool,
    /// Builds one input for the given class and runs the function once,
    /// returning the elapsed time in nanoseconds. Input construction is kept
    /// out of the timed region.
    run: fn(class: u8, fixed: Fixed, rng: &mut Rng, ctx: &mut Ctx) -> u64,
    /// For `memcheck`: runs the function once with a secret built from
    /// uninitialised memory.
    secret: fn(&mut Ctx),
}

struct Ctx {
    blind: Blinding,
    keys: Vec<PrivateKey>,
    fixed_key: PrivateKey,
}

fn fixed_limbs(f: Fixed) -> [u64; 6] {
    match f {
        Fixed::Zero => [0; 6],
        Fixed::Ones => [u64::MAX; 6],
        Fixed::Small => [3, 0, 0, 0, 0, 0],
    }
}

fn timed<R>(f: impl FnOnce() -> R) -> u64 {
    let t = Instant::now();
    black_box(f());
    t.elapsed().as_nanos() as u64
}

/// Returns `fixed` for class 0 and `random` otherwise.
///
/// Both candidates are built before this is called, so the two classes run the
/// same code ahead of the timed region. Building the random value only for
/// class 1 made `scalar_mul` exceed the threshold with no difference in the
/// function under test.
fn select<T: Copy>(class: u8, fixed: T, random: T) -> T {
    let both = black_box([fixed, random]);
    black_box(both[black_box(class as usize)])
}

/// A scalar for the given class: the fixed pattern, or a random value.
fn pick_scalar(class: u8, fixed: Fixed, rng: &mut Rng) -> Scalar {
    let pattern = match fixed {
        Fixed::Zero => Scalar::ZERO,
        // n - 1, whose digits are nearly all ones.
        Fixed::Ones => Scalar::ONE.negate(),
        Fixed::Small => Scalar::from_u64(3),
    };
    select(class, pattern, rng.scalar())
}

fn pick_field(class: u8, fixed: Fixed, rng: &mut Rng) -> FieldVal {
    let pattern = field_from_limbs(fixed_limbs(fixed)).normalize();
    select(class, pattern, rng.field())
}

/// A buffer of memory that memcheck sees as uninitialised.
struct Uninit {
    ptr: *mut u64,
    layout: Layout,
}

impl Uninit {
    fn new(words: usize) -> Uninit {
        let layout = Layout::array::<u64>(words).unwrap();
        // SAFETY: the layout has nonzero size. The memory is deliberately
        // left uninitialised and only copied, never branched on.
        let ptr = unsafe { alloc(layout) } as *mut u64;
        assert!(!ptr.is_null());
        Uninit { ptr, layout }
    }
    fn limbs6(&self) -> [u64; 6] {
        let mut out = [0u64; 6];
        for (i, o) in out.iter_mut().enumerate() {
            // SAFETY: in bounds. The read is of uninitialised memory, which
            // is the point of the test; the value is only moved around.
            *o = unsafe { std::ptr::read_volatile(self.ptr.add(i)) };
        }
        out
    }
}

impl Drop for Uninit {
    fn drop(&mut self) {
        // SAFETY: allocated with the same layout.
        unsafe { dealloc(self.ptr as *mut u8, self.layout) };
    }
}

/// A scalar below n built from undefined memory: clearing the top bits keeps
/// it below n without branching, and the bits that remain are all secret.
fn undefined_scalar() -> Scalar {
    let u = Uninit::new(6);
    let mut l = u.limbs6();
    l[5] &= 0x7fff_ffff_ffff_ffff;
    scalar_from_limbs(l)
}

fn undefined_field() -> FieldVal {
    let u = Uninit::new(6);
    let mut l = u.limbs6();
    l[5] &= 0x7fff_ffff_ffff_ffff;
    field_from_limbs(l)
}

fn targets() -> Vec<Target> {
    vec![
        Target {
            name: "field_mul",
            leaky: false,
            run: |c, f, r, _| {
                let (a, b) = (pick_field(c, f, r), r.field());
                timed(|| a * b)
            },
            secret: |_| {
                let (a, b) = (undefined_field(), undefined_field());
                black_box(a * b);
            },
        },
        Target {
            name: "field_square",
            leaky: false,
            run: |c, f, r, _| {
                let a = pick_field(c, f, r);
                timed(|| a.square())
            },
            secret: |_| {
                black_box(undefined_field().square());
            },
        },
        Target {
            name: "field_inverse_ct",
            leaky: false,
            run: |c, f, r, _| {
                let a = pick_field(c, f, r);
                timed(|| a.inverse())
            },
            secret: |_| {
                black_box(undefined_field().inverse());
            },
        },
        Target {
            name: "scalar_mul",
            leaky: false,
            run: |c, f, r, _| {
                let (a, b) = (pick_scalar(c, f, r), r.scalar());
                timed(|| a * b)
            },
            secret: |_| {
                let (a, b) = (undefined_scalar(), undefined_scalar());
                black_box(a * b);
            },
        },
        Target {
            name: "scalar_inverse_ct",
            leaky: false,
            run: |c, f, r, _| {
                let a = pick_scalar(c, f, r);
                timed(|| a.inverse())
            },
            secret: |_| {
                black_box(undefined_scalar().inverse());
            },
        },
        Target {
            name: "base_mult_ct",
            leaky: false,
            run: |c, f, r, _| {
                let k = pick_scalar(c, f, r);
                timed(|| base_mult_ct(&k))
            },
            secret: |_| {
                black_box(base_mult_ct(&undefined_scalar()));
            },
        },
        Target {
            name: "base_mult_blinded",
            leaky: false,
            run: |c, f, r, ctx| {
                let k = pick_scalar(c, f, r);
                let z = r.field();
                timed(|| base_mult_blinded(&k, &ctx.blind, &z))
            },
            secret: |ctx| {
                let z = FieldVal::from_bytes_reduced(&[0x42; 48]).0;
                black_box(base_mult_blinded(&undefined_scalar(), &ctx.blind, &z));
            },
        },
        Target {
            name: "sign",
            leaky: false,
            // Class 0 signs with one fixed key, class 1 with random keys.
            run: |c, _, r, ctx| {
                let msg = [7u8; 32];
                let random = &ctx.keys[(r.u64() % 64) as usize];
                let key = select(c, &ctx.fixed_key, random);
                timed(|| key.sign(&msg, None))
            },
            secret: |_| {
                let key = PrivateKey::from_scalar_for_testing(undefined_scalar());
                black_box(key.sign(&[7u8; 32], Some(&[1u8; 48])).ok());
            },
        },
        Target {
            name: "sign_blinded",
            leaky: false,
            run: |c, _, r, ctx| {
                let msg = [7u8; 32];
                let rand = r.bytes48();
                let random = &ctx.keys[(r.u64() % 64) as usize];
                let key = select(c, &ctx.fixed_key, random);
                timed(|| key.sign_blinded(&msg, None, &ctx.blind, &rand))
            },
            secret: |ctx| {
                let key = PrivateKey::from_scalar_for_testing(undefined_scalar());
                black_box(
                    key.sign_blinded(&[7u8; 32], Some(&[1u8; 48]), &ctx.blind, &[9u8; 48])
                        .ok(),
                );
            },
        },
        // Positive controls: variable-time code on secret-like input.
        Target {
            name: "leaky_scalar_base_mult",
            leaky: true,
            run: |c, f, r, _| {
                let k = pick_scalar(c, f, r);
                timed(|| scalar_base_mult(&k))
            },
            secret: |_| {
                black_box(scalar_base_mult(&undefined_scalar()));
            },
        },
        Target {
            name: "leaky_field_inverse_var",
            leaky: true,
            run: |c, f, r, _| {
                let a = pick_field(c, f, r);
                timed(|| a.inverse_var())
            },
            secret: |_| {
                black_box(undefined_field().inverse_var());
            },
        },
    ]
}

// ---------------------------------------------------------------------------
// Statistics.

#[derive(Default, Clone, Copy)]
struct Moments {
    n: f64,
    mean: f64,
    m2: f64,
}

impl Moments {
    fn push(&mut self, x: f64) {
        self.n += 1.0;
        let d = x - self.mean;
        self.mean += d / self.n;
        self.m2 += d * (x - self.mean);
    }
}

fn welch_t(a: &Moments, b: &Moments) -> f64 {
    if a.n < 2.0 || b.n < 2.0 {
        return 0.0;
    }
    let (va, vb) = (a.m2 / (a.n - 1.0), b.m2 / (b.n - 1.0));
    let denom = (va / a.n + vb / b.n).sqrt();
    if denom == 0.0 {
        return 0.0;
    }
    (a.mean - b.mean) / denom
}

/// The largest |t| over the raw data and over crops that keep the fastest
/// 50, 75, 90, 95 and 99 percent of the pooled measurements (dudect's
/// defence against interrupts and other upward outliers).
fn max_t(class0: &[u64], class1: &[u64]) -> (f64, &'static str) {
    let mut pooled: Vec<u64> = class0.iter().chain(class1).copied().collect();
    pooled.sort_unstable();
    let cuts: [(f64, &str); 6] = [
        (1.0, "raw"),
        (0.99, "p99"),
        (0.95, "p95"),
        (0.90, "p90"),
        (0.75, "p75"),
        (0.50, "p50"),
    ];
    let mut best = (0.0f64, "raw");
    for (q, name) in cuts {
        let limit = pooled[((pooled.len() - 1) as f64 * q) as usize];
        let (mut a, mut b) = (Moments::default(), Moments::default());
        for &x in class0 {
            if x <= limit {
                a.push(x as f64);
            }
        }
        for &x in class1 {
            if x <= limit {
                b.push(x as f64);
            }
        }
        let t = welch_t(&a, &b).abs();
        if t > best.0 {
            best = (t, name);
        }
    }
    best
}

// ---------------------------------------------------------------------------

fn make_ctx(rng: &mut Rng) -> Ctx {
    let keys = (0..64)
        .map(|_| {
            let mut b = rng.bytes48();
            b[0] &= 0x7f;
            PrivateKey::from_bytes(&b).unwrap()
        })
        .collect();
    let mut fb = [0x5au8; 48];
    fb[0] = 0x01;
    Ctx {
        blind: Blinding::new(&rng.bytes48()),
        keys,
        fixed_key: PrivateKey::from_bytes(&fb).unwrap(),
    }
}

fn timing(args: &[String]) -> ExitCode {
    let mut samples = 20_000usize;
    let mut threshold = 10.0f64;
    let mut names = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--samples" => samples = it.next().and_then(|v| v.parse().ok()).expect("--samples N"),
            "--threshold" => {
                threshold = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .expect("--threshold T")
            }
            n => names.push(n.to_string()),
        }
    }

    let mut rng = Rng(0x1234_5678_9abc_def0 ^ Instant::now().elapsed().as_nanos() as u64);
    let mut ctx = make_ctx(&mut rng);
    let all = targets();
    let chosen: Vec<&Target> = all
        .iter()
        .filter(|t| names.is_empty() || names.iter().any(|n| n == t.name))
        .collect();

    println!(
        "arch {} os {} samples/class {}, leak threshold |t| > {}",
        std::env::consts::ARCH,
        std::env::consts::OS,
        samples,
        threshold
    );
    println!(
        "{:<26} {:>9} {:>6}  {:<8} verdict",
        "target", "max|t|", "crop", "fixed"
    );
    let mut bad = false;
    for t in chosen {
        // Run each target against several fixed-class patterns.
        let patterns: &[(Fixed, &str)] = match t.name {
            "sign" | "sign_blinded" => &[(Fixed::Zero, "key")],
            _ => &[
                (Fixed::Zero, "zero"),
                (Fixed::Ones, "ones"),
                (Fixed::Small, "small"),
            ],
        };
        for &(fixed, label) in patterns {
            // Warm up caches, branch predictors and the lazily built tables.
            let mut sink = 0u64;
            for i in 0..200 {
                sink ^= (t.run)((i & 1) as u8, fixed, &mut rng, &mut ctx);
            }
            black_box(sink);

            let (mut c0, mut c1) = (Vec::with_capacity(samples), Vec::with_capacity(samples));
            while c0.len() < samples || c1.len() < samples {
                let class = (rng.u64() & 1) as u8;
                let ns = (t.run)(class, fixed, &mut rng, &mut ctx);
                match class {
                    0 if c0.len() < samples => c0.push(ns),
                    1 if c1.len() < samples => c1.push(ns),
                    _ => {}
                }
            }
            let (tmax, crop) = max_t(&c0, &c1);
            let leak = tmax > threshold;
            let verdict = match (t.leaky, leak) {
                (false, false) => "no leak seen",
                (false, true) => {
                    bad = true;
                    "LEAK SUSPECTED"
                }
                (true, true) => "leak found (expected: positive control)",
                (true, false) => {
                    bad = true;
                    "CONTROL NOT DETECTED"
                }
            };
            println!(
                "{:<26} {:>9.2} {:>6}  {:<8} {}",
                t.name, tmax, crop, label, verdict
            );
        }
    }
    if bad {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn memcheck(args: &[String]) -> ExitCode {
    let mut rng = Rng(1);
    let mut ctx = make_ctx(&mut rng);
    let all = targets();
    let Some(name) = args.first() else {
        eprintln!("usage: ctcheck memcheck <target>");
        return ExitCode::from(2);
    };
    let Some(t) = all.iter().find(|t| t.name == name) else {
        eprintln!("unknown target {name}");
        return ExitCode::from(2);
    };
    (t.secret)(&mut ctx);
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("timing") => timing(&args[1..]),
        Some("memcheck") => memcheck(&args[1..]),
        Some("list") => {
            for t in targets() {
                println!(
                    "{}{}",
                    t.name,
                    if t.leaky { "  (positive control)" } else { "" }
                );
            }
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("usage: ctcheck timing [--samples N] [--threshold T] [target...] | memcheck <target> | list");
            ExitCode::from(2)
        }
    }
}

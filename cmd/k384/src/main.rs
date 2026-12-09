//! Command `k384` searches for, derives and verifies parameters of 384-bit
//! analogues of secp256k1.
//!
//! ```text
//! k384 search -k 384 -m 0 -from 1 -to 1000000
//! k384 params -k 384 -m 0 -c 464289 -b 7
//! k384 verify
//! k384 lean -c 464289 -b 7 -name Preferred
//! ```

mod lean;

use std::collections::HashMap;
use std::process::exit;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::Mutex;

use curvesearch::bigint::BigInt;
use curvesearch::{embedding_degree_above, is_primitive_root, six_orders, smooth_part, Curve, Glv};

const USAGE: &str = "usage: k384 search|params|verify|lean|limbs";

/// Builds `p = 2^k - 2^m - c`, where `m = 0` drops the middle term.
pub(crate) fn prime(k: u32, m: u32, c: i64) -> BigInt {
    let mut p = BigInt::one().shl(k as usize);
    if m > 0 {
        p = p.sub(&BigInt::one().shl(m as usize));
    }
    p.sub(&BigInt::from_i64(c))
}

/// One prime-order curve found by the search.
struct Hit {
    c: i64,
    p_mod4: u64,
    n_below_p: bool,
    n_bits: usize,
    b_min: i64,
    is_b7: bool,
    twist_h: BigInt,
    twist_bits: usize,
    twist_ok: bool,
    embed_ok: bool,
    n: BigInt,
}

/// Examines one value of `c` and returns every prime-order sextic twist.
fn scan(k: u32, m: u32, c: i64, max_b: i64) -> Vec<Hit> {
    let p = prime(k, m, c);
    if p.rem_u64(3) != 1 {
        return Vec::new();
    }
    if !p.is_probably_prime(20) {
        return Vec::new();
    }
    let Ok(orders) = six_orders(&p) else {
        return Vec::new();
    };

    let mut hits = Vec::new();
    for n in &orders {
        if !n.is_probably_prime(20) {
            continue;
        }

        let mut h = Hit {
            c,
            p_mod4: p.rem_u64(4),
            n_below_p: *n < p,
            n_bits: n.bit_len(),
            b_min: 0,
            is_b7: false,
            twist_h: BigInt::one(),
            twist_bits: 0,
            twist_ok: false,
            embed_ok: false,
            n: n.clone(),
        };

        // Find the smallest positive b whose curve has this order.
        for b in 1..=max_b {
            let cv = Curve::new(p.clone(), BigInt::from_i64(b));
            if cv.order(&orders).as_ref() == Some(n) {
                if h.b_min == 0 {
                    h.b_min = b;
                }
                if b == 7 {
                    h.is_b7 = true;
                }
            }
            if h.b_min != 0 && b >= 7 {
                break;
            }
        }

        // The quadratic twist has order 2(p+1) - n.
        let tw = p.add_u64(1).shl(1).sub(n);
        let (sm, rem) = smooth_part(&tw, 1 << 16);
        h.twist_h = sm;
        h.twist_bits = rem.bit_len();
        h.twist_ok = rem.is_probably_prime(20);
        h.embed_ok = embedding_degree_above(&p, n, 2000);

        hits.push(h);
    }
    hits
}

/// A small flag parser in the style of Go's `flag` package: `-name value`,
/// `--name value` and `-name=value`.
struct Flags {
    vals: HashMap<String, String>,
}

impl Flags {
    fn parse(args: &[String], known: &[(&str, &str)]) -> Flags {
        let mut vals: HashMap<String, String> = known
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        let mut i = 0;
        while i < args.len() {
            let a = args[i].trim_start_matches('-');
            let (name, inline) = match a.split_once('=') {
                Some((n, v)) => (n.to_string(), Some(v.to_string())),
                None => (a.to_string(), None),
            };
            if !args[i].starts_with('-') || !vals.contains_key(&name) {
                eprintln!("unknown or malformed flag {:?}", args[i]);
                exit(2);
            }
            let v = match inline {
                Some(v) => v,
                None => {
                    i += 1;
                    match args.get(i) {
                        Some(v) => v.clone(),
                        None => {
                            eprintln!("flag -{name} needs a value");
                            exit(2);
                        }
                    }
                }
            };
            vals.insert(name, v);
            i += 1;
        }
        Flags { vals }
    }

    fn num<T: std::str::FromStr>(&self, name: &str) -> T {
        match self.vals[name].parse() {
            Ok(v) => v,
            Err(_) => {
                eprintln!("bad value for -{name}: {:?}", self.vals[name]);
                exit(2);
            }
        }
    }
}

fn search(args: &[String]) {
    let workers_default = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .to_string();
    let fl = Flags::parse(
        args,
        &[
            ("k", "384"),
            ("m", "0"),
            ("from", "1"),
            ("to", "1000000"),
            ("maxb", "200"),
            ("workers", &workers_default),
            ("pmod4", "0"),
        ],
    );
    let (k, m): (u32, u32) = (fl.num("k"), fl.num("m"));
    let (from, to): (i64, i64) = (fl.num("from"), fl.num("to"));
    let max_b: i64 = fl.num("maxb");
    let workers: usize = fl.num::<usize>("workers").max(1);
    let mod4: i64 = fl.num("pmod4");

    // 2^k and 2^m are both 0 mod 4, so p mod 4 depends on c alone.
    if k < 2 || (m > 0 && m < 2) {
        eprintln!("k and m must be at least 2");
        exit(2);
    }
    // p must be odd.
    let skip = |c: i64| c % 2 == 0 || (mod4 != 0 && (4 - c % 4) % 4 != mod4);

    const CHUNK: i64 = 1 << 14;
    let next = AtomicI64::new(from);
    let all: Mutex<Vec<Hit>> = Mutex::new(Vec::new());

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let start = next.fetch_add(CHUNK, Ordering::Relaxed);
                if start > to {
                    break;
                }
                let end = (start + CHUNK - 1).min(to);
                let mut local = Vec::new();
                for c in start..=end {
                    if skip(c) {
                        continue;
                    }
                    local.extend(scan(k, m, c, max_b));
                }
                all.lock().unwrap().extend(local);
            });
        }
    });

    let mut all = all.into_inner().unwrap();
    all.sort_by(|a, b| a.c.cmp(&b.c).then_with(|| a.n.cmp(&b.n)));

    println!("c\tp%4\tn<p\tnbits\tbmin\tb7\ttwist_h\ttwist_rem_bits\ttwist_rem_prime\tembed>2000");
    for h in &all {
        println!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            h.c,
            h.p_mod4,
            h.n_below_p,
            h.n_bits,
            h.b_min,
            h.is_b7,
            h.twist_h,
            h.twist_bits,
            h.twist_ok,
            h.embed_ok
        );
    }
}

/// Computes and checks every parameter of one curve. It returns an error
/// when a claim fails.
pub(crate) fn derive(
    k: u32,
    m: u32,
    c: i64,
    b: i64,
    verbose: bool,
) -> Result<(BigInt, Glv), String> {
    let p = prime(k, m, c);
    if !p.is_probably_prime(64) {
        return Err("p is not prime".into());
    }
    let orders = six_orders(&p).map_err(|e| e.to_string())?;

    let cv = Curve::new(p.clone(), BigInt::from_i64(b));
    let n = cv
        .order(&orders)
        .ok_or("could not identify the group order")?;
    if !n.is_probably_prime(64) {
        return Err(format!("group order {n:x} is not prime"));
    }

    let g = cv.generator();
    let (gx, gy) = cv.to_affine(&g);
    if !cv.mul(&n, &g).is_infinity() {
        return Err("n*G is not the identity".into());
    }

    let glv = cv.derive_glv(&n, &g).map_err(|e| e.to_string())?;
    let bits = glv.check(&cv, &n, &g).map_err(|e| e.to_string())?;

    let tw = p.add_u64(1).shl(1).sub(&n);
    let (sm, rem) = smooth_part(&tw, 1 << 20);

    if verbose {
        println!("p       = 0x{p:x}");
        println!("p mod 4 = {}, p mod 3 = {}", p.rem_u64(4), p.rem_u64(3));
        println!("b       = {b}");
        println!("n       = 0x{n:x} ({} bits, n<p: {})", n.bit_len(), n < p);
        println!(
            "2^k - n = {} bits",
            BigInt::one().shl(k as usize).sub(&n).bit_len()
        );
        println!("Gx      = 0x{gx:x}");
        println!("Gy      = 0x{gy:x}");
        println!(
            "twist   = {sm} * ({}-bit remainder, prime: {})",
            rem.bit_len(),
            rem.is_probably_prime(64)
        );
        println!(
            "embedding degree > 100000: {}",
            embedding_degree_above(&p, &n, 100_000)
        );
        println!("beta    = 0x{:x}", glv.beta);
        println!("lambda  = 0x{:x}", glv.lambda);
        println!("A       = ({}, {})", glv.a[0], glv.a[1]);
        println!("B       = ({}, {})", glv.b[0], glv.b[1]);
        println!("split halves are below 2^{bits} in magnitude");

        // The curve over F_n with p points, which forms a 2-cycle with this
        // one in the way secq256k1 does with secp256k1.
        if let Ok(dual) = six_orders(&n) {
            for bb in 1..1000i64 {
                let dc = Curve::new(n.clone(), BigInt::from_i64(bb));
                if dc.order(&dual).as_ref() == Some(&p) {
                    println!("cycle partner: y^2 = x^3 + {bb} over F_n has p points");
                    break;
                }
            }
        }
    }

    Ok((n, glv))
}

fn params(args: &[String]) {
    let fl = Flags::parse(
        args,
        &[("k", "384"), ("m", "0"), ("c", "464289"), ("b", "7")],
    );
    if let Err(e) = derive(fl.num("k"), fl.num("m"), fl.num("c"), fl.num("b"), true) {
        eprintln!("FAIL: {e}");
        exit(1);
    }
}

fn hex(s: &str) -> BigInt {
    BigInt::from_hex(s).unwrap_or_else(|| panic!("bad hex {s}"))
}

fn dec(s: &str) -> BigInt {
    BigInt::from_dec(s).unwrap_or_else(|| panic!("bad decimal {s}"))
}

/// Re-derives the constants published on the btcd `docs/k384-curves` branch
/// and compares them with the published values. It does not use a point
/// counting algorithm. The group order is pinned down by the six orders the
/// CM theory allows together with a point of prime order `n`.
fn verify() {
    let mut fail = false;
    let mut check = |name: &str, ok: bool| {
        if !ok {
            fail = true;
        }
        println!("{name:<58} {}", if ok { "ok" } else { "FAIL" });
    };
    let one = BigInt::one();

    // The preferred candidate, p = 2^384 - 464289.
    let n1 = hex("ffffffffffffffffffffffffffffffffffffffffffffffffb9507b9c95e5c43bdca695014908513bac3f5f316d7b5103");
    let beta = hex("114bc6c1ab890315fab6e837fe1ec8a83f710d4d0a65dfb956f78f76e045481fc8fa88ce1d17ada6c968b2e31433f4e7");
    let lam = hex("1b6be8e4d61f4a7aa9344b2feb94c649a703326b78a7d6a79548a9be408d99259c8ad2e47e3db7e2018eedfd8bb9ffc7");
    let pub_a = [
        dec("4455985839122158548304480817625371162995140355045618113817"),
        dec("-2722779631016413538474346945007139991056261296121139086270"),
    ];
    let pub_b = [
        dec("2722779631016413538474346945007139991056261296121139086270"),
        dec("7178765470138572086778827762632511154051401651166757200087"),
    ];

    let r = derive(384, 0, 464289, 7, false);
    check("preferred: p, n prime, n*G = 0, GLV identities", r.is_ok());
    if let Ok((n, glv)) = r {
        let p = prime(384, 0, 464289);
        let cv = Curve::new(p.clone(), BigInt::from_u64(7));
        let g = cv.generator();
        let (gx, _) = cv.to_affine(&g);
        check("preferred: G has x = 1", gx == one);
        check("preferred: n matches the published value", n == n1);
        check("preferred: n < p", n < p);

        let publ = Glv {
            beta: beta.clone(),
            lambda: lam.clone(),
            a: pub_a,
            b: pub_b,
        };
        let bits = publ.check(&cv, &n, &g);
        check(
            "preferred: published beta, lambda, A, B are valid",
            bits.is_ok(),
        );
        check("preferred: published split bound is 2^192", bits == Ok(192));
        check(
            "preferred: derived lambda matches the published value",
            glv.lambda == lam && glv.beta == beta,
        );

        let tw = p.add_u64(1).shl(1).sub(&n);
        let (q, r) = tw.quo_rem(&BigInt::from_u64(9));
        check(
            "preferred: twist order is 9 * (381-bit prime)",
            r.is_zero() && q.bit_len() == 381 && q.is_probably_prime(64),
        );
        check(
            "preferred: embedding degree > 100000",
            embedding_degree_above(&p, &n, 100_000),
        );
    }

    // The original Lean candidate, p = 2^384 - 2^192 - 7036553.
    let n0 = hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD");
    let gy0 = hex("5054EC3878C6B077F6812FE062C7497DA471E352F1C0956B68CCC1A984B9386092D2367B42DD3C5EF8317349DD94DDF5");
    let r = derive(384, 192, 7036553, 7, false);
    check("original: p, n prime, n*G = 0, GLV identities", r.is_ok());
    if let Ok((n, _)) = r {
        let p = prime(384, 192, 7036553);
        let cv = Curve::new(p.clone(), BigInt::from_u64(7));
        let (gx, gy) = cv.to_affine(&cv.generator());
        check("original: n matches the published value", n == n0);
        check("original: G = (1, published Gy)", gx == one && gy == gy0);
        check("original: p < n < 2^384", p < n && n.bit_len() == 384);

        let tw = p.add_u64(1).shl(1).sub(&n);
        let (q, r) = tw.quo_rem(&BigInt::from_u64(160329));
        check(
            "original: twist order is 160329 * (367-bit prime)",
            r.is_zero() && q.bit_len() == 367 && q.is_probably_prime(64),
        );
    }

    // The two twist-optimal candidates found by the wider search. The
    // remaining constants of the b = 7 curve are pinned by the tests of the
    // root crate, which implements it.
    for (name, c, b, n_hex) in [
        (
            "twist-optimal b=7",
            225114369i64,
            7i64,
            "fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71",
        ),
        (
            "twist-optimal b=11",
            3474933,
            11,
            "ffffffffffffffffffffffffffffffffffffffffffffffff543c2d2ad7e2c5dbde01406eb73896c9be6b508b0374d0d1",
        ),
    ] {
        let r = derive(384, 0, c, b, false);
        check(&format!("{name}: p, n prime, n*G = 0, GLV identities"), r.is_ok());
        let Ok((n, _)) = r else { continue };
        check(&format!("{name}: n matches the published value"), n == hex(n_hex));

        let p = prime(384, 0, c);
        check(
            &format!("{name}: n < p and n has 384 bits"),
            n < p && n.bit_len() == 384,
        );
        check(&format!("{name}: p = 3 mod 4"), p.bit(0) && p.bit(1));

        let tw = p.add_u64(1).shl(1).sub(&n);
        let (q, r) = tw.quo_rem(&BigInt::from_u64(3));
        check(
            &format!("{name}: twist order is 3 * (383-bit prime)"),
            r.is_zero() && q.bit_len() == 383 && q.is_probably_prime(64),
        );
        check(
            &format!("{name}: embedding degree > 100000"),
            embedding_degree_above(&p, &n, 100_000),
        );
    }

    // The exact embedding degree of the main curve. The factorization of
    // n - 1 came from GMP-ECM, and it shows that p is a primitive root
    // modulo n.
    let nm1: Vec<BigInt> = [
        "2",
        "3",
        "167",
        "41659816547",
        "183754352803275497638628622673",
        "642104387956438100322252792068265028447413169676402686388923165947313961",
    ]
    .iter()
    .map(|q| dec(q))
    .collect();
    check(
        "twist-optimal b=7: embedding degree is n - 1",
        is_primitive_root(
            &prime(384, 0, 225114369),
            &hex("fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71"),
            &nm1,
        ),
    );

    if fail {
        exit(1);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("{USAGE}");
        exit(2);
    }
    match args[1].as_str() {
        "search" => search(&args[2..]),
        "params" => params(&args[2..]),
        "verify" => verify(),
        "lean" => lean::lean(&args[2..]),
        "limbs" => {
            eprintln!(
                "k384 limbs is not part of the Rust port. It extracts the Lean model of the \
                 limb arithmetic from the Go source with go/parser, and there is no Rust \
                 counterpart. Run it from the reference implementation:\n\n    \
                 cd reference-go && go run ./cmd/k384 limbs > ../lean/K384/Limbs/Gen.lean"
            );
            exit(1);
        }
        _ => {
            eprintln!("{USAGE}");
            exit(2);
        }
    }
}

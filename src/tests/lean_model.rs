//! Conformance of the Rust limb code to the Lean model.
//!
//! `lean/K384/Limbs/Gen.lean` holds the definitions that the Lean theorems in
//! `Limbs/Field.lean` and `Limbs/Scalar.lean` are about. This module reads
//! that file, evaluates every definition with the exact semantics of the
//! primitives in `Limbs/Prim.lean`, and compares each output word with the
//! Rust function of the same name on random and boundary inputs.
//!
//! That ties the Rust code to the proven definitions by testing, the way
//! `TestLimbModel` does for the Go. It is not a proof about the Rust: it
//! establishes agreement on the inputs tried, and nothing about aliasing,
//! about functions outside the model, or about the compiled code.

use std::collections::HashMap;

use super::*;
use crate::arith::{mul_add, sub64};
use crate::field::{fold_carry, mul6, reduce, sqr6};
use crate::scalar::add_d;

const GEN: &str = include_str!("../../lean/K384/Limbs/Gen.lean");
const W: u128 = 1 << 64;

/// A value of the model: a word, or a right-nested tuple of them.
#[derive(Clone, Debug)]
enum Val {
    Word(u128),
    Tuple(Vec<u128>),
}

impl Val {
    fn flat(&self) -> Vec<u128> {
        match self {
            Val::Word(w) => vec![*w],
            Val::Tuple(t) => t.clone(),
        }
    }
}

struct Func {
    params: Vec<String>,
    lets: Vec<(String, String, Vec<String>)>,
    ret: Vec<String>,
}

fn parse(src: &str) -> HashMap<String, Func> {
    let mut funcs = HashMap::new();
    let mut cur: Option<(String, Func)> = None;
    let mut in_sig = false;
    for line in src.lines() {
        if let Some(rest) = line.strip_prefix("def ") {
            if let Some((n, f)) = cur.take() {
                funcs.insert(n, f);
            }
            let name = rest.split_whitespace().next().unwrap().to_string();
            let inside = &rest[rest.find('(').unwrap() + 1..rest.find(" : ℕ)").unwrap()];
            let params = inside.split_whitespace().map(String::from).collect();
            cur = Some((
                name,
                Func {
                    params,
                    lets: vec![],
                    ret: vec![],
                },
            ));
            in_sig = !line.trim_end().ends_with(":=");
            continue;
        }
        let Some((_, f)) = cur.as_mut() else { continue };
        if in_sig {
            in_sig = !line.trim_end().ends_with(":=");
            continue;
        }
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("let ") {
            let (var, expr) = rest.split_once(" := ").expect("let without :=");
            let mut it = expr.split_whitespace().map(String::from);
            let op = it.next().unwrap();
            f.lets.push((var.to_string(), op, it.collect()));
        } else if t.starts_with('(') && t.ends_with(')') {
            f.ret = t[1..t.len() - 1].split(", ").map(String::from).collect();
        }
    }
    if let Some((n, f)) = cur {
        funcs.insert(n, f);
    }
    funcs
}

fn atom(env: &HashMap<String, Val>, a: &str) -> Val {
    if let Ok(n) = a.parse::<u128>() {
        return Val::Word(n);
    }
    let mut parts = a.split('.');
    let base = env
        .get(parts.next().unwrap())
        .unwrap_or_else(|| panic!("unbound {a}"));
    let mut v = base.flat();
    let mut offset = 0usize;
    let mut word = matches!(base, Val::Word(_));
    for p in parts {
        match p {
            "1" => {
                v = vec![v[offset]];
                offset = 0;
                word = true;
            }
            "2" => {
                offset += 1;
                word = v.len() - offset == 1;
            }
            _ => panic!("bad projection {a}"),
        }
    }
    let rest = v[offset..].to_vec();
    if word {
        Val::Word(rest[0])
    } else {
        Val::Tuple(rest)
    }
}

fn word(v: &Val) -> u128 {
    match v {
        Val::Word(w) => *w,
        Val::Tuple(_) => panic!("tuple where a word was expected"),
    }
}

/// The primitives of `Limbs/Prim.lean`, on exact integers.
fn prim(op: &str, a: &[u128]) -> Option<u128> {
    Some(match op {
        "mulHi" => (a[0] * a[1]) >> 64,
        "mulLo" => a[0] * a[1] % W,
        "addLo" => (a[0] + a[1] + a[2]) % W,
        "addCy" => (a[0] + a[1] + a[2]) / W,
        "subLo" => (a[0] + W - (a[1] + a[2])) % W,
        "subBw" => (a[0] < a[1] + a[2]) as u128,
        "wadd" => (a[0] + a[1]) % W,
        "wsub" => (a[0] + W - a[1]) % W,
        "wmul" => a[0] * a[1] % W,
        "wneg" => (W - a[0]) % W,
        "shl" => (a[0] << a[1]) % W,
        "shr" => a[0] >> a[1],
        "lor" => a[0] | a[1],
        "land" => a[0] & a[1],
        "lxor" => a[0] ^ a[1],
        _ => return None,
    })
}

fn eval(funcs: &HashMap<String, Func>, name: &str, args: &[Val]) -> Vec<u128> {
    let f = funcs
        .get(name)
        .unwrap_or_else(|| panic!("no model for {name}"));
    assert_eq!(f.params.len(), args.len(), "{name}: arity");
    let mut env: HashMap<String, Val> = HashMap::new();
    for (p, a) in f.params.iter().zip(args) {
        env.insert(p.clone(), a.clone());
    }
    for (var, op, operands) in &f.lets {
        let vals: Vec<Val> = operands.iter().map(|a| atom(&env, a)).collect();
        let v = if let Some(w) = {
            let words: Option<Vec<u128>> = vals
                .iter()
                .map(|v| if let Val::Word(w) = v { Some(*w) } else { None })
                .collect();
            words.and_then(|w| prim(op, &w))
        } {
            assert!(w < W, "{name}: {op} produced a non-word {w}");
            Val::Word(w)
        } else {
            let out = eval(funcs, op, &vals);
            if out.len() == 1 {
                Val::Word(out[0])
            } else {
                Val::Tuple(out)
            }
        };
        env.insert(var.clone(), v);
    }
    f.ret.iter().map(|a| word(&atom(&env, a))).collect()
}

fn words(l: &[u64]) -> Vec<Val> {
    l.iter().map(|&x| Val::Word(x as u128)).collect()
}

fn model(funcs: &HashMap<String, Func>, name: &str, args: &[Val]) -> Vec<u64> {
    eval(funcs, name, args)
        .into_iter()
        .map(|w| w as u64)
        .collect()
}

/// Random limbs, with a bias toward the boundary values that exercise carry
/// chains.
fn limbs<const N: usize>(rng: &mut Rng) -> [u64; N] {
    let mut out = [0u64; N];
    for x in out.iter_mut() {
        *x = match rng.below(8) {
            0 => 0,
            1 => u64::MAX,
            2 => u64::MAX - rng.below(4),
            3 => rng.below(4),
            _ => rng.u64(),
        };
    }
    out
}

fn below_n(rng: &mut Rng) -> [u64; 6] {
    let mut s = Scalar::from_limbs(limbs::<6>(rng));
    s.reduce_once(0);
    if rng.below(4) == 0 {
        s = Scalar::ONE.negate();
    }
    s.n
}

const ROUNDS: usize = 400;

#[test]
fn model_is_parsed_completely() {
    let funcs = parse(GEN);
    for name in [
        "mul6",
        "sqr6",
        "foldCarry",
        "reduce",
        "fieldMul",
        "fieldSqr",
        "fieldAdd",
        "fieldSub",
        "fieldNeg",
        "fieldMulInt",
        "fieldNormalize",
        "addD",
        "scalarReduceOnce",
        "scalarReduceWide",
        "scalarMul",
        "scalarSqr",
        "scalarAdd",
        "scalarNeg",
        "scalarSub",
    ] {
        assert!(funcs.contains_key(name), "{name} missing from Gen.lean");
        assert!(!funcs[name].ret.is_empty(), "{name} has no result");
    }
    assert_eq!(
        funcs.len(),
        19,
        "Gen.lean defines {} functions",
        funcs.len()
    );
}

#[test]
fn rust_field_code_matches_lean_model() {
    let funcs = parse(GEN);
    let mut rng = Rng::new(4242);
    for _ in 0..ROUNDS {
        let (a, b) = (limbs::<6>(&mut rng), limbs::<6>(&mut rng));
        let ab: Vec<u64> = a.iter().chain(&b).copied().collect();
        let (fa, fb) = (FieldVal::from_limbs(a), FieldVal::from_limbs(b));

        let mut t = [0u64; 12];
        mul6(&mut t, &a, &b);
        assert_eq!(model(&funcs, "mul6", &words(&ab)), t.to_vec(), "mul6");

        let mut t2 = [0u64; 12];
        sqr6(&mut t2, &a);
        assert_eq!(model(&funcs, "sqr6", &words(&a)), t2.to_vec(), "sqr6");

        let tw = limbs::<12>(&mut rng);
        let mut r = [0u64; 6];
        reduce(&mut r, &tw);
        assert_eq!(model(&funcs, "reduce", &words(&tw)), r.to_vec(), "reduce");

        // fold_carry needs (c + 1)*FIELD_C <= 2^64.
        let c = rng.below(1 << 29);
        let mut r = a;
        fold_carry(&mut r, c);
        let mut args = words(&a);
        args.push(Val::Word(c as u128));
        assert_eq!(model(&funcs, "foldCarry", &args), r.to_vec(), "foldCarry");

        assert_eq!(
            model(&funcs, "fieldMul", &words(&ab)),
            (fa * fb).n.to_vec(),
            "fieldMul"
        );
        assert_eq!(
            model(&funcs, "fieldSqr", &words(&a)),
            fa.square().n.to_vec(),
            "fieldSqr"
        );
        assert_eq!(
            model(&funcs, "fieldAdd", &words(&ab)),
            (fa + fb).n.to_vec(),
            "fieldAdd"
        );
        assert_eq!(
            model(&funcs, "fieldSub", &words(&ab)),
            (fa - fb).n.to_vec(),
            "fieldSub"
        );
        assert_eq!(
            model(&funcs, "fieldNeg", &words(&a)),
            fa.negate().n.to_vec(),
            "fieldNeg"
        );
        assert_eq!(
            model(&funcs, "fieldNormalize", &words(&a)),
            fa.normalize().n.to_vec(),
            "fieldNormalize"
        );

        let k = match rng.below(4) {
            0 => 1 << 36,
            1 => 0,
            _ => rng.below(1 << 36),
        };
        let mut args = words(&a);
        args.push(Val::Word(k as u128));
        assert_eq!(
            model(&funcs, "fieldMulInt", &args),
            fa.mul_int(k).n.to_vec(),
            "fieldMulInt"
        );
    }
}

#[test]
fn rust_scalar_code_matches_lean_model() {
    let funcs = parse(GEN);
    let mut rng = Rng::new(4343);
    for _ in 0..ROUNDS {
        // Multiplication and squaring take any six-word inputs.
        let (a, b) = (limbs::<6>(&mut rng), limbs::<6>(&mut rng));
        let ab: Vec<u64> = a.iter().chain(&b).copied().collect();
        let (sa, sb) = (Scalar::from_limbs(a), Scalar::from_limbs(b));
        assert_eq!(
            model(&funcs, "scalarMul", &words(&ab)),
            (sa * sb).n.to_vec(),
            "scalarMul"
        );
        assert_eq!(
            model(&funcs, "scalarSqr", &words(&a)),
            sa.square().n.to_vec(),
            "scalarSqr"
        );

        let tw = limbs::<12>(&mut rng);
        assert_eq!(
            model(&funcs, "scalarReduceWide", &words(&tw)),
            Scalar::reduce_wide(&tw).n.to_vec(),
            "scalarReduceWide"
        );

        // Add, negate and subtract take reduced inputs.
        let (x, y) = (below_n(&mut rng), below_n(&mut rng));
        let xy: Vec<u64> = x.iter().chain(&y).copied().collect();
        let (sx, sy) = (Scalar::from_limbs(x), Scalar::from_limbs(y));
        assert_eq!(
            model(&funcs, "scalarAdd", &words(&xy)),
            (sx + sy).n.to_vec(),
            "scalarAdd"
        );
        assert_eq!(
            model(&funcs, "scalarSub", &words(&xy)),
            (sx - sy).n.to_vec(),
            "scalarSub"
        );
        assert_eq!(
            model(&funcs, "scalarNeg", &words(&x)),
            sx.negate().n.to_vec(),
            "scalarNeg"
        );

        // reduce_once takes a 385-bit value below 2n.
        let top = rng.below(2);
        let mut s = Scalar::from_limbs(below_n(&mut rng));
        if top == 1 {
            // (1, s) is below 2n only for s below n - 2^384 mod 2^384, so use
            // the small values that satisfy it.
            s = Scalar::from_limbs([rng.u64(), rng.u64() >> 2, 0, 0, 0, 0]);
        }
        let mut args = words(&s.n);
        args.push(Val::Word(top as u128));
        let mut r = s;
        r.reduce_once(top);
        assert_eq!(
            model(&funcs, "scalarReduceOnce", &args),
            r.n.to_vec(),
            "scalarReduceOnce"
        );

        // add_d returns six words and a carry.
        let m = if rng.below(4) == 0 { 0 } else { rng.u64() };
        let mut args = words(&a);
        args.push(Val::Word(m as u128));
        let mut out = [0u64; 6];
        let c = add_d(&mut out, &a, m);
        let mut want = out.to_vec();
        want.push(c);
        assert_eq!(model(&funcs, "addD", &args), want, "addD");
    }

    // Keep the borrow helper and mul_add in the imports honest.
    assert_eq!(sub64(0, 1, 0), (u64::MAX, 1));
    assert_eq!(
        mul_add(u64::MAX, u64::MAX, u64::MAX, u64::MAX),
        (u64::MAX, u64::MAX)
    );
}

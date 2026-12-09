//! Arithmetic used to search for and verify 384-bit analogues of secp256k1:
//! curves `y^2 = x^3 + b` over a prime field with `p = 1 mod 3`.
//!
//! It is research code built on a small big-integer type. Nothing here is
//! constant time and none of it is meant for handling secrets.

// The limb routines index several parallel arrays with one counter and use
// `&a * &b` on `Copy` values, so that they read line by line against the Go
// reference and the Lean model. Clippy's style preferences would obscure that.
#![allow(clippy::needless_range_loop, clippy::op_ref)]

pub mod bigint;

use bigint::BigInt;
use std::fmt;

/// Errors from the parameter derivation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

fn err<T>(s: &str) -> Result<T, Error> {
    Err(Error(s.to_string()))
}

fn three() -> BigInt {
    BigInt::from_u64(3)
}

/// Returns positive `x` and `y` with `x^2 + 3y^2 = p`. Such a pair exists
/// and is unique for every prime `p = 1 mod 3`.
pub fn cornacchia3(p: &BigInt) -> Result<(BigInt, BigInt), Error> {
    let Some(r0) = p.sub(&three()).mod_sqrt(p) else {
        return err("-3 is not a square modulo p");
    };

    // Run Euclid on (p, r) and stop at the first remainder below sqrt(p).
    // Either square root works in theory, so try the other when one fails.
    let lim = p.isqrt();
    let mut last = Error(String::new());
    for r in [r0.clone(), p.sub(&r0)] {
        let (mut a, mut b) = (p.clone(), r);
        while b > lim {
            let m = a.modulo(&b);
            a = b;
            b = m;
        }
        let x = b;
        let rem = p.sub(&x.mul(&x));
        let (q, m) = rem.div_mod(&three());
        if !m.is_zero() {
            last = Error("cornacchia: remainder not divisible by 3".into());
            continue;
        }
        let y = q.isqrt();
        if y.mul(&y) != q {
            last = Error("cornacchia: remainder not a square".into());
            continue;
        }
        return Ok((x, y));
    }
    Err(last)
}

/// Returns the group orders of the six sextic twists `y^2 = x^3 + b` over
/// `F_p`, for a prime `p = 1 mod 3`. With `p = x^2 + 3y^2`, the Frobenius
/// traces are the traces of the six associates of `x + y*sqrt(-3)` in the
/// Eisenstein integers: `+-2x`, `+-(x+3y)` and `+-(x-3y)`. Every `b != 0`
/// gives one of these orders, and each is attained by one sixth of the
/// nonzero `b`.
pub fn six_orders(p: &BigInt) -> Result<Vec<BigInt>, Error> {
    let (x, y) = cornacchia3(p)?;
    let y3 = y.mul(&three());
    let traces = [x.shl(1), x.add(&y3), x.sub(&y3)];

    let p1 = p.add_u64(1);
    let mut orders = Vec::with_capacity(6);
    for t in &traces {
        orders.push(p1.sub(t));
        orders.push(p1.add(t));
    }
    Ok(orders)
}

/// The curve `y^2 = x^3 + b` over the prime field of size `p`.
#[derive(Clone, Debug)]
pub struct Curve {
    /// The field prime.
    pub p: BigInt,
    /// The curve constant.
    pub b: BigInt,
}

/// A Jacobian point. `z = 0` encodes the point at infinity.
#[derive(Clone, Debug)]
pub struct Point {
    /// The X coordinate.
    pub x: BigInt,
    /// The Y coordinate.
    pub y: BigInt,
    /// The Z coordinate.
    pub z: BigInt,
}

impl Point {
    /// Returns the identity element.
    pub fn infinity() -> Point {
        Point {
            x: BigInt::one(),
            y: BigInt::one(),
            z: BigInt::zero(),
        }
    }

    /// Builds a point with `z = 1`.
    pub fn affine(x: BigInt, y: BigInt) -> Point {
        Point {
            x,
            y,
            z: BigInt::one(),
        }
    }

    /// Reports whether the point is the identity.
    pub fn is_infinity(&self) -> bool {
        self.z.is_zero()
    }
}

impl Curve {
    /// Builds the curve with the given prime and constant.
    pub fn new(p: BigInt, b: BigInt) -> Curve {
        Curve { p, b }
    }

    fn m(&self, v: BigInt) -> BigInt {
        v.modulo(&self.p)
    }

    fn mulm(&self, a: &BigInt, b: &BigInt) -> BigInt {
        self.m(a.mul(b))
    }

    /// Returns the affine point with the given x-coordinate and the smaller
    /// of the two y-coordinates. It returns `None` when `x^3 + b` is not a
    /// square.
    pub fn lift(&self, x: &BigInt) -> Option<Point> {
        let rhs = self.m(x.pow_mod(&three(), &self.p).add(&self.b));
        let mut y = rhs.mod_sqrt(&self.p)?;
        let alt = self.p.sub(&y);
        if alt < y {
            y = alt;
        }
        Some(Point::affine(x.clone(), y))
    }

    /// Returns `2*pt` using the `a = 0` doubling formulas.
    pub fn double(&self, pt: &Point) -> Point {
        if pt.is_infinity() || pt.y.is_zero() {
            return Point::infinity();
        }
        let a = self.mulm(&pt.x, &pt.x);
        let b = self.mulm(&pt.y, &pt.y);
        let c = self.mulm(&b, &b);

        let xb = pt.x.add(&b);
        let d = self.m(self.mulm(&xb, &xb).sub(&a).sub(&c).shl(1));

        let e = a.mul_u64(3);
        let f = self.mulm(&e, &e);

        let x3 = self.m(f.sub(&d.shl(1)));
        let y3 = self.m(d.sub(&x3).mul(&e).sub(&c.shl(3)));
        let z3 = self.m(pt.y.mul(&pt.z).shl(1));
        Point {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Returns `p1 + p2`.
    pub fn add(&self, p1: &Point, p2: &Point) -> Point {
        if p1.is_infinity() {
            return p2.clone();
        }
        if p2.is_infinity() {
            return p1.clone();
        }

        let z1z1 = self.mulm(&p1.z, &p1.z);
        let z2z2 = self.mulm(&p2.z, &p2.z);
        let u1 = self.mulm(&p1.x, &z2z2);
        let u2 = self.mulm(&p2.x, &z1z1);
        let s1 = self.mulm(&self.mulm(&p1.y, &p2.z), &z2z2);
        let s2 = self.mulm(&self.mulm(&p2.y, &p1.z), &z1z1);

        if u1 == u2 {
            if s1 == s2 {
                return self.double(p1);
            }
            return Point::infinity();
        }

        let h = self.m(u2.sub(&u1));
        let r = self.m(s2.sub(&s1));
        let hh = self.mulm(&h, &h);
        let hhh = self.mulm(&hh, &h);
        let v = self.mulm(&u1, &hh);

        let x3 = self.m(r.mul(&r).sub(&hhh).sub(&v.shl(1)));
        let y3 = self.m(v.sub(&x3).mul(&r).sub(&s1.mul(&hhh)));
        let z3 = self.m(p1.z.mul(&p2.z).mul(&h));
        Point {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Returns `k*pt` for `k >= 0` by double-and-add.
    pub fn mul(&self, k: &BigInt, pt: &Point) -> Point {
        let mut acc = Point::infinity();
        for i in (0..k.bit_len()).rev() {
            acc = self.double(&acc);
            if k.bit(i) {
                acc = self.add(&acc, pt);
            }
        }
        acc
    }

    /// Returns the affine coordinates of a finite point.
    pub fn to_affine(&self, pt: &Point) -> (BigInt, BigInt) {
        let zi = pt.z.mod_inverse(&self.p).expect("point at infinity");
        let zi2 = self.mulm(&zi, &zi);
        let x = self.mulm(&pt.x, &zi2);
        let y = self.mulm(&self.mulm(&pt.y, &zi2), &zi);
        (x, y)
    }

    /// Returns the point with the smallest `x >= 1` on the curve, taking
    /// the smaller `y`. For `b = 7` and 8 a square this is `G = (1,
    /// sqrt(8))`.
    pub fn generator(&self) -> Point {
        let mut x = 1u64;
        loop {
            if let Some(pt) = self.lift(&BigInt::from_u64(x)) {
                return pt;
            }
            x += 1;
        }
    }

    /// Identifies the group order of the curve among the six candidates from
    /// [`six_orders`], by multiplying points of small `x` until only one
    /// candidate kills all of them. The answer is exact: the group order is
    /// one of the six, and two distinct candidates differ by less than
    /// `6*sqrt(p)`, so both can kill a point only when its order is that
    /// small.
    pub fn order(&self, orders: &[BigInt]) -> Option<BigInt> {
        let mut alive: Vec<BigInt> = orders.to_vec();
        let mut x = 1u64;
        while alive.len() > 1 && x < 1000 {
            if let Some(pt) = self.lift(&BigInt::from_u64(x)) {
                alive.retain(|n| self.mul(n, &pt).is_infinity());
            }
            x += 1;
        }
        if alive.len() == 1 {
            alive.pop()
        } else {
            None
        }
    }
}

/// Splits `v` into `h*r` where `h` collects every prime factor below the
/// bound, with multiplicity.
pub fn smooth_part(v: &BigInt, bound: u64) -> (BigInt, BigInt) {
    let mut h = BigInt::one();
    let mut r = v.clone();
    for i in 2..bound {
        if i > 2 && i % 2 == 0 {
            continue;
        }
        loop {
            let (q, m) = r.divrem_u64(i);
            if m != 0 {
                break;
            }
            r = q;
            h = h.mul_u64(i);
        }
    }
    (h, r)
}

/// Reports whether `p^k != 1 mod n` for every `1 <= k <= limit`, so that
/// the MOV and Frey-Ruck transfers land in a field of degree above the
/// limit.
pub fn embedding_degree_above(p: &BigInt, n: &BigInt, limit: usize) -> bool {
    let base = p.modulo(n);
    let mut acc = BigInt::one();
    for _ in 1..=limit {
        acc = acc.mul(&base).modulo(n);
        if acc == BigInt::one() {
            return false;
        }
    }
    true
}

/// Reports whether `g` has multiplicative order `m - 1` modulo the prime
/// `m`, given the distinct primes that divide `m - 1`. It checks that the
/// list is complete, so a true result means the order is exactly `m - 1`.
/// When `g` is a field prime and `m` a curve order, that order is the
/// embedding degree.
pub fn is_primitive_root(g: &BigInt, m: &BigInt, primes: &[BigInt]) -> bool {
    let mm1 = m.sub_u64(1);
    let base = g.modulo(m);
    if base.pow_mod(&mm1, m) != BigInt::one() {
        return false;
    }

    let mut rest = mm1.clone();
    for q in primes {
        if !q.is_probably_prime(64) {
            return false;
        }
        let e = mm1.quo_rem(q).0;
        if base.pow_mod(&e, m) == BigInt::one() {
            return false;
        }

        // Divide out every power of q. A prime that doesn't divide m - 1 at
        // all makes the quotient above inexact and the list wrong.
        if !rest.modulo(q).is_zero() {
            return false;
        }
        while rest.modulo(q).is_zero() {
            rest = rest.quo_rem(q).0;
        }
    }
    rest == BigInt::one()
}

/// Returns the primitive cube root of unity `(-1 + sqrt(-3))/2` modulo the
/// prime `m = 1 mod 3`. The other primitive root is its square, `m - 1 -
/// root`.
pub fn cube_root(m: &BigInt) -> Option<BigInt> {
    let mut s = m.sub(&three()).mod_sqrt(m)?;
    s = s.sub_u64(1);
    if s.is_odd() {
        s = s.add(m);
    }
    Some(s.shr(1))
}

/// The endomorphism constants of a prime-order curve `y^2 = x^3 + b`. The
/// map `(x, y) -> (beta*x, y)` equals multiplication by `lambda`. `a` and
/// `b` are a basis of the lattice `{(u, v) : u + lambda*v = 0 mod n}` with
/// determinant `n`.
#[derive(Clone, Debug)]
pub struct Glv {
    /// The cube root of unity modulo `p`.
    pub beta: BigInt,
    /// The cube root of unity modulo `n`.
    pub lambda: BigInt,
    /// The first lattice basis vector.
    pub a: [BigInt; 2],
    /// The second lattice basis vector.
    pub b: [BigInt; 2],
}

impl Curve {
    /// Computes the endomorphism constants for a generator `g` of prime
    /// order `n`. `lambda` is the smaller of the two primitive cube roots of
    /// unity modulo `n`, and `beta` is the root modulo `p` that matches it on
    /// `g`.
    pub fn derive_glv(&self, n: &BigInt, g: &Point) -> Result<Glv, Error> {
        let Some(mut lam) = cube_root(n) else {
            return err("no cube root of unity modulo n");
        };
        let alt = n.sub(&lam).sub_u64(1);
        if alt < lam {
            lam = alt;
        }

        let (lx, ly) = self.to_affine(&self.mul(&lam, g));
        let (gx, gy) = self.to_affine(g);
        if ly != gy {
            return err("lambda*G does not share G's y-coordinate");
        }
        let beta = self.m(gx.mod_inverse(&self.p).ok_or(Error("Gx".into()))?.mul(&lx));
        if beta.pow_mod(&three(), &self.p) != BigInt::one() || beta == BigInt::one() {
            return err("beta is not a primitive cube root of unity");
        }

        // Extended Euclid on (n, lambda). Each remainder r_i = s_i*n +
        // t_i*lambda gives the lattice vector (r_i, -t_i). The remainders
        // around sqrt(n) are the short ones.
        let mut rows: Vec<(BigInt, BigInt)> =
            vec![(n.clone(), BigInt::zero()), (lam.clone(), BigInt::one())];
        let lim = n.isqrt();
        let mut stop: Option<usize> = None;
        loop {
            let (a, b) = (&rows[rows.len() - 2], &rows[rows.len() - 1]);
            if b.0.is_zero() {
                break;
            }
            let q = a.0.quo_rem(&b.0).0;
            let r = a.0.sub(&q.mul(&b.0));
            let t = a.1.sub(&q.mul(&b.1));
            rows.push((r.clone(), t));
            if stop.is_none() && r < lim {
                stop = Some(rows.len() - 1);
            }
            if let Some(s) = stop {
                if rows.len() - 1 == s + 1 {
                    break;
                }
            }
        }
        let Some(stop) = stop else {
            return err("euclid never went below sqrt(n)");
        };

        let vec_at = |i: usize| [rows[i].0.clone(), rows[i].1.neg()];
        let norm = |v: &[BigInt; 2]| v[0].mul(&v[0]).add(&v[1].mul(&v[1]));
        let v1 = vec_at(stop);
        let mut v2 = vec_at(stop - 1);
        let alt = vec_at(stop + 1);
        if norm(&alt) < norm(&v2) {
            v2 = alt;
        }

        let det = |a: &[BigInt; 2], b: &[BigInt; 2]| a[0].mul(&b[1]).sub(&a[1].mul(&b[0]));
        let d = det(&v1, &v2);
        if d == *n {
        } else if d.neg() == *n {
            v2 = [v2[0].neg(), v2[1].neg()];
        } else {
            return err("lattice basis determinant is not n");
        }

        Ok(Glv {
            beta,
            lambda: lam,
            a: v1,
            b: v2,
        })
    }
}

impl Glv {
    /// Verifies every identity the GLV split relies on, and returns the bit
    /// bound `m` such that both halves of every split scalar are below
    /// `2^m` in magnitude under exact nearest-integer rounding.
    pub fn check(&self, c: &Curve, n: &BigInt, gen: &Point) -> Result<usize, Error> {
        let one = BigInt::one();
        if self.beta.pow_mod(&three(), &c.p) != one || self.beta <= one {
            return err("beta is not a primitive cube root mod p");
        }
        if self.lambda.pow_mod(&three(), n) != one || self.lambda <= one {
            return err("lambda is not a primitive cube root mod n");
        }

        let (lx, ly) = c.to_affine(&c.mul(&self.lambda, gen));
        let (gx, gy) = c.to_affine(gen);
        let bx = c.m(self.beta.mul(&gx));
        if lx != bx || ly != gy {
            return err("lambda*G != (beta*Gx, Gy)");
        }

        for v in [&self.a, &self.b] {
            let s = self.lambda.mul(&v[1]).add(&v[0]).modulo(n);
            if !s.is_zero() {
                return err("basis vector is outside the lattice");
            }
        }
        let d = self.a[0].mul(&self.b[1]).sub(&self.a[1].mul(&self.b[0]));
        if d != *n {
            return err("basis determinant is not n");
        }

        // Each rounding error is at most 1/2, so |k_i| <= (|A_i| + |B_i|)/2.
        let mut bits = 0;
        for i in 0..2 {
            let s = self.a[i].abs().add(&self.b[i].abs());
            bits = bits.max(s.bit_len() - 1);
        }
        Ok(bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(s: &str) -> BigInt {
        BigInt::from_hex(s).expect("bad hex")
    }

    /// The CM order computation and the GLV derivation must reproduce the
    /// published secp256k1 constants, which this crate never hardcodes.
    #[test]
    fn secp256k1_is_reproduced() {
        let p = h("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
        let n = h("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
        let beta = h("7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee");
        let lambda = h("5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72");

        let orders = six_orders(&p).unwrap();
        assert_eq!(orders.len(), 6);
        let cv = Curve::new(p.clone(), BigInt::from_u64(7));
        assert_eq!(cv.order(&orders), Some(n.clone()));

        // The standard generator is not the smallest-x point, so use it.
        let gx = h("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
        let gy = h("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8");
        let g = Point::affine(gx, gy);
        assert!(cv.mul(&n, &g).is_infinity());

        let glv = cv.derive_glv(&n, &g).unwrap();
        // The derivation picks the smaller roots, and secp256k1 publishes
        // one of each pair, so accept either.
        assert!(glv.lambda == lambda || glv.lambda == n.sub(&lambda).sub_u64(1));
        assert!(glv.beta == beta || glv.beta == p.sub(&beta).sub_u64(1));
        let bits = glv.check(&cv, &n, &g).unwrap();
        assert_eq!(bits, 128);
    }

    #[test]
    fn cornacchia_small_primes() {
        for p in [7u64, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109] {
            let pb = BigInt::from_u64(p);
            let (x, y) = cornacchia3(&pb).unwrap();
            assert_eq!(x.mul(&x).add(&y.mul(&y).mul_u64(3)), pb, "p={p}");
        }
        assert!(cornacchia3(&BigInt::from_u64(11)).is_err());
    }

    #[test]
    fn small_curve_orders() {
        // y^2 = x^3 + 7 over F_13 has 12 points ... check against brute force.
        for p in [13u64, 19, 31, 37, 43] {
            for b in 1..p {
                let mut count = 1u64;
                for x in 0..p {
                    let rhs = (x * x % p * x + b) % p;
                    for y in 0..p {
                        if y * y % p == rhs {
                            count += 1;
                        }
                    }
                }
                let pb = BigInt::from_u64(p);
                let orders = six_orders(&pb).unwrap();
                assert!(
                    orders.iter().any(|o| o.to_u64() == Some(count)),
                    "p={p} b={b} count={count}"
                );
            }
        }
    }

    #[test]
    fn smooth_and_embedding() {
        let v = BigInt::from_u64(2 * 2 * 3 * 101 * 65537 * 65537);
        let (h, r) = smooth_part(&v, 1 << 10);
        assert_eq!(h.to_u64(), Some(2 * 2 * 3 * 101));
        assert_eq!(r.to_u64(), Some(65537 * 65537));

        // 2 has order 10 modulo 11.
        assert!(!embedding_degree_above(
            &BigInt::from_u64(2),
            &BigInt::from_u64(11),
            10
        ));
        assert!(embedding_degree_above(
            &BigInt::from_u64(2),
            &BigInt::from_u64(11),
            9
        ));

        // 2 is a primitive root mod 11, and 3 is not (order 5).
        let primes = [BigInt::from_u64(2), BigInt::from_u64(5)];
        let m = BigInt::from_u64(11);
        assert!(is_primitive_root(&BigInt::from_u64(2), &m, &primes));
        assert!(!is_primitive_root(&BigInt::from_u64(3), &m, &primes));
        // An incomplete list is rejected.
        assert!(!is_primitive_root(&BigInt::from_u64(2), &m, &primes[..1]));
    }

    #[test]
    fn cube_roots() {
        let m = BigInt::from_u64(13);
        let r = cube_root(&m).unwrap();
        assert_eq!(r.pow_mod(&BigInt::from_u64(3), &m), BigInt::one());
        assert!(r > BigInt::one());
    }
}

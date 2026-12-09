//! A small arbitrary-precision signed integer.
//!
//! This is the stand-in for Go's `math/big` in a workspace that has no
//! external dependencies. It exists for the curve search, the parameter
//! derivation and as the independent oracle that the tests of the main crate
//! compare the limb arithmetic against. It is written for clarity and
//! correctness, not speed, and nothing in it is constant time. It must never
//! touch a secret.
//!
//! The representation is sign and magnitude. The magnitude is a
//! little-endian vector of 64-bit limbs with no leading (most significant)
//! zero limbs, and zero is the empty vector with a positive sign. Every
//! constructor and every operation restores that normal form.

use std::cmp::Ordering;
use std::fmt;

/// An arbitrary-precision signed integer.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
pub struct BigInt {
    neg: bool,
    mag: Vec<u64>,
}

// ---------------------------------------------------------------------------
// Operations on magnitudes.
// ---------------------------------------------------------------------------

fn trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

fn mag_cmp(a: &[u64], b: &[u64]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

fn mag_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(long.len() + 1);
    let mut carry = 0u128;
    for i in 0..long.len() {
        let s = long[i] as u128 + *short.get(i).unwrap_or(&0) as u128 + carry;
        out.push(s as u64);
        carry = s >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
    out
}

/// Computes a - b for a magnitude a that is at least b.
fn mag_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    debug_assert!(mag_cmp(a, b) != Ordering::Less);
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i128;
    for i in 0..a.len() {
        let mut d = a[i] as i128 - *b.get(i).unwrap_or(&0) as i128 - borrow;
        if d < 0 {
            d += 1i128 << 64;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(d as u64);
    }
    debug_assert_eq!(borrow, 0);
    trim(&mut out);
    out
}

fn mag_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &ai) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &bj) in b.iter().enumerate() {
            let t = ai as u128 * bj as u128 + out[i + j] as u128 + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    trim(&mut out);
    out
}

fn mag_shl(a: &[u64], bits: usize) -> Vec<u64> {
    if a.is_empty() {
        return Vec::new();
    }
    let (limbs, rem) = (bits / 64, bits % 64);
    let mut out = vec![0u64; limbs];
    if rem == 0 {
        out.extend_from_slice(a);
    } else {
        let mut carry = 0u64;
        for &x in a {
            out.push(x << rem | carry);
            carry = x >> (64 - rem);
        }
        if carry != 0 {
            out.push(carry);
        }
    }
    trim(&mut out);
    out
}

fn mag_shr(a: &[u64], bits: usize) -> Vec<u64> {
    let (limbs, rem) = (bits / 64, bits % 64);
    if limbs >= a.len() {
        return Vec::new();
    }
    let src = &a[limbs..];
    let mut out = Vec::with_capacity(src.len());
    for i in 0..src.len() {
        let lo = src[i] >> rem;
        let hi = if rem != 0 && i + 1 < src.len() {
            src[i + 1] << (64 - rem)
        } else {
            0
        };
        out.push(lo | hi);
    }
    trim(&mut out);
    out
}

/// Divides by a single nonzero limb and returns the quotient and remainder.
fn mag_divrem_small(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    assert!(d != 0, "division by zero");
    let mut q = vec![0u64; a.len()];
    let mut rem = 0u128;
    for i in (0..a.len()).rev() {
        let cur = rem << 64 | a[i] as u128;
        q[i] = (cur / d as u128) as u64;
        rem = cur % d as u128;
    }
    trim(&mut q);
    (q, rem as u64)
}

/// Knuth's algorithm D, in the form given in Hacker's Delight (divmnu64).
fn mag_divrem(u: &[u64], v: &[u64]) -> (Vec<u64>, Vec<u64>) {
    assert!(!v.is_empty(), "division by zero");
    if mag_cmp(u, v) == Ordering::Less {
        return (Vec::new(), u.to_vec());
    }
    if v.len() == 1 {
        let (q, r) = mag_divrem_small(u, v[0]);
        let mut r = vec![r];
        trim(&mut r);
        return (q, r);
    }

    let n = v.len();
    let m = u.len();
    let s = v[n - 1].leading_zeros() as usize;

    // Normalize so that the top limb of the divisor has its high bit set.
    let mut vn = vec![0u64; n];
    for i in (1..n).rev() {
        vn[i] = if s == 0 {
            v[i]
        } else {
            v[i] << s | v[i - 1] >> (64 - s)
        };
    }
    vn[0] = v[0] << s;

    let mut un = vec![0u64; m + 1];
    un[m] = if s == 0 { 0 } else { u[m - 1] >> (64 - s) };
    for i in (1..m).rev() {
        un[i] = if s == 0 {
            u[i]
        } else {
            u[i] << s | u[i - 1] >> (64 - s)
        };
    }
    un[0] = u[0] << s;

    let b: u128 = 1u128 << 64;
    let mut q = vec![0u64; m - n + 1];

    for j in (0..=m - n).rev() {
        let num = (un[j + n] as u128) << 64 | un[j + n - 1] as u128;
        let mut qhat = num / vn[n - 1] as u128;
        let mut rhat = num % vn[n - 1] as u128;

        while qhat >= b || qhat * vn[n - 2] as u128 > (rhat << 64 | un[j + n - 2] as u128) {
            qhat -= 1;
            rhat += vn[n - 1] as u128;
            if rhat >= b {
                break;
            }
        }

        // Multiply and subtract.
        let mut k: i128 = 0;
        for i in 0..n {
            let p = qhat * vn[i] as u128;
            let t = un[i + j] as i128 - k - (p & (b - 1)) as i128;
            un[i + j] = t as u64;
            k = (p >> 64) as i128 - (t >> 64);
        }
        let t = un[j + n] as i128 - k;
        un[j + n] = t as u64;

        q[j] = qhat as u64;
        if t < 0 {
            // The estimate was one too large, so add the divisor back.
            q[j] = q[j].wrapping_sub(1);
            let mut carry = 0u128;
            for i in 0..n {
                let t = un[i + j] as u128 + vn[i] as u128 + carry;
                un[i + j] = t as u64;
                carry = t >> 64;
            }
            un[j + n] = un[j + n].wrapping_add(carry as u64);
        }
    }

    // Denormalize the remainder.
    let mut r = vec![0u64; n];
    for i in 0..n {
        r[i] = if s == 0 {
            un[i]
        } else {
            un[i] >> s | un[i + 1] << (64 - s)
        };
    }
    trim(&mut q);
    trim(&mut r);
    (q, r)
}

// ---------------------------------------------------------------------------
// The signed integer type.
// ---------------------------------------------------------------------------

impl BigInt {
    fn from_parts(neg: bool, mut mag: Vec<u64>) -> BigInt {
        trim(&mut mag);
        let neg = neg && !mag.is_empty();
        BigInt { neg, mag }
    }

    /// Returns zero.
    pub fn zero() -> BigInt {
        BigInt::default()
    }

    /// Returns one.
    pub fn one() -> BigInt {
        BigInt::from_u64(1)
    }

    /// Builds an integer from an unsigned word.
    pub fn from_u64(v: u64) -> BigInt {
        BigInt::from_parts(false, vec![v])
    }

    /// Builds an integer from a signed word.
    pub fn from_i64(v: i64) -> BigInt {
        BigInt::from_parts(v < 0, vec![v.unsigned_abs()])
    }

    /// Builds a nonnegative integer from little-endian limbs.
    pub fn from_limbs(limbs: &[u64]) -> BigInt {
        BigInt::from_parts(false, limbs.to_vec())
    }

    /// Returns the magnitude as exactly `n` little-endian limbs, or `None`
    /// when it does not fit. The sign is ignored.
    pub fn to_limbs<const N: usize>(&self) -> Option<[u64; N]> {
        if self.mag.len() > N {
            return None;
        }
        let mut out = [0u64; N];
        out[..self.mag.len()].copy_from_slice(&self.mag);
        Some(out)
    }

    /// Builds a nonnegative integer from big-endian bytes.
    pub fn from_bytes_be(b: &[u8]) -> BigInt {
        let mut mag = vec![0u64; b.len().div_ceil(8)];
        for (i, &byte) in b.iter().rev().enumerate() {
            mag[i / 8] |= (byte as u64) << (8 * (i % 8));
        }
        BigInt::from_parts(false, mag)
    }

    /// Writes the magnitude as exactly `len` big-endian bytes. It returns
    /// `None` when the value needs more than `len` bytes.
    pub fn to_bytes_be(&self, len: usize) -> Option<Vec<u8>> {
        if self.bit_len() > len * 8 {
            return None;
        }
        let mut out = vec![0u8; len];
        for i in 0..len {
            let limb = self.mag.get(i / 8).copied().unwrap_or(0);
            out[len - 1 - i] = (limb >> (8 * (i % 8))) as u8;
        }
        Some(out)
    }

    /// Parses a string in the given base (2 to 16, no prefix). A leading
    /// `-` is accepted. It returns `None` on any other character.
    pub fn parse(s: &str, base: u32) -> Option<BigInt> {
        let (neg, digits) = match s.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, s),
        };
        if digits.is_empty() {
            return None;
        }
        let mut mag: Vec<u64> = Vec::new();
        for ch in digits.chars() {
            let d = ch.to_digit(base)? as u64;
            let mut carry = d as u128;
            for limb in mag.iter_mut() {
                let t = *limb as u128 * base as u128 + carry;
                *limb = t as u64;
                carry = t >> 64;
            }
            if carry != 0 {
                mag.push(carry as u64);
            }
        }
        Some(BigInt::from_parts(neg, mag))
    }

    /// Parses lowercase or uppercase hexadecimal.
    pub fn from_hex(s: &str) -> Option<BigInt> {
        BigInt::parse(s, 16)
    }

    /// Parses decimal.
    pub fn from_dec(s: &str) -> Option<BigInt> {
        BigInt::parse(s, 10)
    }

    /// Returns the lowercase hexadecimal form, without prefix.
    pub fn to_hex(&self) -> String {
        if self.mag.is_empty() {
            return "0".to_string();
        }
        let mut s = String::new();
        if self.neg {
            s.push('-');
        }
        s.push_str(&format!("{:x}", self.mag[self.mag.len() - 1]));
        for limb in self.mag.iter().rev().skip(1) {
            s.push_str(&format!("{limb:016x}"));
        }
        s
    }

    /// Returns the decimal form.
    pub fn to_dec(&self) -> String {
        if self.mag.is_empty() {
            return "0".to_string();
        }
        const CHUNK: u64 = 10_000_000_000_000_000_000; // 10^19
        let mut parts: Vec<u64> = Vec::new();
        let mut cur = self.mag.clone();
        while !cur.is_empty() {
            let (q, r) = mag_divrem_small(&cur, CHUNK);
            parts.push(r);
            cur = q;
        }
        let mut s = String::new();
        if self.neg {
            s.push('-');
        }
        s.push_str(&parts[parts.len() - 1].to_string());
        for p in parts.iter().rev().skip(1) {
            s.push_str(&format!("{p:019}"));
        }
        s
    }

    /// Reports whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }

    /// Reports whether the value is negative.
    pub fn is_negative(&self) -> bool {
        self.neg
    }

    /// Returns -1, 0 or 1.
    pub fn signum(&self) -> i32 {
        if self.mag.is_empty() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }

    /// Reports whether the magnitude is odd.
    pub fn is_odd(&self) -> bool {
        self.mag.first().is_some_and(|l| l & 1 == 1)
    }

    /// Returns the value as a `u64` when it is nonnegative and fits.
    pub fn to_u64(&self) -> Option<u64> {
        match (self.neg, self.mag.len()) {
            (true, _) => None,
            (false, 0) => Some(0),
            (false, 1) => Some(self.mag[0]),
            _ => None,
        }
    }

    /// Returns the value as an `i64` when it fits.
    pub fn to_i64(&self) -> Option<i64> {
        match self.mag.len() {
            0 => Some(0),
            1 => {
                let m = self.mag[0];
                if self.neg {
                    if m <= 1 << 63 {
                        Some((m as i64).wrapping_neg())
                    } else {
                        None
                    }
                } else if m < 1 << 63 {
                    Some(m as i64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Returns the number of bits in the magnitude. Zero has none.
    pub fn bit_len(&self) -> usize {
        match self.mag.last() {
            None => 0,
            Some(&top) => self.mag.len() * 64 - top.leading_zeros() as usize,
        }
    }

    /// Returns bit `i` of the magnitude.
    pub fn bit(&self, i: usize) -> bool {
        self.mag.get(i / 64).is_some_and(|l| l >> (i % 64) & 1 == 1)
    }

    /// Returns the absolute value.
    pub fn abs(&self) -> BigInt {
        BigInt {
            neg: false,
            mag: self.mag.clone(),
        }
    }

    /// Returns the negation.
    pub fn neg(&self) -> BigInt {
        BigInt::from_parts(!self.neg, self.mag.clone())
    }

    /// Returns a + b.
    pub fn add(&self, o: &BigInt) -> BigInt {
        if self.neg == o.neg {
            return BigInt::from_parts(self.neg, mag_add(&self.mag, &o.mag));
        }
        match mag_cmp(&self.mag, &o.mag) {
            Ordering::Equal => BigInt::zero(),
            Ordering::Greater => BigInt::from_parts(self.neg, mag_sub(&self.mag, &o.mag)),
            Ordering::Less => BigInt::from_parts(o.neg, mag_sub(&o.mag, &self.mag)),
        }
    }

    /// Returns a - b.
    pub fn sub(&self, o: &BigInt) -> BigInt {
        self.add(&o.neg())
    }

    /// Returns a * b.
    pub fn mul(&self, o: &BigInt) -> BigInt {
        BigInt::from_parts(self.neg != o.neg, mag_mul(&self.mag, &o.mag))
    }

    /// Returns a + v for a small v.
    pub fn add_u64(&self, v: u64) -> BigInt {
        self.add(&BigInt::from_u64(v))
    }

    /// Returns a - v for a small v.
    pub fn sub_u64(&self, v: u64) -> BigInt {
        self.sub(&BigInt::from_u64(v))
    }

    /// Returns a * v for a small v.
    pub fn mul_u64(&self, v: u64) -> BigInt {
        self.mul(&BigInt::from_u64(v))
    }

    /// Returns a * 2^bits.
    pub fn shl(&self, bits: usize) -> BigInt {
        BigInt::from_parts(self.neg, mag_shl(&self.mag, bits))
    }

    /// Returns the floor of a / 2^bits, as Go's `Rsh` does for negative
    /// values.
    pub fn shr(&self, bits: usize) -> BigInt {
        if !self.neg {
            return BigInt::from_parts(false, mag_shr(&self.mag, bits));
        }
        // floor(-m / 2^k) = -ceil(m / 2^k) = -((m - 1) >> k) - 1.
        let m1 = mag_sub(&self.mag, &[1]);
        let q = mag_shr(&m1, bits);
        BigInt::from_parts(true, mag_add(&q, &[1]))
    }

    /// Divides with truncation toward zero, like Go's `QuoRem`. The
    /// remainder takes the sign of the dividend. The divisor must be
    /// nonzero.
    pub fn quo_rem(&self, d: &BigInt) -> (BigInt, BigInt) {
        let (q, r) = mag_divrem(&self.mag, &d.mag);
        (
            BigInt::from_parts(self.neg != d.neg, q),
            BigInt::from_parts(self.neg, r),
        )
    }

    /// Divides with a nonnegative remainder, like Go's `DivMod`: a = q*d +
    /// m with 0 <= m < |d|. The divisor must be nonzero.
    pub fn div_mod(&self, d: &BigInt) -> (BigInt, BigInt) {
        let (mut q, mut m) = self.quo_rem(d);
        if m.neg {
            if d.neg {
                q = q.add_u64(1);
                m = m.sub(d);
            } else {
                q = q.sub_u64(1);
                m = m.add(d);
            }
        }
        (q, m)
    }

    /// Returns the nonnegative remainder of a modulo d.
    pub fn modulo(&self, d: &BigInt) -> BigInt {
        self.div_mod(d).1
    }

    /// Returns the quotient of a nonnegative value by a small divisor and
    /// the remainder.
    pub fn divrem_u64(&self, d: u64) -> (BigInt, u64) {
        assert!(!self.neg, "divrem_u64 needs a nonnegative dividend");
        let (q, r) = mag_divrem_small(&self.mag, d);
        (BigInt::from_parts(false, q), r)
    }

    /// Returns the remainder of a nonnegative value by a small divisor.
    pub fn rem_u64(&self, d: u64) -> u64 {
        self.divrem_u64(d).1
    }

    /// Returns base^exp mod m for a positive modulus and a nonnegative
    /// exponent.
    pub fn pow_mod(&self, exp: &BigInt, m: &BigInt) -> BigInt {
        assert!(!exp.neg, "negative exponent");
        assert!(m.signum() > 0, "modulus must be positive");
        let base = self.modulo(m);
        let mut acc = BigInt::one().modulo(m);
        for i in (0..exp.bit_len()).rev() {
            acc = acc.mul(&acc).modulo(m);
            if exp.bit(i) {
                acc = acc.mul(&base).modulo(m);
            }
        }
        acc
    }

    /// Returns the greatest common divisor of the magnitudes.
    pub fn gcd(&self, o: &BigInt) -> BigInt {
        let (mut a, mut b) = (self.abs(), o.abs());
        while !b.is_zero() {
            let r = a.modulo(&b);
            a = b;
            b = r;
        }
        a
    }

    /// Returns the inverse of a modulo m, or `None` when none exists.
    pub fn mod_inverse(&self, m: &BigInt) -> Option<BigInt> {
        let m = m.abs();
        if m.is_zero() {
            return None;
        }
        let (mut r0, mut r1) = (m.clone(), self.modulo(&m));
        let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
        while !r1.is_zero() {
            let (q, r2) = r0.quo_rem(&r1);
            let t2 = t0.sub(&q.mul(&t1));
            r0 = r1;
            r1 = r2;
            t0 = t1;
            t1 = t2;
        }
        if r0 != BigInt::one() {
            return None;
        }
        Some(t0.modulo(&m))
    }

    /// Returns the floor of the square root of a nonnegative value.
    pub fn isqrt(&self) -> BigInt {
        assert!(!self.neg, "square root of a negative number");
        if self.is_zero() {
            return BigInt::zero();
        }
        // Newton's iteration from an overestimate decreases monotonically to
        // the floor of the root.
        let mut x = BigInt::one().shl(self.bit_len().div_ceil(2));
        loop {
            let y = x.add(&self.quo_rem(&x).0).shr(1);
            if y.cmp(&x) != Ordering::Less {
                return x;
            }
            x = y;
        }
    }

    /// Returns the Jacobi symbol (a / n) for a positive odd n.
    pub fn jacobi(&self, n: &BigInt) -> i32 {
        assert!(
            n.signum() > 0 && n.is_odd(),
            "jacobi needs a positive odd n"
        );
        let mut a = self.modulo(n);
        let mut n = n.clone();
        let mut result = 1;
        while !a.is_zero() {
            // Pull out factors of two.
            let tz = a
                .mag
                .iter()
                .position(|&l| l != 0)
                .map_or(0, |i| i * 64 + a.mag[i].trailing_zeros() as usize);
            if tz > 0 {
                a = a.shr(tz);
                if tz % 2 == 1 {
                    let n8 = n.mag[0] & 7;
                    if n8 == 3 || n8 == 5 {
                        result = -result;
                    }
                }
            }
            // Quadratic reciprocity.
            if a.mag[0] & 3 == 3 && n.mag[0] & 3 == 3 {
                result = -result;
            }
            std::mem::swap(&mut a, &mut n);
            a = a.modulo(&n);
        }
        if n == BigInt::one() {
            result
        } else {
            0
        }
    }

    /// Returns a square root of a modulo the odd prime p, or `None` when a
    /// is not a square. The root returned is one of the two, unspecified.
    pub fn mod_sqrt(&self, p: &BigInt) -> Option<BigInt> {
        let a = self.modulo(p);
        if a.is_zero() {
            return Some(a);
        }
        if a.jacobi(p) != 1 {
            return None;
        }
        if p.mag[0] & 3 == 3 {
            let e = p.add_u64(1).shr(2);
            return Some(a.pow_mod(&e, p));
        }

        // Tonelli-Shanks. Write p - 1 = q * 2^s with q odd.
        let pm1 = p.sub_u64(1);
        let s = pm1
            .mag
            .iter()
            .position(|&l| l != 0)
            .map_or(0, |i| i * 64 + pm1.mag[i].trailing_zeros() as usize);
        let q = pm1.shr(s);

        // Find a quadratic non-residue.
        let mut z = BigInt::from_u64(2);
        while z.jacobi(p) != -1 {
            z = z.add_u64(1);
        }

        let mut m = s;
        let mut c = z.pow_mod(&q, p);
        let mut t = a.pow_mod(&q, p);
        let mut r = a.pow_mod(&q.add_u64(1).shr(1), p);
        let one = BigInt::one();
        while t != one {
            // Find the least i with t^(2^i) = 1.
            let mut i = 0;
            let mut tt = t.clone();
            while tt != one {
                tt = tt.mul(&tt).modulo(p);
                i += 1;
                if i == m {
                    return None;
                }
            }
            let mut b = c.clone();
            for _ in 0..m - i - 1 {
                b = b.mul(&b).modulo(p);
            }
            m = i;
            c = b.mul(&b).modulo(p);
            t = t.mul(&c).modulo(p);
            r = r.mul(&b).modulo(p);
        }
        Some(r)
    }

    /// Miller-Rabin primality test with the first `rounds` prime bases
    /// (at least 12), after trial division by small primes.
    ///
    /// The bases are fixed, so this is a probable-prime test for inputs that
    /// were not chosen to fool it. That fits every use in this workspace,
    /// which tests numbers found by a search. It is not meant for hostile
    /// input.
    pub fn is_probably_prime(&self, rounds: usize) -> bool {
        const SMALL: [u64; 25] = [
            2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
            89, 97,
        ];
        if self.neg || self.is_zero() {
            return false;
        }
        if let Some(v) = self.to_u64() {
            if v < 2 {
                return false;
            }
            if SMALL.contains(&v) {
                return true;
            }
        }
        for &q in &SMALL {
            if self.rem_u64(q) == 0 {
                return false;
            }
        }

        // The bases are primes, and the first 25 are the small primes above.
        // Beyond them, generate more by trial.
        let mut bases: Vec<u64> = SMALL.to_vec();
        let mut next = 101u64;
        while bases.len() < rounds.max(12) {
            if bases.iter().all(|b| next % b != 0) {
                bases.push(next);
            }
            next += 2;
        }
        bases.truncate(rounds.max(12));

        let nm1 = self.sub_u64(1);
        let s = nm1
            .mag
            .iter()
            .position(|&l| l != 0)
            .map_or(0, |i| i * 64 + nm1.mag[i].trailing_zeros() as usize);
        let d = nm1.shr(s);

        'bases: for &b in &bases {
            let a = BigInt::from_u64(b);
            if a >= nm1 {
                continue;
            }
            let mut x = a.pow_mod(&d, self);
            if x == BigInt::one() || x == nm1 {
                continue;
            }
            for _ in 1..s {
                x = x.mul(&x).modulo(self);
                if x == nm1 {
                    continue 'bases;
                }
            }
            return false;
        }
        true
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &BigInt) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &BigInt) -> Ordering {
        match (self.neg, other.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => mag_cmp(&self.mag, &other.mag),
            (true, true) => mag_cmp(&other.mag, &self.mag),
        }
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_dec())
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BigInt(0x{})", self.to_hex())
    }
}

impl fmt::LowerHex for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

impl From<u64> for BigInt {
    fn from(v: u64) -> BigInt {
        BigInt::from_u64(v)
    }
}

impl From<i64> for BigInt {
    fn from(v: i64) -> BigInt {
        BigInt::from_i64(v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(s: &str) -> BigInt {
        BigInt::from_hex(s).unwrap()
    }

    #[test]
    fn parse_and_print_round_trip() {
        for s in [
            "0",
            "1",
            "ff",
            "10000000000000000",
            "-abcdef0123456789abcdef",
        ] {
            assert_eq!(h(s).to_hex(), s);
        }
        let d = "123456789012345678901234567890123456789012345678901234567890";
        assert_eq!(BigInt::from_dec(d).unwrap().to_dec(), d);
        assert!(BigInt::from_hex("xyz").is_none());
        assert!(BigInt::from_hex("").is_none());
    }

    #[test]
    fn arithmetic_identities() {
        let a = h("fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9");
        let b = h("1234567890abcdef1234567890abcdef");
        let sum = a.add(&b);
        assert_eq!(sum.sub(&b), a);
        assert_eq!(sum.sub(&a), b);
        assert_eq!(a.sub(&a), BigInt::zero());
        assert_eq!(a.mul(&b).quo_rem(&b), (a.clone(), BigInt::zero()));
        let (q, r) = a.quo_rem(&b);
        assert_eq!(q.mul(&b).add(&r), a);
        assert!(r < b);
    }

    #[test]
    fn division_signs_match_go() {
        // Go: (-7) Quo 2 = -3 rem -1, and (-7) Div 2 = -4 mod 1.
        let (q, r) = BigInt::from_i64(-7).quo_rem(&BigInt::from_i64(2));
        assert_eq!((q.to_i64(), r.to_i64()), (Some(-3), Some(-1)));
        let (q, r) = BigInt::from_i64(-7).div_mod(&BigInt::from_i64(2));
        assert_eq!((q.to_i64(), r.to_i64()), (Some(-4), Some(1)));
        let (q, r) = BigInt::from_i64(7).div_mod(&BigInt::from_i64(-2));
        assert_eq!((q.to_i64(), r.to_i64()), (Some(-3), Some(1)));
        let (q, r) = BigInt::from_i64(-7).div_mod(&BigInt::from_i64(-2));
        assert_eq!((q.to_i64(), r.to_i64()), (Some(4), Some(1)));
    }

    #[test]
    fn long_division_hits_the_add_back_path() {
        // Values near powers of two stress the quotient estimate.
        let u = h("7fffffffffffffff800000000000000000000000000000000000000000000003");
        let v = h("800000000000000000000000000000000000000000000001");
        let (q, r) = u.quo_rem(&v);
        assert_eq!(q.mul(&v).add(&r), u);
        assert!(r < v);

        let u = BigInt::one().shl(768).sub_u64(1);
        let v = BigInt::one().shl(384).sub_u64(225114369);
        let (q, r) = u.quo_rem(&v);
        assert_eq!(q.mul(&v).add(&r), u);
        assert!(r < v);
    }

    #[test]
    fn shifts() {
        let a = h("123456789abcdef0123456789abcdef");
        assert_eq!(a.shl(77).shr(77), a);
        assert_eq!(a.shl(64).shr(64), a);
        assert_eq!(BigInt::from_i64(-5).shr(1).to_i64(), Some(-3));
        assert_eq!(BigInt::from_i64(-4).shr(1).to_i64(), Some(-2));
        assert_eq!(BigInt::from_i64(-1).shr(10).to_i64(), Some(-1));
    }

    #[test]
    fn modular_functions() {
        let p = h("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
        let a = h("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
        let inv = a.mod_inverse(&p).unwrap();
        assert_eq!(a.mul(&inv).modulo(&p), BigInt::one());
        assert!(BigInt::from_u64(6)
            .mod_inverse(&BigInt::from_u64(9))
            .is_none());

        // Fermat.
        assert_eq!(a.pow_mod(&p.sub_u64(1), &p), BigInt::one(),);

        let sq = a.mul(&a).modulo(&p);
        let root = sq.mod_sqrt(&p).unwrap();
        assert!(root == a || root == p.sub(&a));
    }

    #[test]
    fn tonelli_shanks_for_one_mod_four() {
        // 41 = 1 mod 8, 17 = 1 mod 16, and a large one.
        for p in [41u64, 17, 97, 113, 193, 257, 65537] {
            let pb = BigInt::from_u64(p);
            for a in 1..p.min(200) {
                let ab = BigInt::from_u64(a);
                match ab.mod_sqrt(&pb) {
                    Some(r) => {
                        assert_eq!(r.mul(&r).modulo(&pb), ab, "p={p} a={a}");
                        assert_eq!(ab.jacobi(&pb), 1);
                    }
                    None => assert_eq!(ab.jacobi(&pb), -1, "p={p} a={a}"),
                }
            }
        }
        // p = 2^255 - 19 is 5 mod 8.
        let p = BigInt::one().shl(255).sub_u64(19);
        let a = BigInt::from_u64(123456789).pow_mod(&BigInt::from_u64(2), &p);
        let r = a.mod_sqrt(&p).unwrap();
        assert_eq!(r.mul(&r).modulo(&p), a);
    }

    #[test]
    fn square_root_and_jacobi() {
        let x = h("123456789abcdef0123456789abcdef0123456789abcdef");
        assert_eq!(x.mul(&x).isqrt(), x);
        assert_eq!(x.mul(&x).add_u64(5).isqrt(), x);
        assert_eq!(x.mul(&x).sub_u64(1).isqrt(), x.sub_u64(1));
        assert_eq!(BigInt::zero().isqrt(), BigInt::zero());

        assert_eq!(BigInt::from_u64(2).jacobi(&BigInt::from_u64(7)), 1);
        assert_eq!(BigInt::from_u64(3).jacobi(&BigInt::from_u64(7)), -1);
        assert_eq!(BigInt::from_u64(7).jacobi(&BigInt::from_u64(7)), 0);
    }

    #[test]
    fn primality() {
        let p256 = h("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff");
        assert!(p256.is_probably_prime(20));
        assert!(!p256.add_u64(2).is_probably_prime(20));
        // Carmichael numbers and a strong pseudoprime to base 2.
        for c in [561u64, 41041, 825265, 3215031751] {
            assert!(!BigInt::from_u64(c).is_probably_prime(12), "{c}");
        }
        // 2^384 - 225114369 is the field prime of the main curve.
        let p = BigInt::one().shl(384).sub_u64(225114369);
        assert!(p.is_probably_prime(64));
        assert!(!p.add_u64(2).is_probably_prime(20) || p.add_u64(2).rem_u64(3) != 0);
        assert!(!BigInt::from_u64(1).is_probably_prime(12));
        assert!(BigInt::from_u64(2).is_probably_prime(12));
    }

    #[test]
    fn bytes_round_trip() {
        let a = h("0102030405060708090a0b0c0d0e0f10");
        let b = a.to_bytes_be(20).unwrap();
        assert_eq!(b.len(), 20);
        assert_eq!(&b[..4], &[0, 0, 0, 0]);
        assert_eq!(BigInt::from_bytes_be(&b), a);
        assert!(a.to_bytes_be(15).is_none());
    }
}

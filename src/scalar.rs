//! Arithmetic modulo the group order `n`.

use core::ops::{Add, Mul, Neg, Sub};

use crate::arith::{add64, barrier, ct_limbs_eq, mask_from_bit, mul_add, sub64};
use crate::field::{mul6, sqr6};
use crate::modinv::{mod_inv, mod_inv_var, SCALAR_MOD_INFO};
use crate::zeroize::Zeroize;

/// The group order `n` as six little-endian limbs.
pub(crate) const SCALAR_N: [u64; 6] = [
    0x36432c91592e0c71,
    0x0362ea374cbd1d51,
    0x267ad6b9071c1733,
    0xfffffffffffffffe,
    0xffffffffffffffff,
    0xffffffffffffffff,
];

/// `2^384 - n`. It has 193 bits, so `2^384 = SCALAR_D mod n` lets a wide
/// value fold down by almost three limbs per round, the way libsecp256k1
/// reduces a 512-bit product with its 129-bit complement.
pub(crate) const SCALAR_D: [u64; 4] = [
    0xc9bcd36ea6d1f38f,
    0xfc9d15c8b342e2ae,
    0xd9852946f8e3e8cc,
    1,
];

/// `(n - 1)/2`, the largest scalar that counts as low.
pub(crate) const SCALAR_HALF_N: [u64; 6] = [
    0x9b219648ac970638,
    0x81b1751ba65e8ea8,
    0x133d6b5c838e0b99,
    0xffffffffffffffff,
    0xffffffffffffffff,
    0x7fffffffffffffff,
];

/// An integer modulo the group order `n`, stored as six 64-bit limbs in
/// little-endian order. Unlike a [`FieldVal`](crate::FieldVal) it is always
/// fully reduced.
///
/// A `Scalar` may be secret. It has no `Debug` output of its own beyond a
/// placeholder, and its equality test does not branch on the values.
#[derive(Clone, Copy)]
pub struct Scalar {
    pub(crate) n: [u64; 6],
}

impl core::fmt::Debug for Scalar {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Scalar(..)")
    }
}

/// Sets `r = a + m*SCALAR_D` over six limbs and returns the carry out.
#[inline(always)]
pub(crate) fn add_d(r: &mut [u64; 6], a: &[u64; 6], m: u64) -> u64 {
    let mut c;
    (c, r[0]) = mul_add(m, SCALAR_D[0], a[0], 0);
    (c, r[1]) = mul_add(m, SCALAR_D[1], a[1], c);
    (c, r[2]) = mul_add(m, SCALAR_D[2], a[2], c);
    (c, r[3]) = mul_add(m, SCALAR_D[3], a[3], c);
    (r[4], c) = add64(a[4], c, 0);
    (r[5], c) = add64(a[5], 0, c);
    c
}

impl Scalar {
    /// The scalar 0.
    pub const ZERO: Scalar = Scalar { n: [0; 6] };

    /// The scalar 1.
    pub const ONE: Scalar = Scalar {
        n: [1, 0, 0, 0, 0, 0],
    };

    /// Builds a scalar from a small integer.
    pub const fn from_u64(v: u64) -> Scalar {
        Scalar {
            n: [v, 0, 0, 0, 0, 0],
        }
    }

    /// Wraps limbs that are already known to be below `n`.
    pub(crate) const fn from_limbs(n: [u64; 6]) -> Scalar {
        Scalar { n }
    }

    /// Subtracts `n` from the 385-bit value `(top, self)` when it is at
    /// least `n`. The input must be below `2n`.
    pub(crate) fn reduce_once(&mut self, top: u64) {
        // s - n = s + SCALAR_D - 2^384. The subtraction applies when the
        // sum carries out, or when the value already had its 385th bit set.
        let mut t = [0u64; 6];
        let c = add_d(&mut t, &self.n, 1);

        let mask = mask_from_bit(c | top);
        for i in 0..6 {
            self.n[i] ^= mask & (self.n[i] ^ t[i]);
        }
    }

    /// Sets `self` to the 768-bit value `t` modulo `n`.
    pub(crate) fn reduce_wide(t: &[u64; 12]) -> Scalar {
        // Round one: fold the top six limbs. With SCALAR_D below 2^193 the
        // result is below 2^384 + 2^577, which fits ten limbs.
        let mut a = [0u64; 10];
        a[..6].copy_from_slice(&t[..6]);
        for i in 0..6 {
            let mut c;
            (c, a[i]) = mul_add(t[6 + i], SCALAR_D[0], a[i], 0);
            (c, a[i + 1]) = mul_add(t[6 + i], SCALAR_D[1], a[i + 1], c);
            (c, a[i + 2]) = mul_add(t[6 + i], SCALAR_D[2], a[i + 2], c);
            (c, a[i + 3]) = mul_add(t[6 + i], SCALAR_D[3], a[i + 3], c);
            for j in i + 4..10 {
                (a[j], c) = add64(a[j], c, 0);
            }
        }

        // Round two: fold the top four limbs, which hold a value below
        // 2^194. The result is below 2^384 + 2^387, so the seventh limb
        // stays below 9.
        let mut b = [0u64; 7];
        b[..6].copy_from_slice(&a[..6]);
        for i in 0..4 {
            let mut c;
            (c, b[i]) = mul_add(a[6 + i], SCALAR_D[0], b[i], 0);
            (c, b[i + 1]) = mul_add(a[6 + i], SCALAR_D[1], b[i + 1], c);
            (c, b[i + 2]) = mul_add(a[6 + i], SCALAR_D[2], b[i + 2], c);
            (c, b[i + 3]) = mul_add(a[6 + i], SCALAR_D[3], b[i + 3], c);
            for j in i + 4..7 {
                (b[j], c) = add64(b[j], c, 0);
            }
        }

        // Round three: fold the small seventh limb. This can carry out
        // once.
        let mut lo = [0u64; 6];
        lo.copy_from_slice(&b[..6]);
        let mut s = Scalar::ZERO;
        let c = add_d(&mut s.n, &lo, b[6]);

        // Round four: a carry leaves the low limbs below 9*SCALAR_D, so
        // folding it cannot carry again.
        lo = s.n;
        add_d(&mut s.n, &lo, c);

        s.reduce_once(0);
        s
    }

    fn mul_impl(a: &Scalar, b: &Scalar) -> Scalar {
        let mut t = [0u64; 12];
        mul6(&mut t, &a.n, &b.n);
        Scalar::reduce_wide(&t)
    }

    /// Returns `self^2 mod n`.
    pub fn square(&self) -> Scalar {
        let mut t = [0u64; 12];
        sqr6(&mut t, &self.n);
        Scalar::reduce_wide(&t)
    }

    fn add_impl(a: &Scalar, b: &Scalar) -> Scalar {
        let mut s = Scalar::ZERO;
        let mut c = 0;
        for i in 0..6 {
            (s.n[i], c) = add64(a.n[i], b.n[i], c);
        }
        s.reduce_once(c);
        s
    }

    /// Returns `-self mod n`.
    pub fn negate(&self) -> Scalar {
        let nonzero = self.n[0] | self.n[1] | self.n[2] | self.n[3] | self.n[4] | self.n[5];
        let mask = mask_from_bit((nonzero | nonzero.wrapping_neg()) >> 63);

        let mut bw = 0;
        let mut s = Scalar::ZERO;
        for i in 0..6 {
            let t;
            (t, bw) = sub64(SCALAR_N[i], self.n[i], bw);
            s.n[i] = t & mask;
        }
        s
    }

    fn sub_impl(a: &Scalar, b: &Scalar) -> Scalar {
        Scalar::add_impl(a, &b.negate())
    }

    /// Negates `self` when `mask` is all ones, and leaves it alone when
    /// `mask` is zero.
    pub(crate) fn cond_negate(&mut self, mask: u64) {
        let neg = self.negate();
        for i in 0..6 {
            self.n[i] ^= mask & (self.n[i] ^ neg.n[i]);
        }
    }

    /// Reports whether the scalar is zero.
    pub fn is_zero(&self) -> bool {
        barrier(self.n[0] | self.n[1] | self.n[2] | self.n[3] | self.n[4] | self.n[5]) == 0
    }

    /// Reports whether the scalar exceeds `(n - 1)/2`.
    pub fn is_high(&self) -> bool {
        let mut bw = 0;
        for i in 0..6 {
            (_, bw) = sub64(SCALAR_HALF_N[i], self.n[i], bw);
        }
        barrier(bw) == 1
    }

    /// Parses a 48-byte big-endian integer reduced modulo `n`. The flag is
    /// true when the input was already below `n`.
    pub fn from_bytes_reduced(b: &[u8; 48]) -> (Scalar, bool) {
        let mut s = Scalar::ZERO;
        for i in 0..6 {
            s.n[i] = u64::from_be_bytes(b[40 - 8 * i..48 - 8 * i].try_into().unwrap());
        }
        let before = s.n;
        s.reduce_once(0);
        let ok = ct_limbs_eq(&before, &s.n);
        (s, ok)
    }

    /// Parses a canonical 48-byte big-endian scalar. It returns `None` when
    /// the integer is not below `n`.
    pub fn from_bytes(b: &[u8; 48]) -> Option<Scalar> {
        let (s, ok) = Scalar::from_bytes_reduced(b);
        ok.then_some(s)
    }

    /// Returns the 48-byte big-endian encoding.
    pub fn to_bytes(&self) -> [u8; 48] {
        let mut b = [0u8; 48];
        for i in 0..6 {
            b[40 - 8 * i..48 - 8 * i].copy_from_slice(&self.n[i].to_be_bytes());
        }
        b
    }

    /// Returns `1/self`, with a sequence of operations that does not depend
    /// on the value. It uses the constant-time safegcd of [`crate::modinv`].
    /// The inverse of zero is zero.
    pub fn inverse(&self) -> Scalar {
        let mut t = self.n;
        mod_inv(&mut t, &SCALAR_MOD_INFO);
        Scalar { n: t }
    }

    /// Returns `1/self` in variable time. It must only be used on public
    /// values. The inverse of zero is zero.
    pub fn inverse_var(&self) -> Scalar {
        let mut t = self.n;
        mod_inv_var(&mut t, &SCALAR_MOD_INFO);
        Scalar { n: t }
    }

    /// Returns `self^(n-2)`, with a fixed 4-bit window over the public
    /// exponent. It is kept as an independent check on the safegcd inverses.
    #[cfg(test)]
    pub(crate) fn inverse_fermat(&self) -> Scalar {
        let mut table = [Scalar::ZERO; 16];
        table[0] = Scalar::ONE;
        table[1] = *self;
        for i in 2..16 {
            table[i] = table[i - 1] * self;
        }

        // n - 2 only changes the low limb of n.
        let mut exp = SCALAR_N;
        exp[0] -= 2;

        let mut r = Scalar::ONE;
        for i in (0..96).rev() {
            r = r.square().square().square().square();
            let d = (exp[i / 16] >> ((i % 16) * 4) & 0xf) as usize;
            if d != 0 {
                r = r * table[d];
            }
        }
        r
    }

    /// Returns the number of significant bits.
    #[cfg(test)]
    pub(crate) fn bit_len(&self) -> usize {
        for i in (0..6).rev() {
            if self.n[i] != 0 {
                return i * 64 + (64 - self.n[i].leading_zeros() as usize);
            }
        }
        0
    }
}

impl Zeroize for Scalar {
    fn zeroize(&mut self) {
        self.n.zeroize();
    }
}

impl PartialEq for Scalar {
    /// Compares without branching on the values.
    fn eq(&self, other: &Scalar) -> bool {
        let mut acc = 0u64;
        for i in 0..6 {
            acc |= self.n[i] ^ other.n[i];
        }
        barrier(acc) == 0
    }
}

impl Eq for Scalar {}

macro_rules! forward_binop {
    ($tr:ident, $m:ident, $imp:path) => {
        impl<'a, 'b> $tr<&'b Scalar> for &'a Scalar {
            type Output = Scalar;
            #[inline]
            fn $m(self, rhs: &'b Scalar) -> Scalar {
                $imp(self, rhs)
            }
        }
        impl<'a> $tr<&'a Scalar> for Scalar {
            type Output = Scalar;
            #[inline]
            fn $m(self, rhs: &'a Scalar) -> Scalar {
                $imp(&self, rhs)
            }
        }
        impl<'a> $tr<Scalar> for &'a Scalar {
            type Output = Scalar;
            #[inline]
            fn $m(self, rhs: Scalar) -> Scalar {
                $imp(self, &rhs)
            }
        }
        impl $tr<Scalar> for Scalar {
            type Output = Scalar;
            #[inline]
            fn $m(self, rhs: Scalar) -> Scalar {
                $imp(&self, &rhs)
            }
        }
    };
}

forward_binop!(Mul, mul, Scalar::mul_impl);
forward_binop!(Add, add, Scalar::add_impl);
forward_binop!(Sub, sub, Scalar::sub_impl);

impl Neg for Scalar {
    type Output = Scalar;
    fn neg(self) -> Scalar {
        self.negate()
    }
}

impl Neg for &Scalar {
    type Output = Scalar;
    fn neg(self) -> Scalar {
        self.negate()
    }
}

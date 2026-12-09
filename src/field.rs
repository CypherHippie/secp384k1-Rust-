//! Arithmetic in the field of integers modulo `p = 2^384 - 225114369`.

use core::ops::{Add, Mul, Neg, Sub};

use crate::arith::{add64, barrier, ct_limbs_eq, mask_from_bit, mul64, mul_add, sub64};
use crate::modinv::{mod_inv, mod_inv_var, FIELD_MOD_INFO};
use crate::zeroize::Zeroize;

/// The constant in the field prime `p = 2^384 - FIELD_C`. Since `2^384 =
/// FIELD_C mod p`, a 768-bit product `lo + 2^384*hi` reduces to `lo +
/// FIELD_C*hi` with six single-word multiplications. The constant has 28
/// bits, so the carry out of that fold is below `2^29` and a second,
/// one-limb fold finishes the reduction.
pub(crate) const FIELD_C: u64 = 225_114_369;

/// The field prime as six little-endian limbs.
pub(crate) const FIELD_P: [u64; 6] = [
    u64::MAX - FIELD_C + 1,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
];

/// An element of the field of integers modulo `p = 2^384 - 225114369`,
/// stored as six 64-bit limbs in little-endian order.
///
/// libsecp256k1 uses 5x52 limbs because portable C cannot reach the carry
/// flag, and the spare bits let it defer carries. Rust, like Go, lowers
/// add-with-carry and the full 64x64 product to single instructions, which
/// makes saturated limbs the better fit: a multiplication is 36 word
/// products instead of the 49 that seven 56-bit limbs would take.
///
/// A `FieldVal` is weakly reduced. Every operation returns a value in
/// `[0, 2^384)`, which may exceed `p` by less than `FIELD_C`. [`normalize`]
/// brings it into `[0, p)`. Operations accept weakly reduced inputs, so
/// normalization is only needed before comparing or serializing. Equality
/// ([`PartialEq`]) normalizes for you.
///
/// [`normalize`]: FieldVal::normalize
#[derive(Clone, Copy)]
pub struct FieldVal {
    pub(crate) n: [u64; 6],
}

impl FieldVal {
    /// The field element 0.
    pub const ZERO: FieldVal = FieldVal { n: [0; 6] };

    /// The field element 1.
    pub const ONE: FieldVal = FieldVal {
        n: [1, 0, 0, 0, 0, 0],
    };

    /// Builds a field element from a small integer.
    pub const fn from_u64(v: u64) -> FieldVal {
        FieldVal {
            n: [v, 0, 0, 0, 0, 0],
        }
    }

    /// Builds a field element from raw little-endian limbs. The value is
    /// taken as is, so it may exceed `p`; it stays weakly reduced.
    pub(crate) const fn from_limbs(n: [u64; 6]) -> FieldVal {
        FieldVal { n }
    }
}

impl core::fmt::Debug for FieldVal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // Field elements are public in this crate, but they can hold secret
        // intermediates too, so Debug does not print them.
        f.write_str("FieldVal(..)")
    }
}

/// 6x6-limb schoolbook product.
///
/// Each row `a[i]*b` is added in two carry chains, one for the low words of
/// the six products and one for the high words. A chain of plain
/// add-with-carry steps compiles to consecutive `adc` instructions, where
/// the textbook multiply-accumulate step needs two separate carries per
/// product.
#[inline(always)]
pub(crate) fn mul6(t: &mut [u64; 12], a: &[u64; 6], b: &[u64; 6]) {
    let (b0, b1, b2, b3, b4, b5) = (b[0], b[1], b[2], b[3], b[4], b[5]);

    let (mut t0, mut t1, mut t2, mut t3, mut t4, mut t5);
    let mut c;
    let mut d;
    {
        let ai = a[0];
        let (h0, l0) = mul64(ai, b0);
        let (h1, l1) = mul64(ai, b1);
        let (h2, l2) = mul64(ai, b2);
        let (h3, l3) = mul64(ai, b3);
        let (h4, l4) = mul64(ai, b4);
        let (h5, l5) = mul64(ai, b5);

        t[0] = l0;
        (t0, c) = add64(l1, h0, 0);
        (t1, c) = add64(l2, h1, c);
        (t2, c) = add64(l3, h2, c);
        (t3, c) = add64(l4, h3, c);
        (t4, c) = add64(l5, h4, c);
        t5 = h5 + c;
    }

    // t0..t5 hold the six words of the running sum above t[i-1].
    for i in 1..6 {
        let ai = a[i];
        let (h0, l0) = mul64(ai, b0);
        let (h1, l1) = mul64(ai, b1);
        let (h2, l2) = mul64(ai, b2);
        let (h3, l3) = mul64(ai, b3);
        let (h4, l4) = mul64(ai, b4);
        let (h5, l5) = mul64(ai, b5);

        (t0, c) = add64(t0, l0, 0);
        (t1, c) = add64(t1, l1, c);
        (t2, c) = add64(t2, l2, c);
        (t3, c) = add64(t3, l3, c);
        (t4, c) = add64(t4, l4, c);
        (t5, c) = add64(t5, l5, c);
        t[i] = t0;

        // The row sum fits in seven words, so the top word h5 + c + d
        // cannot overflow.
        (t0, d) = add64(t1, h0, 0);
        (t1, d) = add64(t2, h1, d);
        (t2, d) = add64(t3, h2, d);
        (t3, d) = add64(t4, h3, d);
        (t4, d) = add64(t5, h4, d);
        t5 = h5 + c + d;
    }
    t[6] = t0;
    t[7] = t1;
    t[8] = t2;
    t[9] = t3;
    t[10] = t4;
    t[11] = t5;
}

/// 6-limb squaring. It computes the 15 products `a[i]*a[j]` with `i < j`
/// once, doubles them, and adds the six squares `a[i]^2`, for 21 word
/// products instead of 36. The cross products use the same two carry chains
/// per row as [`mul6`].
///
/// The Go reference keeps a second copy of this body fused with the
/// reduction, so that its compiler keeps the twelve words in registers. Here
/// the function is inlined into its callers and LLVM does that on its own, so
/// there is one copy.
#[inline(always)]
pub(crate) fn sqr6(t: &mut [u64; 12], a: &[u64; 6]) {
    let (a0, a1, a2, a3, a4, a5) = (a[0], a[1], a[2], a[3], a[4], a[5]);

    // Row 0: a0 * (a1..a5) lands in words 1..6.
    let (h1, l1) = mul64(a0, a1);
    let (h2, l2) = mul64(a0, a2);
    let (h3, l3) = mul64(a0, a3);
    let (h4, l4) = mul64(a0, a4);
    let (h5, l5) = mul64(a0, a5);
    let mut u1 = l1;
    let (mut u2, mut c) = add64(l2, h1, 0);
    let mut u3;
    let mut u4;
    let mut u5;
    (u3, c) = add64(l3, h2, c);
    (u4, c) = add64(l4, h3, c);
    (u5, c) = add64(l5, h4, c);
    let mut u6 = h5 + c;

    // Row 1: a1 * (a2..a5) lands in words 3..7.
    let (h2, l2) = mul64(a1, a2);
    let (h3, l3) = mul64(a1, a3);
    let (h4, l4) = mul64(a1, a4);
    let (h5, l5) = mul64(a1, a5);
    let mut d;
    (u3, c) = add64(u3, l2, 0);
    (u4, c) = add64(u4, l3, c);
    (u5, c) = add64(u5, l4, c);
    (u6, c) = add64(u6, l5, c);
    (u4, d) = add64(u4, h2, 0);
    (u5, d) = add64(u5, h3, d);
    (u6, d) = add64(u6, h4, d);
    let mut u7 = h5 + c + d;

    // Row 2: a2 * (a3..a5) lands in words 5..8.
    let (h3, l3) = mul64(a2, a3);
    let (h4, l4) = mul64(a2, a4);
    let (h5, l5) = mul64(a2, a5);
    (u5, c) = add64(u5, l3, 0);
    (u6, c) = add64(u6, l4, c);
    (u7, c) = add64(u7, l5, c);
    (u6, d) = add64(u6, h3, 0);
    (u7, d) = add64(u7, h4, d);
    let mut u8 = h5 + c + d;

    // Row 3: a3 * (a4, a5) lands in words 7..9.
    let (h4, l4) = mul64(a3, a4);
    let (h5, l5) = mul64(a3, a5);
    (u7, c) = add64(u7, l4, 0);
    (u8, c) = add64(u8, l5, c);
    (u8, d) = add64(u8, h4, 0);
    let mut u9 = h5 + c + d;

    // Row 4: a4 * a5 lands in words 9..10.
    let (h5, l5) = mul64(a4, a5);
    (u9, c) = add64(u9, l5, 0);
    let mut u10 = h5 + c;

    // Double the cross terms. Shifts keep the eleven words independent of
    // each other, where an add chain would put a carry through all of them.
    let u11 = u10 >> 63;
    u10 = u10 << 1 | u9 >> 63;
    u9 = u9 << 1 | u8 >> 63;
    u8 = u8 << 1 | u7 >> 63;
    u7 = u7 << 1 | u6 >> 63;
    u6 = u6 << 1 | u5 >> 63;
    u5 = u5 << 1 | u4 >> 63;
    u4 = u4 << 1 | u3 >> 63;
    u3 = u3 << 1 | u2 >> 63;
    u2 = u2 << 1 | u1 >> 63;
    u1 <<= 1;

    // Add the squares on the diagonal.
    let (s0h, s0l) = mul64(a0, a0);
    let (s1h, s1l) = mul64(a1, a1);
    let (s2h, s2l) = mul64(a2, a2);
    let (s3h, s3l) = mul64(a3, a3);
    let (s4h, s4l) = mul64(a4, a4);
    let (s5h, s5l) = mul64(a5, a5);

    t[0] = s0l;
    (t[1], c) = add64(u1, s0h, 0);
    (t[2], c) = add64(u2, s1l, c);
    (t[3], c) = add64(u3, s1h, c);
    (t[4], c) = add64(u4, s2l, c);
    (t[5], c) = add64(u5, s2h, c);
    (t[6], c) = add64(u6, s3l, c);
    (t[7], c) = add64(u7, s3h, c);
    (t[8], c) = add64(u8, s4l, c);
    (t[9], c) = add64(u9, s4h, c);
    (t[10], c) = add64(u10, s5l, c);
    (t[11], _) = add64(u11, s5h, c);
}

/// Sets `r` to a weakly reduced representative of the 768-bit value `t`.
#[inline(always)]
pub(crate) fn reduce(r: &mut [u64; 6], t: &[u64; 12]) {
    // First fold: r = lo + FIELD_C*hi. The low and high words of the six
    // products go in as two carry chains, as in mul6.
    let (h0, l0) = mul64(t[6], FIELD_C);
    let (h1, l1) = mul64(t[7], FIELD_C);
    let (h2, l2) = mul64(t[8], FIELD_C);
    let (h3, l3) = mul64(t[9], FIELD_C);
    let (h4, l4) = mul64(t[10], FIELD_C);
    let (h5, l5) = mul64(t[11], FIELD_C);

    let (r0, mut c) = add64(t[0], l0, 0);
    let (r1, cc) = add64(t[1], l1, c);
    c = cc;
    let (r2, cc) = add64(t[2], l2, c);
    c = cc;
    let (r3, cc) = add64(t[3], l3, c);
    c = cc;
    let (r4, cc) = add64(t[4], l4, c);
    c = cc;
    let (r5, cc) = add64(t[5], l5, c);
    c = cc;

    let (r1, d) = add64(r1, h0, 0);
    let (r2, d) = add64(r2, h1, d);
    let (r3, d) = add64(r3, h2, d);
    let (r4, d) = add64(r4, h3, d);
    let (r5, d) = add64(r5, h4, d);
    *r = [r0, r1, r2, r3, r4, r5];

    // Each high word is below 2^28, so the overflow is below 2^29.
    c += h5 + d;

    // Second fold: c is below 2^29, so c*FIELD_C fits in one word.
    fold_carry(r, c);
}

/// Adds `c*2^384` to `r` modulo `p`. It needs `(c+1)*FIELD_C` to be at most
/// `2^64`: the product `c*FIELD_C` has to fit a word, and the last step
/// below needs room for one more `FIELD_C`. [`reduce`] passes a `c` below
/// `2^29`, and [`FieldVal::mul_int`] passes at most `k-1` for a `k` with
/// `k*FIELD_C` at most `2^64`. The Lean proof of the Go original of this
/// function (`lean/K384/Limbs/Field.lean`) uses this bound.
#[inline(always)]
pub(crate) fn fold_carry(r: &mut [u64; 6], c: u64) {
    let cc;
    (r[0], cc) = add64(r[0], c * FIELD_C, 0);
    let (r1, cc) = add64(r[1], 0, cc);
    let (r2, cc) = add64(r[2], 0, cc);
    let (r3, cc) = add64(r[3], 0, cc);
    let (r4, cc) = add64(r[4], 0, cc);
    let (r5, cc) = add64(r[5], 0, cc);
    r[1] = r1;
    r[2] = r2;
    r[3] = r3;
    r[4] = r4;
    r[5] = r5;

    // A carry here means the sum wrapped past 2^384, which leaves a low
    // limb below c*FIELD_C. Adding FIELD_C once more cannot carry again.
    r[0] += cc * FIELD_C;
}

impl FieldVal {
    fn mul_impl(a: &FieldVal, b: &FieldVal) -> FieldVal {
        // Fusing the product and the reduction was measured slower in the
        // Go reference: the full product needs more live words than there
        // are registers. The two stay separate here too.
        let mut t = [0u64; 12];
        mul6(&mut t, &a.n, &b.n);
        let mut r = [0u64; 6];
        reduce(&mut r, &t);
        FieldVal { n: r }
    }

    /// Returns `self^2`.
    #[inline]
    pub fn square(&self) -> FieldVal {
        let mut t = [0u64; 12];
        sqr6(&mut t, &self.n);
        let mut r = [0u64; 6];
        reduce(&mut r, &t);
        FieldVal { n: r }
    }

    /// Returns `self^(2^k)` for `k >= 1`.
    pub(crate) fn square_n(&self, k: u32) -> FieldVal {
        let mut f = self.square();
        for _ in 1..k {
            f = f.square();
        }
        f
    }

    fn add_impl(a: &FieldVal, b: &FieldVal) -> FieldVal {
        let mut n = [0u64; 6];
        let mut c = 0;
        for i in 0..6 {
            (n[i], c) = add64(a.n[i], b.n[i], c);
        }

        // This is fold_carry written out.
        let mut cc;
        (n[0], cc) = add64(n[0], c * FIELD_C, 0);
        for limb in n.iter_mut().skip(1) {
            (*limb, cc) = add64(*limb, 0, cc);
        }
        n[0] += cc * FIELD_C;
        FieldVal { n }
    }

    fn sub_impl(a: &FieldVal, b: &FieldVal) -> FieldVal {
        let mut n = [0u64; 6];
        let mut bw = 0;
        for i in 0..6 {
            (n[i], bw) = sub64(a.n[i], b.n[i], bw);
        }

        // A borrow means the limbs hold a - b + 2^384, which is FIELD_C too
        // large modulo p.
        (n[0], bw) = sub64(n[0], bw * FIELD_C, 0);
        for limb in n.iter_mut().skip(1) {
            (*limb, bw) = sub64(*limb, 0, bw);
        }

        // A second borrow leaves a value within FIELD_C of 2^384, so taking
        // FIELD_C off the low limb cannot borrow again.
        n[0] -= bw * FIELD_C;
        FieldVal { n }
    }

    /// Returns `-self`.
    pub fn negate(&self) -> FieldVal {
        FieldVal::sub_impl(&FieldVal::ZERO, self)
    }

    /// Returns `self*k` for a small `k`. The product `k*FIELD_C` must be at
    /// most `2^64`, which holds for every `k` up to `2^36`.
    pub(crate) fn mul_int(&self, k: u64) -> FieldVal {
        // Every call site passes a small constant. The bound is what makes
        // the final fold_carry exact, so it is also checked in release
        // builds; the argument is public data and never a secret.
        assert!(k <= 1 << 36, "mul_int multiplier out of range");
        let mut n = [0u64; 6];
        let mut c;
        (c, n[0]) = mul64(self.n[0], k);
        for i in 1..6 {
            (c, n[i]) = mul_add(self.n[i], k, 0, c);
        }
        fold_carry(&mut n, c);
        FieldVal { n }
    }

    /// Returns `2*self`.
    pub fn double(&self) -> FieldVal {
        FieldVal::add_impl(self, self)
    }

    /// Brings the value into the canonical range `[0, p)` and returns it.
    /// It does not branch on the value.
    pub fn normalize(&self) -> FieldVal {
        // f >= p exactly when f + FIELD_C carries out of 2^384, and then
        // the low limbs of that sum are f - p.
        let mut t = [0u64; 6];
        let mut c;
        (t[0], c) = add64(self.n[0], FIELD_C, 0);
        for i in 1..6 {
            (t[i], c) = add64(self.n[i], 0, c);
        }

        let mask = mask_from_bit(c);
        let mut n = self.n;
        for i in 0..6 {
            n[i] ^= mask & (n[i] ^ t[i]);
        }
        FieldVal { n }
    }

    /// Reports whether the value is zero modulo `p`. It does not branch on
    /// the value.
    pub fn is_zero(&self) -> bool {
        let t = self.normalize();
        barrier(t.n[0] | t.n[1] | t.n[2] | t.n[3] | t.n[4] | t.n[5]) == 0
    }

    /// Reports whether the canonical representative is odd.
    pub fn is_odd(&self) -> bool {
        self.normalize().n[0] & 1 == 1
    }

    /// Sets `self = a` when `mask` is all ones and leaves it alone when
    /// `mask` is zero.
    #[inline]
    pub(crate) fn select_assign(&mut self, a: &FieldVal, mask: u64) {
        for i in 0..6 {
            self.n[i] ^= mask & (self.n[i] ^ a.n[i]);
        }
    }

    /// Parses a 48-byte big-endian integer, reduced modulo `p`. The flag is
    /// true when the input was already below `p`.
    pub fn from_bytes_reduced(b: &[u8; 48]) -> (FieldVal, bool) {
        let mut n = [0u64; 6];
        for i in 0..6 {
            n[i] = u64::from_be_bytes(b[40 - 8 * i..48 - 8 * i].try_into().unwrap());
        }
        let before = FieldVal { n };
        let after = before.normalize();
        (after, ct_limbs_eq(&before.n, &after.n))
    }

    /// Parses a canonical 48-byte big-endian encoding. It returns `None`
    /// when the integer is not below `p`.
    pub fn from_bytes(b: &[u8; 48]) -> Option<FieldVal> {
        let (f, ok) = FieldVal::from_bytes_reduced(b);
        ok.then_some(f)
    }

    /// Returns the canonical 48-byte big-endian encoding.
    pub fn to_bytes(&self) -> [u8; 48] {
        let t = self.normalize();
        let mut b = [0u8; 48];
        for i in 0..6 {
            b[40 - 8 * i..48 - 8 * i].copy_from_slice(&t.n[i].to_be_bytes());
        }
        b
    }

    /// Returns `self^(2^356 - 1)`, the run of one bits that leads both the
    /// inversion and the square root exponents. The chain builds runs of
    /// 1, 2, 3, 6, 12, 24, 48, 96 and 192 ones and joins 192+96+48+12+6+2 =
    /// 356.
    fn pow2_356m1(&self) -> FieldVal {
        let a = self;
        let x2 = a.square() * a;
        let x3 = x2.square() * a;
        let x6 = x3.square_n(3) * &x3;
        let x12 = x6.square_n(6) * &x6;
        let x24 = x12.square_n(12) * &x12;
        let x48 = x24.square_n(24) * &x24;
        let x96 = x48.square_n(48) * &x48;
        let x192 = x96.square_n(96) * &x96;

        let mut t = x192.square_n(96) * &x96;
        t = t.square_n(48) * &x48;
        t = t.square_n(12) * &x12;
        t = t.square_n(6) * &x6;
        t = t.square_n(2) * &x2;
        t
    }

    /// Returns `self^(2^nbits) * a^tail` by square-and-multiply over the
    /// low bits of a public exponent.
    fn pow_tail(&self, a: &FieldVal, tail: u32, nbits: u32) -> FieldVal {
        let mut f = *self;
        for i in (0..nbits).rev() {
            f = f.square();
            if tail >> i & 1 == 1 {
                f = f * a;
            }
        }
        f
    }

    /// Returns `1/self`, with a sequence of operations that does not depend
    /// on the value. It uses the constant-time safegcd of [`crate::modinv`].
    /// The inverse of zero is zero.
    pub fn inverse(&self) -> FieldVal {
        let mut t = self.normalize().n;
        mod_inv(&mut t, &FIELD_MOD_INFO);
        FieldVal { n: t }
    }

    /// Returns `1/self` in variable time. It must only be used on public
    /// values. The inverse of zero is zero.
    pub fn inverse_var(&self) -> FieldVal {
        let mut t = self.normalize().n;
        mod_inv_var(&mut t, &FIELD_MOD_INFO);
        FieldVal { n: t }
    }

    /// Returns `1/self` using Fermat's little theorem. The exponent is `p -
    /// 2 = (2^356 - 1)*2^28 + 0x29506fd`. It is kept as an independent check
    /// on the safegcd inverses.
    #[cfg(test)]
    pub(crate) fn inverse_fermat(&self) -> FieldVal {
        self.pow2_356m1().pow_tail(self, 0x29506fd, 28)
    }

    /// Returns a square root of `self`, or `None` when it is not a square.
    /// Since `p = 3 mod 4`, the candidate root is `a^((p+1)/4)`, and `(p+1)/4
    /// = (2^356 - 1)*2^26 + 0xa541c0`. Which of the two roots comes back is
    /// fixed but not specified.
    pub fn sqrt(&self) -> Option<FieldVal> {
        let f = self.pow2_356m1().pow_tail(self, 0xa541c0, 26);
        (f.square() == *self).then_some(f)
    }
}

impl Zeroize for FieldVal {
    fn zeroize(&mut self) {
        self.n.zeroize();
    }
}

impl PartialEq for FieldVal {
    /// Compares modulo `p`, without branching on the values.
    fn eq(&self, other: &FieldVal) -> bool {
        (self - other).is_zero()
    }
}

impl Eq for FieldVal {}

macro_rules! forward_binop {
    ($tr:ident, $m:ident, $imp:path) => {
        impl<'a, 'b> $tr<&'b FieldVal> for &'a FieldVal {
            type Output = FieldVal;
            #[inline]
            fn $m(self, rhs: &'b FieldVal) -> FieldVal {
                $imp(self, rhs)
            }
        }
        impl<'a> $tr<&'a FieldVal> for FieldVal {
            type Output = FieldVal;
            #[inline]
            fn $m(self, rhs: &'a FieldVal) -> FieldVal {
                $imp(&self, rhs)
            }
        }
        impl<'a> $tr<FieldVal> for &'a FieldVal {
            type Output = FieldVal;
            #[inline]
            fn $m(self, rhs: FieldVal) -> FieldVal {
                $imp(self, &rhs)
            }
        }
        impl $tr<FieldVal> for FieldVal {
            type Output = FieldVal;
            #[inline]
            fn $m(self, rhs: FieldVal) -> FieldVal {
                $imp(&self, &rhs)
            }
        }
    };
}

forward_binop!(Mul, mul, FieldVal::mul_impl);
forward_binop!(Add, add, FieldVal::add_impl);
forward_binop!(Sub, sub, FieldVal::sub_impl);

impl Neg for FieldVal {
    type Output = FieldVal;
    fn neg(self) -> FieldVal {
        self.negate()
    }
}

impl Neg for &FieldVal {
    type Output = FieldVal;
    fn neg(self) -> FieldVal {
        self.negate()
    }
}

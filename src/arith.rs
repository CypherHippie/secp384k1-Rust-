//! Word-level primitives: add with carry, subtract with borrow and the full
//! 64x64 product.
//!
//! The argument and result order follow Go's `math/bits` (`Add64`, `Sub64`,
//! `Mul64`), so that the limb routines read line by line against the
//! reference implementation. Each compiles to the matching single
//! instruction sequence on mainstream targets, and none of them branches.

/// Returns `(a + b + carry, carry out)`. The carry in must be 0 or 1.
#[inline(always)]
pub(crate) fn add64(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let t = a as u128 + b as u128 + carry as u128;
    (t as u64, (t >> 64) as u64)
}

/// Returns `(a - b - borrow, borrow out)`. The borrow in must be 0 or 1.
#[inline(always)]
pub(crate) fn sub64(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let t = (a as u128)
        .wrapping_sub(b as u128)
        .wrapping_sub(borrow as u128);
    (t as u64, (t >> 127) as u64)
}

/// Returns the 128-bit product `a*b` as `(high, low)`.
#[inline(always)]
pub(crate) fn mul64(a: u64, b: u64) -> (u64, u64) {
    let t = a as u128 * b as u128;
    ((t >> 64) as u64, t as u64)
}

/// Returns `a*b + t + c` as `(high, low)`. The sum cannot overflow 128 bits
/// because `(2^64-1)^2 + 2*(2^64-1) = 2^128 - 1`.
#[inline(always)]
pub(crate) fn mul_add(a: u64, b: u64, t: u64, c: u64) -> (u64, u64) {
    let r = a as u128 * b as u128 + t as u128 + c as u128;
    ((r >> 64) as u64, r as u64)
}

/// Hides the value of a mask from the optimizer.
///
/// A mask built from a carry or a comparison can be turned back into a
/// branch by LLVM, which defeats the point of building it. Passing it through
/// `black_box` makes the compiler treat it as unknown. This is the same value
/// barrier the `subtle` crate uses. It is best effort: Rust gives no
/// guarantee, and the generated code has to be inspected to be sure.
#[inline(always)]
pub(crate) fn barrier(x: u64) -> u64 {
    core::hint::black_box(x)
}

/// Returns an all-ones mask when `a == b` and zero otherwise.
#[inline(always)]
pub(crate) fn ct_eq(a: u64, b: u64) -> u64 {
    let x = a ^ b;
    barrier(((x | x.wrapping_neg()) >> 63).wrapping_sub(1))
}

/// Returns an all-ones mask when `bit` is 1 and zero when it is 0.
#[inline(always)]
pub(crate) fn mask_from_bit(bit: u64) -> u64 {
    barrier(bit.wrapping_neg())
}

/// Reports whether two limb arrays are equal, reading every limb whatever
/// the values are.
///
/// `a == b` on arrays can compile to `bcmp`, which stops at the first
/// difference. Memcheck reported that at every opt-level tried except 3.
#[inline(always)]
pub(crate) fn ct_limbs_eq(a: &[u64; 6], b: &[u64; 6]) -> bool {
    let mut diff = 0;
    for i in 0..6 {
        diff |= a[i] ^ b[i];
    }
    barrier(diff) == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitives() {
        assert_eq!(add64(u64::MAX, 1, 0), (0, 1));
        assert_eq!(add64(u64::MAX, u64::MAX, 1), (u64::MAX, 1));
        assert_eq!(add64(1, 2, 1), (4, 0));
        assert_eq!(sub64(0, 1, 0), (u64::MAX, 1));
        assert_eq!(sub64(0, 0, 1), (u64::MAX, 1));
        assert_eq!(sub64(5, 3, 1), (1, 0));
        assert_eq!(sub64(0, u64::MAX, 1), (0, 1));
        assert_eq!(mul64(u64::MAX, u64::MAX), (u64::MAX - 1, 1));
        assert!(ct_limbs_eq(&[7; 6], &[7; 6]));
        for i in 0..6 {
            let mut other = [7; 6];
            other[i] ^= 1 << 63;
            assert!(!ct_limbs_eq(&[7; 6], &other));
        }
        assert_eq!(ct_eq(5, 5), u64::MAX);
        assert_eq!(ct_eq(5, 6), 0);
        assert_eq!(ct_eq(0, 1 << 63), 0);
        assert_eq!(mask_from_bit(1), u64::MAX);
        assert_eq!(mask_from_bit(0), 0);
        assert_eq!(
            mul_add(u64::MAX, u64::MAX, u64::MAX, u64::MAX),
            (u64::MAX, u64::MAX)
        );
    }
}

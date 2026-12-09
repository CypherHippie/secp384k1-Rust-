//! Tests. Every arithmetic routine is checked against the independent
//! big-integer oracle in the `curvesearch` crate, and the whole stack is
//! checked against vectors produced by the Go reference.

mod field_scalar;
mod go_vectors;
mod group;
mod lean_model;
mod modinv;
mod msm;
mod schnorr;

use curvesearch::bigint::BigInt;

use crate::field::FieldVal;
use crate::scalar::Scalar;

/// A small deterministic generator (SplitMix64), so that every run sees the
/// same inputs.
pub(crate) struct Rng(u64);

impl Rng {
    pub(crate) fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub(crate) fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    pub(crate) fn below(&mut self, n: u64) -> u64 {
        self.u64() % n
    }

    pub(crate) fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut b = [0u8; N];
        for c in b.chunks_mut(8) {
            let w = self.u64().to_le_bytes();
            c.copy_from_slice(&w[..c.len()]);
        }
        b
    }

    /// A random integer below `max`, by rejection from the next power of two.
    pub(crate) fn big_below(&mut self, max: &BigInt) -> BigInt {
        let bits = max.bit_len();
        loop {
            let b: [u8; 56] = self.bytes();
            let v = BigInt::from_bytes_be(&b).modulo(&BigInt::one().shl(bits));
            if v < *max {
                return v;
            }
        }
    }
}

pub(crate) fn big(s: &str) -> BigInt {
    BigInt::from_hex(s).expect("bad hex")
}

pub(crate) fn bigp() -> BigInt {
    BigInt::one().shl(384).sub_u64(crate::field::FIELD_C)
}

pub(crate) fn bign() -> BigInt {
    big(
        "fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c1733\
         0362ea374cbd1d5136432c91592e0c71",
    )
}

pub(crate) fn limbs_to_big(n: &[u64]) -> BigInt {
    BigInt::from_limbs(n)
}

pub(crate) fn big_to_limbs(v: &BigInt) -> [u64; 6] {
    v.to_limbs::<6>().expect("does not fit six limbs")
}

pub(crate) fn field_big(f: &FieldVal) -> BigInt {
    limbs_to_big(&f.n)
}

pub(crate) fn scalar_big(s: &Scalar) -> BigInt {
    limbs_to_big(&s.n)
}

pub(crate) fn hex_bytes<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), 2 * N, "bad hex length");
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

pub(crate) fn to_hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

//! A 384-bit analogue of Bitcoin's secp256k1: the curve `y^2 = x^3 + 7` over
//! the pseudo-Mersenne prime `p = 2^384 - 225114369`, with prime group order,
//! cofactor one, and the same cheap endomorphism that libsecp256k1 uses for
//! its GLV speedup.
//!
//! This is a Rust port of the Go implementation in `reference-go/`, written
//! with no dependencies. It keeps the limb algorithms of the reference
//! step for step, so that the constants, the test vectors and the Lean model
//! of the limb arithmetic carry over, and it adds what Rust makes possible:
//! no way to build an invalid public key, a private key that wipes itself,
//! errors that cannot be ignored, and operator-based point formulas.
//!
//! # Status
//!
//! SEC 2 never defined a `secp384k1`. The curve has had no outside review,
//! the Schnorr scheme here is not a standard, and the signing path is written
//! to be constant time and has been tested for leaks on one machine only (see
//! `docs/wiki/verification/constant-time-testing.md`). **Do not use it for real
//! keys.** Like every elliptic curve, it falls to Shor's algorithm.
//!
//! # Example
//!
//! ```
//! use secp384k1::PrivateKey;
//!
//! let key = PrivateKey::from_bytes(&[7u8; 48]).unwrap();
//! let sig = key.sign(b"hello", None).unwrap();
//! assert!(key.public_key().verify(b"hello", &sig));
//! assert!(!key.public_key().verify(b"hullo", &sig));
//! ```

#![deny(unsafe_code)]
// The limb routines index several parallel arrays with one counter and use
// `&a * &b` on `Copy` values, so that they read line by line against the Go
// reference and the Lean model. Clippy's style preferences would obscure that.
#![allow(clippy::needless_range_loop, clippy::op_ref)]
#![warn(missing_docs)]

mod arith;
mod consts;
pub mod ct;
mod ecmult;
mod error;
mod field;
mod group;
mod modinv;
mod msm;
mod scalar;
mod schnorr;
pub mod sha384;
mod zeroize;

pub use ct::Blinding;
pub use ecmult::{double_scalar_mult, scalar_base_mult, scalar_mult, scalar_mult_plain};
pub use error::Error;
pub use field::FieldVal;
pub use group::{generator, AffinePoint, JacobianPoint};
pub use msm::{multi_scalar_mult, multi_scalar_mult_simple, multi_scalar_mult_with_window};
pub use scalar::Scalar;
pub use schnorr::{
    find_invalid, verify_batch, BatchItem, PrivateKey, PublicKey, Signature, PUBLIC_KEY_SIZE,
    SIGNATURE_SIZE,
};

#[cfg(test)]
mod tests;

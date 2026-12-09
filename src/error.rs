//! Error type of the signature scheme.

use core::fmt;

/// Errors returned by key handling and signing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// A private key that is zero or not below the group order.
    InvalidPrivateKey,
    /// 48 bytes that are not the x-coordinate of a curve point.
    InvalidPublicKey,
    /// The nonce hash reduced to zero modulo the group order. This has
    /// probability about 2^-383. The caller may retry with other auxiliary
    /// randomness.
    ZeroNonce,
    /// A signature failed its own verification, which points to a fault
    /// in the computation. Nothing was released.
    FaultDetected,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Error::InvalidPrivateKey => "secp384k1: private key out of range",
            Error::InvalidPublicKey => "secp384k1: not a valid public key",
            Error::ZeroNonce => "secp384k1: zero nonce",
            Error::FaultDetected => "secp384k1: signature failed self-verification",
        })
    }
}

impl std::error::Error for Error {}

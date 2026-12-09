//! Best-effort wiping of secret memory.
//!
//! A plain store of zeros to a value that is about to be dropped is a dead
//! store, and the optimizer removes it. Volatile writes cannot be removed,
//! and the fence stops them from being reordered past later code. This is
//! the one place in the crate that needs `unsafe`.
//!
//! The wipe covers the memory it is called on. It does not reach copies the
//! compiler made in registers or on the stack, and it cannot reach copies
//! that were swapped out or spilled elsewhere. Treat it as defence in depth.

#![allow(unsafe_code)]

use core::ptr;
use core::sync::atomic::{compiler_fence, Ordering};

/// Types that can overwrite themselves with zeros.
pub(crate) trait Zeroize {
    /// Overwrites the value with zeros in a way the compiler keeps.
    fn zeroize(&mut self);
}

impl Zeroize for u64 {
    #[inline]
    fn zeroize(&mut self) {
        // SAFETY: the pointer comes from a valid exclusive reference.
        unsafe { ptr::write_volatile(self, 0) };
        compiler_fence(Ordering::SeqCst);
    }
}

impl Zeroize for u8 {
    #[inline]
    fn zeroize(&mut self) {
        // SAFETY: the pointer comes from a valid exclusive reference.
        unsafe { ptr::write_volatile(self, 0) };
        compiler_fence(Ordering::SeqCst);
    }
}

impl<T: Zeroize, const N: usize> Zeroize for [T; N] {
    #[inline]
    fn zeroize(&mut self) {
        for x in self.iter_mut() {
            x.zeroize();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wipes() {
        let mut a = [0xffu8; 48];
        a.zeroize();
        assert_eq!(a, [0u8; 48]);
        let mut w = [u64::MAX; 6];
        w.zeroize();
        assert_eq!(w, [0u64; 6]);
    }
}

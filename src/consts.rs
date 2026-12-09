//! Constants parsed from hexadecimal at compile time.

/// Parses a big-endian hexadecimal string into `N` little-endian limbs. A
/// bad digit or a value that does not fit fails the build.
pub(crate) const fn hex_limbs<const N: usize>(s: &str) -> [u64; N] {
    let b = s.as_bytes();
    let mut out = [0u64; N];
    let mut i = 0;
    while i < b.len() {
        let c = b[b.len() - 1 - i];
        let v = match c {
            b'0'..=b'9' => (c - b'0') as u64,
            b'a'..=b'f' => (c - b'a') as u64 + 10,
            _ => panic!("secp384k1: bad hex constant"),
        };
        if v != 0 {
            assert!(i / 16 < N, "secp384k1: hex constant too large");
            out[i / 16] |= v << ((i % 16) * 4);
        }
        i += 1;
    }
    out
}

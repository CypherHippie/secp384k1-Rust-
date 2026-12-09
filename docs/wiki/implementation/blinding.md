---
title: Scalar blinding and randomized projective coordinates
type: implementation
updated: 2026-12-07
sources: [src/ct.rs, src/schnorr.rs, src/tests/schnorr.rs]
---

# Scalar blinding and randomized projective coordinates

`PrivateKey::sign_blinded` runs the nonce multiplication under two
countermeasures against power, EM and fault analysis. Both come from
libsecp256k1. The [constant-time path](constant-time.md) is unchanged
underneath; this adds randomness on top of it.

**Scalar blinding.** A `Blinding` context holds a random scalar `b` and the
point `-b*G`. To compute `k*G` the code starts its accumulator at `-b*G` and
runs the usual 96 masked table additions over `k + b mod n`. The sum is
`(k + b)*G - b*G = k*G`. The scalar the table sees is uniform whatever `k` is,
and unblinding costs one extra addition. `Blinding::new` takes 48 bytes of
entropy. `Blinding::reblind` derives a fresh `b` from new entropy and the old
`b`, and computes the new `b*G` under the old blinding, so no unblinded
multiplication runs after construction. The one in `new` is on a random `b`
that is independent of every key.

**Randomized projective coordinates.** The accumulator starts as
`(x*z : y*z : z)` for a nonzero field element `z`, so every intermediate value
is scaled by a power of `z`. The complete formulas are homogeneous, so the
affine result is unchanged. `sign_blinded` derives `z` from caller entropy and
the nonce with SHA-384, so it stays unpredictable to an observer even when the
caller's entropy is weak. A zero `z` is replaced by one.

## What it does and doesn't cover

The signature is byte-identical to `sign` for the same message and `aux`, and
`sign_blinded_verified` adds a verification pass. `sign`, `from_bytes` and the
scalar arithmetic that forms `s = nonce + e*d` are not blinded. A context is
secret, wiped on drop, and not `Clone`. Nothing here has been checked against
a real power or EM trace, so it is a standard countermeasure, not a measured
one.

## How it's known

Tested: the blinded multiplication equals the plain one for random and edge
scalars (0, 1, 2, n-1), across four reblindings and with a zero randomizer;
signatures from `sign_blinded` equal those from `sign` and verify
(`blinded_signing_matches_plain`). The blinded path shows no memcheck reports
and no timing signal (see [constant-time testing](../verification/constant-time-testing.md)).
Measured on a shared two-core VM: `schnorr_sign` 46.13 us/op, `schnorr_sign_blinded`
43.95 us/op, so the cost is below the noise of that machine.

---
title: Batch verification and Pippenger multiplication
type: implementation
updated: 2026-12-07
sources: [src/msm.rs, src/schnorr.rs, src/tests/msm.rs, src/tests/schnorr.rs, benches/bench.rs]
---

# Batch verification and Pippenger multiplication

Both run in variable time and see only public data.

## Multi-scalar multiplication

`multi_scalar_mult(scalars, points)` computes a sum of scalar multiples by
Pippenger's bucket method. Each pair is first split with the endomorphism
into two pairs with scalars below 2^192 (the same split
[point multiplication](point-multiplication.md) uses). The scalars are cut
into signed `c`-bit digits, each digit position fills `2^(c-1)` buckets with
mixed additions, the buckets are summed by running sums, and the positions are
combined with `c` doublings each. Up to six pairs use the plain sum of
multiplications instead.

The window table in `window_bits` was set from timings of every width on 2 to
1024 pairs (`MSM_TUNE=1 cargo bench -- msm_c`). The machine was a shared
two-core VM and the timings were noisy, so the boundaries are approximate.

## Batch Schnorr verification

`verify_batch` checks `(sum a_i s_i)*G - sum a_i R_i - sum (a_i e_i) P_i = 0`
with one multi-scalar multiplication. `a_0 = 1`, and the other `a_i` are
128-bit values hashed from the whole batch (keys, signatures, length-prefixed
messages), so an invalid signature passes with probability about 2^-128 over
the hash. `R_i` is the point with x-coordinate `r_i` and even y, as in single
verification. Malformed `r`, `s` or an `r` that is not an x-coordinate make it
return false. `find_invalid` returns the bad indices, using the batch check
first. Batches below eight signatures are checked one by one, because the
batch equation is slower there.

## How it's known

Tested: the multiplication against the big-integer oracle at every window
from 1 to 9 and at default sizes, with zero scalars, infinity points,
repeated points, `P` and `-P`, `n-1` and equal scalars (`msm_*` tests). Batch
verification accepts valid batches of 0 to 33, repeated entries, and rejects
six kinds of damage at every position of a batch of 12, swapped signatures,
and two errors that cancel if the coefficients were equal; it agrees with
single verification on random batches. The core batch path is also run below
the eight-signature cutoff by the tests.

Measured on the same noisy two-core VM, `verify_batch` against single
verification: 32 signatures 2.31 ms against 3.14 ms, 128 signatures 7.15 ms
against 12.86 ms, 512 signatures 20.49 ms against 47.63 ms. Eight signatures
were a wash (0.88 ms against 0.80 ms). Pippenger against the plain sum for
128 pairs: 3.91 ms against 15.37 ms.

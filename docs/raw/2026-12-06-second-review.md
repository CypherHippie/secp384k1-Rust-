# Second implementation review, 2026-12-06

Report of one internal, report-only review pass over the Go changes made
after commit `3d09c8d`: the two-chain multiplication and reduction, both
safegcd inverses, the complete-addition signing path, the Schnorr scheme and
the formula changes in the group code. It was not an external audit.


No arithmetic or consensus-style bug found in the range. One misuse-reachable fail-open in `Verify`, a few stale comments, and a couple of test gaps. 

## Real bugs

**1. A zero-value `PublicKey` accepts every signature.**
- Where: `schnorr.go:191` (`Verify`), with the type exported at `schnorr.go:76`.
- Claim: `var pk PublicKey; pk.Verify(msg, sig)` returns true for any `sig` with r < p and s < n.
- Reachable: only by API misuse. `ParsePublicKey` and `NewPrivateKey` never produce such a key, so an attacker cannot trigger it against correct callers.
- Failing input: zero-value key, random 96 bytes with the top bit of each half cleared; 200 of 200 were accepted.
- Mechanism: the point (0,0) is off-curve and doubles to (0,0,0). The table and `globalZ` become zero, so R comes out as X = 0, Z = 0 without `Infinity` set. Then `r*Z^2 == X` is 0 == 0, and `InverseVar(0) = 0` gives y = 0, which is even.
- Severity: low to medium (hardening). The failure direction is "everything verifies".
- Smallest fix: have `Verify` reject when `R.Z` is zero, or reject a key whose point is not on the curve. That is one comparison, not a new mechanism.

No other bugs found in field.go, modinv.go, ct.go, schnorr.go, group.go, ecmult.go or the lookup files.

## Doc and comment inaccuracies

- `group.go:103-104`: `Double` says "two multiplications and five squarings". After the change it is 3M + 4S (X·B, Y·Z, t·E; A, B, C, F).
- `group.go:142-143`: `AddAffine` says "seven multiplications and four squarings". After Z3 = 2·Z1·H it is 8M + 3S.
- `schnorr_test.go:215-216`: the comment says "Only s + n can be built here", but the test sets s = n and r = p. No test feeds a non-canonical value congruent to a valid one (r + p or s + n). The code rejects them (I checked `SetBytes` and ran the mutations), but the comment overstates the coverage.
- `modinv_test.go:65`: the failure message says "scalar InverseVar and Inverse disagree", but the comparison is InverseVar against `inverseFermat`.
- `schnorr.go:42` (`tagPrefix`): the 96-byte prefix does not fill a SHA-384 block (128 bytes). This is not a correctness issue; it only means BIP340's precomputed-midstate property does not carry over, if any doc claims it.
- `group.go:86`: `Affine()` is now variable-time through `InverseVar`, and its comment does not say so. All current callers are on public or already-variable-time paths (`ScalarBaseMult` is documented as not constant time, `scalarBaseMultCT` does its own conversion with `Inverse`).

## Simplification suggestions

- `fieldSqr` (`field.go:205-294`) duplicates `sqr6` line for line, about 90 lines. That is acceptable if the benchmark gain is real, but nothing pins the two together. `Scalar.Square` is the only user of `sqr6`, so a cheap cross-test `fieldSqr(a) == reduce(sqr6(a))` would do it; my stress test did this indirectly through math/big.
- `Add` (`field.go:423-429`) inlines `foldCarry`; same remark, and fine as it stands.

## Checked and fine

**field.go**
- `mul6`: the running sum T ≤ 2^384−1 plus a row ≤ (2^64−1)(2^384−1) is at most 2^64(2^384−1) < 2^448. The total is exactly seven words, so `h5 + c + d` equals the true seventh word and cannot wrap. This holds for arbitrary operands, so the scalar.go use is fine.
- `sqr6` / `fieldSqr`: the partial cross sum after row k is below 2^(64(k+7)), so each top word (`u7`..`u10`) is exact. The doubled sum is below a² < 2^768, so `u11` and the final diagonal chain lose no carry.
- `reduce`: each high word is ≤ fieldC−1 < 2^28, so c ≤ 2^28+1 and c·fieldC < 2^57. If the fold wraps, the residue is below c·fieldC, so the last `+= fieldC` cannot carry. This holds for any 768-bit input, and the single final fold always suffices. The same argument covers `Add` and `MulInt` (c < k).

**modinv.go**
- Compared from memory, line by line, with libsecp256k1's modinv64: the variable-time driver against the current one, and the constant-time driver against the pre-half-delta version with eta = −1 and 12×62 for 256 bits. I did not have the libsecp256k1 source open. The inner loops, `updateDE`, `updateFG`, `normalize62`, the limb-drop condition, the g = 0 test and the sign taken from `f[n-1]` all match.
- `addMul` / `shr62`: the signed-high correction and the arithmetic shift are right.
- Headroom in `updateDE`: |u|+|v| ≤ 2^62 and md is in (−2^63, 2^62]. Each step is at most 2^124 + 2^125 plus carry, below 2^127. The top limb is 12 bits plus sign.
- Zero input: d stays 0, f stays the modulus, and the result is 0 in both drivers.
- Theorem 11.2 as applied: f is the odd modulus, delta starts at 1 (eta = −1), and the hypothesis f² + 4g² ≤ 5·2^(2d) holds with d = 384 because g < f < 2^384. floor((49·384+57)/17) = 1110 ≤ 1116.
- `Scalar.Inverse` skips normalization, which is fine because scalars are always reduced. `FieldVal.Inverse` normalizes first.

**ct.go**
- `addMixedComplete` matches RCB algorithm 8 step for step (26 steps, b3 = 21). `MulInt(…, 21)` is far inside its bound.
- Digit 0: the lookup returns (0,0), the sum is computed and masked away; the operation sequence is the same as for any other digit.
- The start (0:1:0) and the final `Inverse(0) = 0` are right.
- The complete formula is valid here because the group order is odd.

**schnorr.go**
- Matches BIP340 line by line: range check on d, negation of both d and the stored Y (Y is normalized before the parity test), t = d ⊕ H_aux, nonce = H(t ‖ P ‖ m) mod n, failure on zero, nonce negation, e = H(R ‖ P ‖ m) mod n, s = k + e·d.
- Verify: r < p, s < n, pk < p, lift to even y, R = s·G − e·P, reject infinity, x match, even y.
- No second encoding exists: r and s are checked for canonical range, and −s or p−r fail the equation.
- `before == s.n` in `SetBytes` only differs for a hash output ≥ n (about 2^−191), so it is not a timing concern.

**group.go / ecmult.go**
- `Double` reads everything from `a` before writing `p.Z`, and reads nothing from `a` after that.
- `addAffineZR` writes through locals, and zr = 2H is consistent with Z3 = 2·Z1·H.
- The `streams[n]` indexing is equivalent to the old slice version.

## Verified by execution

- `go vet ./...`, `go test ./...`, `GOEXPERIMENT=simd go vet ./...` and `GOEXPERIMENT=simd go test ./...` all pass.
- **mul6, sqr6, fieldSqr, reduce, Mul, Add, Sub against math/big:**
  - 2M structured operand pairs (all-ones, zeros, single bit, complement of a single bit, runs, small, random).
  - Exhaustive 3^12 over limbs in {0, 1, 2^64−1} for both operands.
  - `reduce` on 3^12 exhaustive plus 4M arbitrary 768-bit inputs, 2M of them aimed at the double-wrap.
  - Aliased calls included; outputs checked to be below 2^384.
- **`Scalar.Mul` / `Square`:** 2M structured pairs, including unreduced operands.
- **Inverses (`Inverse`, `InverseVar`, `inverseFermat`), field and scalar, against math/big:**
  - 0..299, 2^k ± 3 for every k, 2^384 − 2^k, values in [p, 2^384), negations, (m+v)/2.
  - 200k structured random values.
  - Canonical output and aliasing checked.
- **Constant-time driver:** d/e limb ranges and f/g top limbs asserted after every batch on about 150k inputs per modulus; no violation.
- **Divstep count:** exact big-int counter cross-checked against the batch at which g reaches 0.
  - Over random, structured, hill-climbed and edge inputs (0..10^5, m − i, 2^k ± 50, m/d): maximum 849 for p and 851 for n.
  - That is 14 of 18 batches, against a bound of 1110 and a budget of 1116.
  - My search is not strong enough to approach the worst case; the guarantee rests on the theorem.
- **Complete addition:** 3000 cases against the Jacobian code and the oracle: identity + Q (including a non-unit Y for the identity), P + P, P + (−P), and random projective scalings. `scalarBaseMultCT` checked against `ScalarBaseMult` and the oracle.
- **Aliasing:** `Double` and `addAffineZR` aliased against non-aliased, the zr ratio, and `DoubleScalarMult` against the oracle, 2000 cases.
- **Schnorr:** 300 signatures verified independently with the big-int oracle.
  - Mutations all rejected: s + n and r + p when they fit, n − s, p − r, zero, n − 1, p − 1, 2^384 − 1.
  - Keys 1, 2 and n − 1 work; n, n + 1 and 2^384 − 1 are rejected; public key x + p is rejected.
- **Branches:** arm64 assembly from `-gcflags=-S`, generic and simd builds, scanned for conditional branches in the constant-time path (`divsteps62`, `modInv`, `updateDE`, `updateFG`, `normalize62`, `addMixedComplete`, `scalarBaseMultCT`, `baseLookup`, `Normalize`, `IsZero`, `Bytes`, `MulInt`, `condNegate`, `fieldSelect`, `Negate`, `reduceWide`, `reduceOnce`, `Sign`, `NewPrivateKey`).
  - The only ones are loop counters, stack checks, the public `n` bound in `updateFG`, the aux-nil select, the key-validity check and the zero-nonce panic.
  - No data-dependent branch or index.
  - This covers this compiler and architecture only; there were no timing measurements.

## Verified by reading only

- The carry-bound derivations above.
- The libsecp256k1 correspondence (from memory, as noted).
- The Theorem 11.2 hypotheses.
- The RCB step list.
- The BIP340 line-by-line comparison.
- The comment and doc counts.

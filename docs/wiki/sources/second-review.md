---
title: "Source: second implementation review"
type: source
updated: 2026-12-06
sources: [docs/raw/2026-12-06-second-review.md]
---

# Source: second implementation review

A single internal, adversarial review pass over the code and the diff on
2026-12-06. It was not an external audit. The full report is in
`docs/raw/2026-12-06-second-review.md`. The
[first review](implementation-review.md) covered the code before these
changes.

## Scope

Everything in the Go package that changed after the first review's commit:
the [two-chain multiplication, squaring and reduction](../implementation/field-arithmetic.md),
both [safegcd inverses](../implementation/inversion.md), the
[complete-addition signing path](../implementation/constant-time.md), the
[Schnorr scheme](../implementation/schnorr.md), and the changed doubling and
mixed-addition formulas in
[point multiplication](../implementation/point-multiplication.md). It did
not cover the Lean project, `verify.gp` or the docs.

## Result

No arithmetic bug. One real finding, reachable only by misusing the API,
and a handful of stale comments.

## Findings and what was done

| Finding | Action |
|---|---|
| A zero-value `PublicKey` accepted every signature. Its point `(0, 0)` is off the curve and drives every coordinate of `R` to zero, which passed the x and parity checks. `ParsePublicKey` and `NewPrivateKey` never produce such a key | `Verify` now rejects `R` with `Z = 0`. `TestSchnorrZeroKey` covers it |
| Comments on `Double` and `AddAffine` still gave the old operation counts | corrected to 3M + 4S and 8M + 3S |
| `Affine` didn't say its inversion is variable time | documented |
| A test comment claimed coverage of `s + n` that the test didn't have | comment rewritten. Such encodings only fit in 48 bytes for `r` below 2²⁸ or `s` below 2¹⁹³, so only the boundary values `r = p`, `s = n` can be tested. The reviewer ran those mutations where they fit and all were rejected |
| A test failure message named the wrong pair of inverses | corrected |
| `fieldSqr` repeats the body of `sqr6` and nothing pinned the two together | `TestFieldSqrMatchesSqr6` added |

## What it checked

**By hand.** The carry bounds of the two-chain product, squaring and
reduction, for arbitrary operands, since the scalar code shares them. The
safegcd port against libsecp256k1's structure, from memory and not with the
source open. The hypotheses of Bernstein-Yang Theorem 11.2 as applied:
`f` is the odd modulus, `delta` starts at 1, and 1,110 divsteps suffice for
384 bits against the 1,116 the code runs. The complete addition formula
against the paper's 26 steps. The Schnorr algorithms against BIP340 line by
line, including that no second encoding of a signature is accepted.

**By execution.** Several million structured inputs through `mul6`, `sqr6`,
`fieldSqr`, `reduce` and `Scalar.Mul` against `math/big`, including every
combination of limbs in `{0, 1, 2⁶⁴ − 1}`. All three inverses on edge
values and 200,000 structured values. Range assertions inside the
constant-time inverse after every batch. 3,000 complete-addition cases and
300 signatures against the oracle.

**The divstep count.** Over random, structured and hill-climbed inputs the
most divsteps any input needed was 851, which is 14 of the 18 batches. The
report notes its search can't approach the worst case, so the guarantee
rests on the theorem and not on this number.

**Branches.** The pass compiled both builds with `-gcflags=-S` and
scanned the arm64 assembly of every function on the signing path. The only
conditional branches are loop counters, stack checks, the public limb count
in `updateFG`, the nil check on `aux`, the key-range check and the
zero-nonce panic. None depends on secret data, and no memory access is
indexed by it. That is one compiler on one architecture, with no timing
measurements.

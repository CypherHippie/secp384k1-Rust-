---
title: "Source: first implementation review"
type: source
updated: 2026-12-05
sources: [docs/raw/2026-12-05-implementation-review.md]
---

# Source: first implementation review

A single internal, adversarial review pass over the code and the README on
2026-12-05. It was not an external audit. The condensed report
is in `docs/raw/2026-12-05-implementation-review.md`.

## Scope and limits

It reviewed commit `3494104`, when the Go package targeted the
[smallest-c curve](../curves/smallest-c.md). It did not see the later move
to the [main curve](../curves/secp384k1.md). So its findings about the group
formulas and multiplication logic, which didn't change, still apply, while
the [scalar reduction](../implementation/scalar-arithmetic.md) it checked
has since gained a limb and a round.

## Result

No correctness bug. The pass derived the carry bounds and ran
about 2 million structured inputs and 8,856 multiplication edge cases
against `math/big` without a mismatch.

## Findings and what was done

| Finding | Action |
|---|---|
| The reciprocal-based split bound is provable at 2¹⁹², not just tested | argument added to `splitLambda`, test tightened to 192 bits ([GLV](../concepts/glv-endomorphism.md)) |
| `k384 verify` didn't pin the newer curves | verifier extended, now 26 checks |
| "any n > p overshoots 2³⁸⁴" is generic, not a theorem | reworded ([Lean-certified curve](../curves/lean-certified.md)) |
| The `√n` bound on split halves is below 2¹⁹² only when n fits 384 bits | reworded |
| `MulInt`'s documented limit was loose | comment corrected for the new constant |
| The group-order argument needs only Hasse | noted ([CM orders](../concepts/cm-order-computation.md)) |
| Table construction assumes the point is on the curve | documented on `DoubleScalarMult` |

It also confirmed the proof that the
[twist cofactor is at least 3](../concepts/twist-security.md) and every
data-backed number in the README of that commit.

## Suggestions not taken

Computing each `b`'s order once per prime in the search loop, which only
matters when two of the six orders are prime. And shrinking the wNAF buffer,
which is sized for the no-endomorphism benchmark path.

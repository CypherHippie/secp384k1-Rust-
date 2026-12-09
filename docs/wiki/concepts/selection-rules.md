---
title: Selection rules
type: concept
updated: 2026-12-05
sources: [docs/raw/data, reference-go/cmd/k384/main.go, docs/raw/2026-12-04-k384-writeup.md]
---

# Selection rules

A curve nobody can accuse of being cooked needs a rule simple enough that
anyone can re-run it and land on the same parameters. This page lists the
rules the project considered and the first hit of each.

All of them scan `p = 2³⁸⁴ − c` upward in `c` and share these requirements:
`p` is prime, `p ≡ 1 (mod 3)` so the curve is ordinary and has the
[endomorphism](glv-endomorphism.md), and the group order `n` is a 384-bit
prime, so the cofactor is one and scalars fit in 48 bytes.

| Rule | Extra requirements | First c | Curve |
|---|---|---:|---|
| Twist-optimal, b = 7 | `p ≡ 3 (mod 4)`, `b = 7`, twist = 3 × prime | 225,114,369 | [secp384k1](../curves/secp384k1.md) |
| Original | `p ≡ 3 (mod 4)`, `b = 7`, twist = prime × (at most 9) | 464,289 | [smallest-c](../curves/smallest-c.md) |
| Twist-optimal, any b | `p ≡ 3 (mod 4)`, smallest `b`, twist = 3 × prime | 3,474,933 | [b = 11](../curves/twist-optimal-b11.md) |
| Twist-optimal, b = 7, any p mod 4 | `b = 7`, twist = 3 × prime | 42,367,239 | not adopted |
| No twist requirement, b = 7 | `p ≡ 3 (mod 4)`, `b = 7` | 170,937 | not adopted |

The first row is the main curve. Its rule differs from the original in one
place: "at most 9" becomes "exactly 3", and 3 isn't a choice, it's the
[floor](twist-security.md). That removes the only tunable number.

`c = 42,367,239` has `p ≡ 1 (mod 4)`. Square roots there need Tonelli-Shanks
instead of one exponentiation, the same trade secp224k1 made, and x-only
keys get clumsier. `c = 170,937` has twist cofactor 507, and `c = 308,133`
has twist 3 times a composite.

## Things that don't distinguish candidates

GLV. Every curve in the table has it, and the split quality is the same for
all of them. See [the GLV page](glv-endomorphism.md).

The size of `c`, within reason. Any `c` below 2³² folds with a single-word
multiply. See [field arithmetic](../implementation/field-arithmetic.md).

## Other prime shapes

SECG's own Koblitz primes are `2ᵏ − 2³² − c`. On a 64-bit machine the `2³²`
term buys nothing over a plain `2³⁸⁴ − c`, so the project doesn't use it. The
first hit of [SECG's apparent rule](secg-selection-rule.md) at 384 bits is
recorded on that page.

The [Lean-certified curve](../curves/lean-certified.md) uses
`2³⁸⁴ − 2¹⁹² − c` for a reason specific to its proof.

## How far the scans went

Every odd `c` up to 10⁸, and every `c` with `p ≡ 3 (mod 4)` from 10⁸ to 10⁹.
The output is in `docs/raw/data` and summarized on the
[search data](../sources/search-data.md) page.

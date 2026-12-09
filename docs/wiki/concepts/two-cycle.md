---
title: 2-cycle partner curves
type: concept
updated: 2026-12-05
sources: [reference-go/cmd/k384/main.go]
---

# 2-cycle partner curves

secp256k1 has a partner, usually called secq256k1: a curve over the field of
size `n` that has exactly `p` points. The two form a cycle, where each
curve's scalar field is the other's base field. That's what lets a proof
system do arithmetic about one curve natively inside the other.

Every candidate here has such a partner, and it has the same shape. If
`y² = x³ + b` over F_p has prime order `n`, then `n` is itself a prime
congruent to 1 modulo 3, and among the six orders of the curves
`y² = x³ + b'` over F_n one is `p`. This follows from the
[CM structure](cm-order-computation.md). Let `π` be the Frobenius element of
norm `p` in the Eisenstein integers, so `n` is the norm of `π − 1`. Then
`π' = 1 − π` has norm `n`, and the curve over F_n whose Frobenius is `π'` has
order equal to the norm of `π' − 1 = −π`, which is `p`.

`k384 params` finds the smallest such `b'` by running the order computation
over F_n:

| Curve | Partner over F_n |
|---|---|
| [secp384k1](../curves/secp384k1.md) | `y² = x³ + 5` |
| [smallest-c](../curves/smallest-c.md) | `y² = x³ + 2` |
| [twist-optimal, b = 11](../curves/twist-optimal-b11.md) | `y² = x³ + 10` |
| secp256k1, as a check | `y² = x³ + 7` |

The secp256k1 row matches the known secq256k1. Nothing in the repo
implements a partner curve. The field F_n has no pseudo-Mersenne shape, so
arithmetic there would use the
[complement-based reduction](../implementation/scalar-arithmetic.md) that
scalars already use.

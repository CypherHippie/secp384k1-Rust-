---
title: Group orders from complex multiplication
type: concept
updated: 2026-12-06
sources: [reference-go/curvesearch/curvesearch.go, reference-go/curvesearch/curvesearch_test.go]
---

# Group orders from complex multiplication

The original search called PARI/GP's `ellcard` on each candidate. (The
write-up describes that as an SEA point count. For a `j = 0` curve PARI
takes the CM shortcut itself, as we found when `ellsea` returned in under a
millisecond, so no SEA ran there either.) The search in this repo never
counts points. It reads the
possible group orders off the prime, which is exact and cheap enough to scan
a billion candidates.

## The fact

Every curve `y² = x³ + b` has complex multiplication by the Eisenstein
integers `Z[ω]`, where `ω` is a primitive cube root of unity. For a prime
`p ≡ 1 (mod 3)`, `p` splits there, and it can be written as

```text
p = x² + 3y²
```

with `x` and `y` unique up to sign. The Frobenius endomorphism of the curve
is one of the six associates of `x + y√−3`, so its trace is one of

```text
±2x,   ±(x + 3y),   ±(x − 3y)
```

and the group order is `p + 1 − t` for one of those six `t`. Each nonzero
`b` lands on one of the six orders, and each order is hit by one sixth of the
`b` values. Those six classes are the sextic twists of the curve.

## How the code uses it

`Cornacchia3` in `curvesearch/curvesearch.go` finds `x` and `y`: one modular
square root of −3, then Euclid's algorithm on `(p, root)` until the remainder
drops below `√p`. `SixOrders` turns that into the six candidate orders.

For a specific `b`, `Curve.Order` picks out the right one by multiplying
points of small `x` by each candidate and keeping the candidates that give
the identity. Two candidates differ by at most `4√p`, so both can kill a
point only if the point's order is that small, and a second point settles it.

The search (`k384 search`) does the cheap part first. For each prime `p` it
tests the six orders for primality, and only for a prime order does it go
looking for the smallest `b` that has it.

## Why the group order is certain

For a candidate curve with claimed order `n`: `n` is one of the six orders,
`n` is prime, and `n·G` is the identity for a finite `G`. The six orders lie
within `4√p` of each other, which is far less than `n`, so only one of them
can be a multiple of `n`. The group order is a multiple of `n` (it contains
a point of that order), hence it is `n`. Hasse's bound alone would give the
same conclusion. The CM orders add a consistency check on top.

The primality of `p` and `n` themselves is probabilistic in the Go tooling
(Baillie-PSW plus Miller-Rabin). Only the
[Lean-certified curve](../curves/lean-certified.md) has primality
certificates.

## Checks on the method

`TestSixOrdersCoverEveryTwist` counts points by brute force on three small
fields and confirms that every `b` gives one of the six orders and that all
six occur. `TestSecp256k1` runs the whole derivation on secp256k1's prime and
gets its published `n`, `β` and `λ`, none of which appear in the package.

The same decomposition explains the [twist floor](twist-security.md) and
gives each curve its [2-cycle partner](two-cycle.md).

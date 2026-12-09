---
title: Twist security and the cofactor floor of 3
type: concept
updated: 2026-12-05
sources: [docs/raw/data/p384-c-upto-1e8.tsv, docs/raw/2026-12-05-implementation-review.md]
---

# Twist security and the cofactor floor of 3

## Why the twist matters

The quadratic twist of `y² = x³ + b` is the curve that picks up exactly the
`x` values the original curve misses. A protocol that takes an x-coordinate
from a peer and never checks that it lifts to a point on the right curve may
end up doing a secret scalar multiplication on the twist. If the twist's
order has small factors, the peer can learn the secret modulo each of them.

A BIP340-style verifier already checks that the x-coordinate lifts, so
signatures aren't affected. Single-coordinate ECDH is where this bites. A
twist whose order is a small cofactor times a large prime leaves the attacker
almost nothing.

## The floor

For these curves the twist can't have prime order. The best possible is 3
times a prime.

Take a prime-order curve with trace `t`, so `n = p + 1 − t`, and its
quadratic twist has `n' = p + 1 + t` points. From the
[CM decomposition](cm-order-computation.md) `p = x² + 3y²`, we get
`p ≡ x² ≡ 1 (mod 3)`, so `x` isn't divisible by 3. Each of the six possible
traces is congruent to `±x` or `±2x` modulo 3, so `t² ≡ 1`. Then

```text
n·n' = (p + 1)² − t² ≡ 4 − 1 ≡ 0 (mod 3)
```

So 3 divides `n` or `n'`, and it can't be the prime `n`.

The first review checked this argument
([review summary](../sources/implementation-review.md)). The scan data agrees
with it: across the 4,278 prime-order curves with `c` up to 10⁸, no twist
order is free of small factors, and 3 is the smallest small-factor part seen
(404 times).

## How rare the optimum is

Getting a twist of exactly 3 times a prime is much rarer than getting a prime
group order. Of the 2,125 curves in that scan with a 384-bit prime order,
14 have a twist of 3 times a prime. In the second scan
(`p ≡ 3 (mod 4)`, `c` from 10⁸ to 10⁹) there are 65.

## Where each candidate stands

| Curve | Twist order |
|---|---|
| [secp384k1](../curves/secp384k1.md) | 3 × P383 |
| [twist-optimal, b = 11](../curves/twist-optimal-b11.md) | 3 × P383 |
| [smallest-c](../curves/smallest-c.md) | 9 × P381 |
| [Lean-certified](../curves/lean-certified.md) | 160,329 × P367 |
| secp256k1, for comparison | 3² · 13² · 3319 · 22639 × P220 |

The secp256k1 row comes from `go run ./cmd/k384 params -k 256 -m 32 -c 977`.
Going from a cofactor of 9 to 3 is worth about one bit, so the practical gap
between the first three rows is nil. The point of insisting on 3 is that it
makes the [selection rule](selection-rules.md) free of a cutoff.

## A note on the data columns

In the search output, the twist order is split into the product of its prime
factors below 2¹⁶ and whatever is left, and the tool reports whether the
rest is prime. "Twist = 3 × prime" in the tables means small part 3 and a
prime rest.

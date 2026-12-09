---
title: The GLV endomorphism
type: concept
updated: 2026-12-06
sources: [reference-go/ecmult.go, reference-go/curvesearch/curvesearch.go, lean/K384/TwistOptimalB7.lean, docs/raw/2026-12-05-implementation-review.md]
---

# The GLV endomorphism

## What it is

When `p ≡ 1 (mod 3)` there's a primitive cube root of unity `β` modulo `p`.
On `y² = x³ + b` the map

```text
φ(x, y) = (β·x, y)
```

sends points to points, because `(βx)³ = x³`. It's a group endomorphism, and
on a group of prime order `n` it has to act as multiplication by some scalar
`λ`, which turns out to be a primitive cube root of unity modulo `n`. So one
field multiplication computes `λ·P`.

Gallant, Lambert and Vanstone's trick is to write any scalar as
`k = k₁ + k₂·λ (mod n)` with `k₁` and `k₂` about half the bit length of `k`.
Then `k·P = k₁·P + k₂·φ(P)`, and the two half-length products share their
doublings. For a 384-bit curve that's about 192 doublings instead of 384.

## Does every candidate have it?

Yes. The endomorphism exists for every `p ≡ 1 (mod 3)`, which all candidates
satisfy by construction, since a prime `p ≡ 2 (mod 3)` makes the curve
supersingular. And the split is equally good for all of them: the lattice
below always has determinant `n` and a basis of length about `√n`, so the
halves are at most `√n`, which is below 2¹⁹² whenever `n` fits in 384 bits.
That's why GLV plays no part in the
[selection rules](selection-rules.md).

## The split

The pairs `(u, v)` with `u + λ·v ≡ 0 (mod n)` form a lattice. `DeriveGLV` in
`curvesearch` finds a reduced basis `A`, `B` by running extended Euclid on
`(n, λ)` and taking the remainders around `√n`. For the
[main curve](../curves/secp384k1.md):

```text
A = (4426931732782146525873756167996138179436508151861783272776,
    -2756817100539413827891894226366311444892308428587373936637)
B = (2756817100539413827891894226366311444892308428587373936637,
     7183748833321560353765650394362449624328816580449157209413)
```

with `A_x·B_y − A_y·B_x = n`. For a scalar `k`, let `u = round(k·B_y/n)` and
`v = round(−k·A_y/n)`, and set

```text
(k₁, k₂) = (k, 0) − u·A − v·B
```

Each rounding is off by at most one half, so
`|kᵢ| ≤ (|Aᵢ| + |Bᵢ|)/2`, which is below 2¹⁹² in both coordinates.
`lean/K384/TwistOptimalB7.lean` proves that for every integer `k`
([Lean proofs](../verification/lean-proofs.md)).

## What the Go code does

Dividing by `n` on every multiplication would be slow, so `splitLambda` in
`ecmult.go` does what libsecp256k1 does: it precomputes

```text
g₁ = round(2⁵⁷⁶ · B_y / n),   g₂ = round(2⁵⁷⁶ · (−A_y) / n)
```

and gets `u` and `v` as the top bits of `k·g₁` and `k·g₂`, rounded. The shift
is 576 bits, where libsecp256k1 uses 384 for its 256-bit scalars. `g₁` comes
out at 385 bits, so the multipliers are stored in seven limbs.

The approximation moves `u` and `v` by at most `2⁻¹⁹³` before rounding. Since
`(|Aᵢ| + |Bᵢ|)/2` is at most `0.8·2¹⁹²` for this basis, the halves still stay
below 2¹⁹². The comment on `splitLambda` carries the argument, the
[first review](../sources/implementation-review.md) derived it
separately for the earlier prime, and `TestSplitLambda` asserts 192 bits over
20,000 scalars. It is also proven in Lean: `K384/SplitReciprocal.lean`
models the reciprocal computation with the same constants and shows both
halves stay below 2¹⁹² for every `0 ≤ k < n`
([Lean proofs](../verification/lean-proofs.md)).

## Conventions

`λ` is the smaller of the two primitive cube roots modulo `n`, and `β` is the
root modulo `p` that matches it on `G`. With that convention the derivation
reproduces libsecp256k1's own `λ` and `β` for secp256k1. The other valid pair
is `(β², λ²)`.

How the split is used is on the
[point multiplication](../implementation/point-multiplication.md) page, and
the measured gain is on the [benchmarks](../implementation/benchmarks.md)
page.

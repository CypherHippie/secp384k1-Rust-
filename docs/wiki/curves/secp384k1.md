---
title: secp384k1 (main curve)
type: curve
updated: 2026-12-05
sources: [reference-go/cmd/k384/main.go, lean/K384/Main.lean, verify.gp, docs/raw/data]
---

# secp384k1 (main curve)

`y² = x³ + 7` over `p = 2³⁸⁴ − 225,114,369`. This is the curve the Go package
implements and the one the project means by secp384k1.

## Parameters

The block below is the output of `go run ./cmd/k384 params -c 225114369 -b 7`.
`beta` is a field element modulo `p`, `lambda` is a scalar modulo `n`, and
`A`, `B` are the reduced basis of the GLV lattice.

```text
p       = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff29506ff
p mod 4 = 3, p mod 3 = 1
b       = 7
n       = 0xfffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71 (384 bits, n<p: true)
2^k - n = 193 bits
Gx      = 0x1
Gy      = 0x74ca6fba6612e219b7e2e1100ca93b9ca808c90a692df81d671c842fceeaed9422614bee9aece32569bd9f8e6eef0065
twist   = 3 * (383-bit remainder, prime: true)
embedding degree > 100000: true
beta    = 0x7096eccefa2057c85292100cf31e330d82ba2e5a7fa3ed0d44a178f27282f01b4b1ac1a17616e57647a1cf30efa78cfc
lambda  = 0x1ed8c9e3ee45b84875020eea10bab47a8688231ff136628392fcfbfe630b58519d3a4d5bd879c1d4c5c7f45bb95b0608
A       = (4426931732782146525873756167996138179436508151861783272776, -2756817100539413827891894226366311444892308428587373936637)
B       = (2756817100539413827891894226366311444892308428587373936637, 7183748833321560353765650394362449624328816580449157209413)
split halves are below 2^192 in magnitude
cycle partner: y^2 = x^3 + 5 over F_n has p points
```

## Why this one

It's the first hit of this rule: scan `p = 2³⁸⁴ − c` upward in `c`, and stop
when `p` is prime with `p ≡ 7 (mod 12)`, the curve `y² = x³ + 7` has a 384-bit
prime order, and the quadratic twist has order 3 times a prime. See
[selection rules](../concepts/selection-rules.md). The scan that found it
covered every `c` up to 10⁸ and every `c` with `p ≡ 3 (mod 4)` up to 10⁹
([search data](../sources/search-data.md)).

What it has going for it: Bitcoin's exact equation, a generator at `x = 1`,
square roots by one exponentiation, the best possible
[twist](../concepts/twist-security.md), and a rule with no tunable number in
it. The fold constant has 28 bits, which is nine more than the
[smallest-c curve](smallest-c.md) but still a single word, so
[field arithmetic](../implementation/field-arithmetic.md) costs the same.

One thing that's slightly less tidy than secp256k1: `2³⁸⁴ − n` has 193 bits,
one more than half the width. The
[scalar reduction](../implementation/scalar-arithmetic.md) constant takes
four limbs for that reason.

## Properties

| Property | Value | How it's known |
|---|---|---|
| p, n prime | yes | proven in Lean ([Lean proofs](../verification/lean-proofs.md)), and by PARI/GP's `isprime` |
| Group order | n, cofactor 1 | proven in Lean. Also [CM orders](../concepts/cm-order-computation.md) plus a point of order n, and a Hasse-interval check in `verify.gp` |
| p mod 4, p mod 3 | 3, 1 | arithmetic |
| Twist order | 3 × P383 | `k384 verify` and `verify.gp`. Lean proves the order is `3·m` but not that `m` is prime |
| Embedding degree | n − 1, the maximum | proven in Lean ([Lean proofs](../verification/lean-proofs.md)), checked by `k384 verify` and `verify.gp` |
| GLV split halves | below 2¹⁹² | proven in Lean, for exact rounding and for the reciprocal rounding the Go code uses |
| 2-cycle partner | `y² = x³ + 5` over F_n | `k384 params` ([2-cycles](../concepts/two-cycle.md)) |

The embedding degree is the order of `p` modulo `n`, so it divides `n − 1`.
Here it equals `n − 1`: `p` is a primitive root modulo `n`. Showing that
needed the factorization of `n − 1`, which GMP-ECM found after PARI/GP's
`factor` didn't. A pairing would map the curve into a field whose elements
take more than 2³⁹² bits to write down, so the MOV and Frey-Rück reductions
don't apply.

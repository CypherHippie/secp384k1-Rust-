---
title: How SECG seems to have picked its Koblitz primes
type: concept
updated: 2026-12-05
sources: [docs/raw/data/secg-k160-m32-upto-30000.tsv, docs/raw/data/secg-k192-m32-upto-30000.tsv, docs/raw/data/secg-k224-m32-upto-30000.tsv, docs/raw/data/secg-k256-m32-upto-30000.tsv, docs/raw/data/p384-m32-upto-1e6.tsv]
---

# How SECG seems to have picked its Koblitz primes

SEC 2 gives the parameters of secp160k1, secp192k1, secp224k1 and secp256k1
without saying how the primes were chosen. All four have the form
`p = 2ᵏ − 2³² − c`. Since the search tool can scan that family as easily as
any other, we checked one obvious guess.

## The guess

Scan `c` upward and stop at the first prime `p` for which some curve
`y² = x³ + b` has prime order.

## The result

| Curve | SECG's c | First c under the guess | Match |
|---|---:|---:|---|
| secp192k1 | 4,553 | 4,553 | yes |
| secp224k1 | 6,803 | 6,803 | yes |
| secp256k1 | 977 | 977 | yes |
| secp160k1 | 21,389 | 3,929 | no |

Three of four match exactly. For secp160k1 four smaller values of `c`
qualify (3,929, 16,919, 18,293 and 20,309), so either the rule was different
at that size or something else ruled those out. This is an observation from
the data, not a claim about SECG's intent.

Two more things show up in the same data. SECG didn't require `n < 2ᵏ`:
secp160k1 has a 161-bit order and secp224k1 a 225-bit one. And `b` isn't
always the smallest value with the right order: secp224k1 uses `b = 5`, while
`b = 2` gives the same order over that field.

## Applied at 384 bits

The first hit is `p = 2³⁸⁴ − 2³² − 9,971` with `b = 6`. It has
`p ≡ 1 (mod 4)`, and its twist order has small-factor part 345,567 with a
composite rest. The project doesn't adopt it. The `2³²` term was useful when
field elements were arrays of 32-bit words. On a 64-bit machine a plain
`2³⁸⁴ − c` folds at least as cheaply, and the
[main curve](../curves/secp384k1.md) is better on every other count. See
[selection rules](selection-rules.md).

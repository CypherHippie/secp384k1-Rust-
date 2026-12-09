---
title: "Source: search output"
type: source
updated: 2026-12-05
sources: [docs/raw/data, reference-go/cmd/k384/main.go]
---

# Source: search output

`docs/raw/data/` holds the output of `k384 search`, tab-separated, one row
per prime-order curve found. It was produced on 2026-12-05.

## Files

| File | Scan | Rows |
|---|---|---:|
| `p384-c-upto-1e8.tsv` | `p = 2³⁸⁴ − c`, every odd `c` up to 10⁸ | 4,278 |
| `p384-c-1e8-to-1e9-pmod4-3.tsv` | same family, `p ≡ 3 (mod 4)` only, `c` from 10⁸ to 10⁹ | 19,005 |
| `p384-m32-upto-1e6.tsv` | `p = 2³⁸⁴ − 2³² − c`, `c` up to 10⁶ | 41 |
| `secg-k{160,192,224,256}-m32-upto-30000.tsv` | `p = 2ᵏ − 2³² − c`, `c` up to 30,000 | 7, 6, 4, 5 |

## Columns

| Column | Meaning |
|---|---|
| `c` | the constant in the prime |
| `p%4` | `p mod 4` |
| `n<p` | whether the prime order is below `p`, which for these primes means it has `k` bits |
| `nbits` | bit length of the order |
| `bmin` | smallest positive `b` whose curve has this order |
| `b7` | whether `b = 7` has this order |
| `twist_h` | product of the twist order's prime factors below 2¹⁶ |
| `twist_rem_bits` | bit length of the rest of the twist order |
| `twist_rem_prime` | whether that rest is prime |
| `embed>2000` | whether the embedding degree exceeds 2,000 |

A prime `p` appears once for each of its six
[CM orders](../concepts/cm-order-computation.md) that is prime.

## What the data shows

In the first file, 2,125 of the 4,278 curves have a 384-bit order. Of those,
165 have a twist whose rest is prime, and 14 have a twist of exactly 3 times
a prime. The smallest value of `twist_h` anywhere is 3, seen 404 times,
matching the [floor](../concepts/twist-security.md). Every row passes the
embedding-degree check.

The first rows with `b7` true, `p%4` of 3 and a 384-bit order are
`c = 170,937`, `308,133` and `464,289`. Only the last has a prime twist rest.

In the second file, 65 curves have a 384-bit order and a twist of 3 times a
prime. The first with `b7` true is `c = 225,114,369`, the
[main curve](../curves/secp384k1.md). The next few are 280,709,265,
324,628,917 and 428,014,005.

The SECG files are discussed on the
[SECG selection rule](../concepts/secg-selection-rule.md) page, and the
rules these rows were filtered by on
[selection rules](../concepts/selection-rules.md).

## Reproducing

```sh
go run ./cmd/k384 search -to 100000000
go run ./cmd/k384 search -from 100000001 -to 1000000000 -pmod4 3
go run ./cmd/k384 search -k 256 -m 32 -to 30000
```

The first took about nine minutes and the second about twenty-five on a
16-core machine that was busy with other work. Both are deterministic.

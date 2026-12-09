---
title: Lean-certified curve (p = 2^384 - 2^192 - 7,036,553)
type: curve
updated: 2026-12-05
sources: [lean/K384/Parameters.lean, lean/K384.lean, docs/raw/2026-12-04-k384-lean-readme.md]
---

# Lean-certified curve (p = 2³⁸⁴ − 2¹⁹² − 7,036,553)

`y² = x³ + 7` over `p = 2³⁸⁴ − 2¹⁹² − 7,036,553`. This was the first candidate
of the project, and it's the only one whose primality, generator order,
group order and cofactor are all proven in Lean.

## Parameters

From `go run ./cmd/k384 params -m 192 -c 7036553 -b 7`, and matching
`lean/K384/Parameters.lean`:

```text
p       = 0xfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff94a177
n       = 0xffffffffffffffffffffffffffffffffffffffffffffffff1232a9eb53d369b8824641ec31fa9028ab47ea7b46f762dd
b       = 7
Gx      = 0x1
Gy      = 0x5054ec3878c6b077f6812fe062c7497da471e352f1c0956b68ccc1a984b9386092d2367b42dd3c5ef8317349dd94ddf5
twist   = 160329 * (367-bit prime), where 160329 = 3 * 13 * 4111
```

## Why it has the 2¹⁹² term

The Lean proof of the group order avoids Hasse's theorem, which mathlib
doesn't have. The generator has prime order `n`, every `x` gives at most two
points, so the group has at most `2p + 1` elements, and when `2p + 1 < 2n`
Lagrange leaves `n` as the only possibility. That needs `n > p`.

For a prime `2³⁸⁴ − c` with small `c`, an `n` between `p` and 2³⁸⁴ would need
a negative trace smaller than `c` in magnitude, and traces are around 2¹⁹². So
any `n > p` there has 385 bits and no longer fits in 48 bytes. Subtracting
2¹⁹² from the prime opens a gap wide enough for `p < n < 2³⁸⁴`. Among the
primes of that shape, this `c` was chosen because `p − 1` and `n − 1` could be
factored, which the Lucas-Pratt primality certificates need. So `c` here is
not the first hit of a search, and the
[selection rules](../concepts/selection-rules.md) page doesn't list a rule
for it.

## Why it isn't the main curve

The reduction needs two terms (`2¹⁹²` and the small constant) instead of one,
and the twist cofactor is 160,329, leaving a 367-bit prime. It stays in the
repo as the fully proven reference point. See
[Lean proofs](../verification/lean-proofs.md) for what the proof covers, and
[open questions](../open-questions.md) for the plan to get the same proof for
the [main curve](secp384k1.md).

---
title: "Source: the original k384 write-up"
type: source
updated: 2026-12-06
sources: [docs/raw/2026-12-04-k384-writeup.md, docs/raw/2026-12-04-k384-lean-readme.md]
---

# Source: the original k384 write-up

Two documents from the `docs/k384-curves` branch of `Roasbeef/btcd`, dated
2026-12-04, kept verbatim in `docs/raw/`. They lived under `docs/k384` there,
next to the Lean project and `verify.gp`, which this repo imported in its
first commit.

## What they say

The main write-up proposes "K384", `y² = x³ + 7` over `p = 2³⁸⁴ − 464,289`,
as a 384-bit analogue of secp256k1, and compares it with an earlier
candidate over `p = 2³⁸⁴ − 2¹⁹² − 7,036,553`. It gives the selection rule for
the first (smallest `c` with `p ≡ 7 (mod 12)`, prime order, twist cofactor
at most 9), the group order, `β`, `λ`, a GLV lattice basis with a 2¹⁹² split
bound, and a table of which libsecp256k1 optimizations carry over. It notes
that the twist cutoff is a design choice.

The Lean README describes the full proof for the earlier candidate
(primality by Lucas-Pratt, generator order by an addition chain, group order
by a counting argument that needs `n > p`) and how its prime was selected.

## What happened to each claim

| Claim | Status |
|---|---|
| Parameters of both curves | re-derived and confirmed by `k384 verify` |
| `c = 464,289` is the first hit of its rule | confirmed, and unique up to 10⁸ |
| `c = 170,937` and `308,133` fail only the twist test | confirmed |
| GLV basis and 2¹⁹² bound | confirmed, and proven in Lean |
| Lean project builds, audit is clean | confirmed on 2026-12-05 |
| `verify.gp` passes | confirmed on 2026-12-06, after extending it to all four curves |
| `verify.gp` is an independent SEA point count | not so. PARI uses the CM formula for `j = 0` curves. The script now also checks the order with Hasse's bound and random points ([verification status](../verification/status.md)) |
| "Both custom curves admit GLV" | true, and true of every candidate ([GLV](../concepts/glv-endomorphism.md)) |

## What the project changed

The write-up's preferred curve is now the
[smallest-c curve](../curves/smallest-c.md), and its earlier candidate is
the [Lean-certified curve](../curves/lean-certified.md). The wider search
replaced the "at most 9" cutoff with the provable optimum of 3 and landed on
a different prime, the [main curve](../curves/secp384k1.md). The reasoning is
on the [selection rules](../concepts/selection-rules.md) and
[twist security](../concepts/twist-security.md) pages.

The write-up's optimization table is the basis of
[libsecp256k1 techniques](../concepts/libsecp256k1-techniques.md), which now
also records what's implemented.

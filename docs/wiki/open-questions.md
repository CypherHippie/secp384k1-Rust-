---
title: Open questions
type: questions
updated: 2026-12-05
sources: [lean/K384/Limbs/Scalar.lean, reference-go/limbmodel/limbmodel.go, docs/raw/2026-12-05-implementation-review.md, docs/raw/2026-12-06-second-review.md, verify.gp, lean/K384/Main.lean]
---

# Open questions

What hasn't been done, roughly in order of how much it would add. The second
half of the page lists what was on this list and has since been settled, with
where the answer lives.

## Verification gaps

**Most of the limb code isn't formally tied to the proofs.** Lean proves the
field and scalar arithmetic correct, for a model that a Go program extracts
from the source ([limb proofs](verification/limb-proofs.md)). Two gaps
remain. The extractor is tested and not verified, and it ignores aliasing.
And the inverse, the square root, the group law, the multiplication
algorithms and Schnorr are connected to the mathematics only by differential
tests against `math/big` and by review. Goose and Perennial could close
both, at the cost of a toolchain change and a proof per function.

**The constant-time claim is unmeasured.** The signing path is written
without secret-dependent branches or memory addresses, and the
[second review](sources/second-review.md) found none in the arm64 assembly
of either build. Nobody has run a leak test such as dudect on it, or looked
at another architecture. See
[constant-time signing](implementation/constant-time.md).

**Group-order proofs for the other two `n < p` curves.** The
[main curve's Lean proof](verification/lean-proofs.md) would carry over to
the [smallest-c](curves/smallest-c.md) and
[b = 11](curves/twist-optimal-b11.md) curves with new generated chains. Not
done, since neither is the curve the code implements.

**The twist's large factor isn't proven prime in Lean.** Lean proves the
twist has `3·m` points. That `m` is prime rests on PARI/GP's `isprime` and
on `k384 verify`. A Lucas-Pratt certificate is within reach, since `m − 1`
factors.

**No true SEA count.** PARI/GP uses the CM formula for `j = 0` curves, so
no tool here has counted points by a method that ignores the CM structure.
The Hasse-interval check in `verify.gp` and the Lean proof both avoid CM,
which makes this a curiosity more than a gap. See
[verification status](verification/status.md).

## Implementation gaps

**Blinding in more places.** [`sign_blinded`](implementation/blinding.md)
blinds the nonce multiplication. Key import (`from_bytes`) and the scalar
arithmetic that forms `s` are not blinded, and nothing has been measured
against a real power trace.

**The half-delta safegcd bound for 384 bits.** The constant-time inverse
runs 18 batches because the original divstep variant has a proven bound for
every size. libsecp256k1's half-delta variant needs fewer steps, but its
bound comes from a computation that has only been run for 256 bits. See
[modular inversion](implementation/inversion.md).

**Batch verification tuning.** [Batch verification](implementation/batch-verification.md)
is implemented. The window table was set from noisy timings on a two-core VM,
and key-grouping (equal public keys share one term) is not done.

**Independent audit, other architectures, a proof about the Rust.** Not done.
See the [audit brief](verification/audit-brief.md),
[constant-time testing](verification/constant-time-testing.md) and
[Rust to Lean conformance](verification/rust-lean-conformance.md).

**A faster signing table.** The constant-time fixed-base multiplication
uses plain 4-bit windows: 96 additions. A signed-digit comb or wider windows
would cut that, at the cost of a recoding step that has to be constant time
too.

**Test vectors and interoperability.** The
[Schnorr scheme](implementation/schnorr.md) is this repo's own. There's
nothing to test it against except itself.

**Lazy limbs.** The choice of 6×64 saturated limbs over a 7×56 lazy layout
is argued from operation counts and not measured. A C port would likely
want the lazy layout and would need its magnitude bounds derived. See
[field arithmetic](implementation/field-arithmetic.md).

**SIMD on x86-64.** The [SIMD](implementation/simd.md) experiments ran on
arm64 only. AVX-512 IFMA might change the answer for field multiplication.

**Benchmarks on a quiet machine.** The published numbers were taken with
other jobs running. See [benchmarks](implementation/benchmarks.md).

## Questions about the curve

**Outside review.** The arithmetic is checked. The curve has had no
cryptographic assessment by anyone outside the project. CM discriminant −3
is the same structural property secp256k1 has, with the same known
trade-offs.

**Is `p ≡ 3 (mod 4)` worth 180 million in c?** Allowing `p ≡ 1 (mod 4)`
gives a `b = 7` twist-optimal curve at `c = 42,367,239`. That prime is
`1 (mod 8)` with `p − 1` divisible by 8 and not 16, so its square root is
one exponentiation plus a short Tonelli-Shanks loop: a small cost in time,
a larger one in code that has to be right. The size of `c` has no measured
cost at all ([benchmarks](implementation/benchmarks.md)). The project kept
`p ≡ 3 (mod 4)` ([selection rules](concepts/selection-rules.md)). This is
a judgment call, and it stays open only in the sense that someone could
weigh it differently.

**Why doesn't the first-hit rule reproduce secp160k1?** See
[SECG selection rule](concepts/secg-selection-rule.md). No new information.

## Settled since the first version of this page

| Question | Answer | Where |
|---|---|---|
| Run `verify.gp` and extend it | run on 2026-12-06 for all four curves, passes | [verification status](verification/status.md) |
| Primality certificates for the main curve | `p` by Lucas-Pratt, `n` by a Goldwasser-Kilian argument through the cycle partner, both in Lean | [Lean proofs](verification/lean-proofs.md) |
| A Lean proof of the main curve's group order | done, without Hasse | [Lean proofs](verification/lean-proofs.md) |
| A Lean proof of the reciprocal split bound | done | [Lean proofs](verification/lean-proofs.md) |
| A second review of the scalar reduction | stress-tested by the second review with 2 million structured products, including unreduced operands. Its bounds were not re-derived by hand | [second review](sources/second-review.md) |
| Constant time | signing path written, unmeasured | [constant-time signing](implementation/constant-time.md) |
| safegcd | done, both forms | [modular inversion](implementation/inversion.md) |
| A signature scheme | BIP340-shaped Schnorr | [Schnorr](implementation/schnorr.md) |
| The exact embedding degree | `n − 1`, proven in Lean once GMP-ECM factored `n − 1` | [Lean proofs](verification/lean-proofs.md) |
| Tie the limb code to the proofs | done for 19 field and scalar functions, through an extracted model | [limb proofs](verification/limb-proofs.md) |

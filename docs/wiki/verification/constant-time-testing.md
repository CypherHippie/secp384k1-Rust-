---
title: Constant-time testing
type: verification
updated: 2026-12-07
sources: [ctcheck/src/main.rs, scripts/ct-memcheck.sh, .github/workflows/ct.yml, src/modinv.rs]
---

# Constant-time testing

The workspace crate `ctcheck` tests the signing path in two ways. Neither
proves anything. Both can show a leak, and a clean result means only that none
was seen.

**Valgrind memcheck** (`scripts/ct-memcheck.sh`, ctgrind-style). The secret is
built from uninitialised memory, so memcheck reports any branch or memory
address that depends on it. It is deterministic. Targets: field mul, square
and inverse; scalar mul and inverse; the fixed-base multiplication, plain and
blinded; `sign` and `sign_blinded`. The script expects zero reports for all
but the two signing targets, which have exactly one: the deliberate `if !ok`
zero-nonce check in `sign_with`, which reveals only that the nonce point is
the identity (probability about 2^-383). It also requires the two positive
controls (variable-time base multiplication and variable-time inverse) to
report, so the tool is known to see leaks.

**dudect-style timing** (`ctcheck timing`). Fixed against random inputs in
random order, Welch's t-test on the raw timings and on five cropped
distributions, threshold |t| > 10, three fixed patterns per primitive.

## The finding

The first memcheck run reported a conditional jump on a secret-derived value
in `modinv::normalize62`, inside the constant-time inverse that every
signature uses for the affine conversion. The Rust source is mask arithmetic,
but LLVM compiled `x & (r[6] >> 63)` into `js` and `jns` on the sign of
`r[6]` (seen in the disassembly). A first timing run on 5,000 samples per
class also showed |t| of about 11 to 12 on both inverses. The masks now go
through `arith::barrier` (`modinv::sign_mask`, also used in the divstep and
`update_de`). After the change memcheck is clean and the 30,000-sample timing
run shows |t| of 5.11 or less on the inverses. The reduced timing signal is
consistent with the branch being the cause. It was not isolated by building the
old code again with the new harness.

## Results of 2026-12-07, second machine

x86_64 Linux 6.18 VM with two vCPUs (Intel Xeon at 2.3 GHz), rustc 1.97.0,
Valgrind 3.22.0, 100,000 samples per class.

| Target | Timing max \|t\|, default profile, five runs | Memcheck reports |
|---|---|---|
| field mul, square, inverse | 3.36, 2.97, 2.94 | 0, 0, 0 |
| scalar mul, inverse | 2.54, 4.42 | 0, 0 |
| fixed-base mult, plain and blinded | 2.86, 3.60 | 0, 0 |
| `sign`, `sign_blinded` | 4.38, 3.96 | 1, 1 (zero-nonce check) |
| leaky base mult (control), lowest seen | 235 | 1 |
| leaky variable-time inverse (control), lowest seen | 1133 | 3 |

One further timing run each at opt-level 2 (no LTO) and opt-level `s` (fat LTO)
stayed at 3.38 and 5.66 or less on the targets that are not controls.

Memcheck met the expectations above for these opt-level, LTO and codegen-unit
settings: 0/off/16, 1/off/16, 2/off/16, 3/off/16, 3/thin/1, s/fat/1, z/fat/1,
and for the default release profile.

## The array comparison finding

Before the fix, memcheck passed at opt-level 3 and failed at 0, 1, 2, `s` and
`z`. `Scalar::from_bytes_reduced` and `FieldVal::from_bytes_reduced` decided
their "already reduced" flag with `==` on limb arrays, which compiled to
`bcmp`. Signing runs the first on the nonce hash and `sign_blinded` runs the
second on the Z randomizer. A third report was in the challenge, whose input
is public once the signature is released. The comparison now goes through
`arith::ct_limbs_eq`. The practical leak was negligible, since a hash output is
at or above the modulus with probability about 2^-190 or less, so the
comparison all but always ran to the end. It did contradict the claim that
signing does not branch on secrets. The default release profile never showed
it, and a library is compiled with its caller's profile.

## The harness bias

`scalar_mul` exceeded the threshold in repeated runs (|t| up to 59 on the code
before this change). The harness generated the random operand only for the
random class, just before the timed call. In eight interleaved runs on one
binary the old preparation exceeded 10 in 12 of 24 measurements, identical
preparation for both classes in 0 of 24 (max 3.00), and a null test with both
classes random in 0 of 24 (max 2.32). `ctcheck` now prepares both candidates
for every target. Timing figures taken before this, including those quoted
for the finding above on `normalize62`, came from the biased harness. The
memcheck and disassembly evidence for that finding does not depend on it.

## Assembly guard

`scripts/ct-asm-guard.sh` counts conditional jumps in the compiled functions of
the constant-time path (`base_mult_from`, `mod_inv`, `update_fg` and the two
`mul_impl`) and compares them with `scripts/ct-asm-baseline.x86_64.txt`. The
counts include loop branches on public bounds, so a count is not a verdict.
A change is the signal, as with the two jumps LLVM added in `normalize62`.
Only x86-64 has a baseline, taken with rustc 1.97.0; it must be regenerated
after review whenever the compiler changes. The script has aarch64 patterns
that were not run.

## Across architectures

Not done. Only x86-64 Linux was available. `.github/workflows/ct.yml` runs
memcheck on x86-64 and aarch64 Linux and the timing test on those plus macOS
and Windows, with the timing job non-blocking. Shared runners are noisy. A
real result needs quiet hardware, several compilers and opt-level settings,
and a rerun for every release, because the compiler is what introduced the
branch above. Valgrind does not run on macOS arm64 or Windows.

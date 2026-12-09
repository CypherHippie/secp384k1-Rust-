# Wiki index

Every page in `docs/wiki/`, one line each. Start with the overview. The conventions for these pages are in [CONTRIBUTING.md](../CONTRIBUTING.md).

## Start here

- [Overview](wiki/overview.md): what the project is, where it stands, and how the pages fit together.
- [Open questions](wiki/open-questions.md): what hasn't been verified, built or decided.

## Curves

- [secp384k1 (main curve)](wiki/curves/secp384k1.md): `y² = x³ + 7` over `p = 2³⁸⁴ − 225,114,369`, twist 3 × P383. The curve the code implements.
- [Smallest-c curve](wiki/curves/smallest-c.md): `p = 2³⁸⁴ − 464,289`, twist 9 × P381. The original preferred candidate.
- [Twist-optimal curve with b = 11](wiki/curves/twist-optimal-b11.md): `p = 2³⁸⁴ − 3,474,933`. First twist-optimal curve when `b` is free.
- [Lean-certified curve](wiki/curves/lean-certified.md): `p = 2³⁸⁴ − 2¹⁹² − 7,036,553`. The only one with a full machine-checked group order.

## Concepts

- [Selection rules](wiki/concepts/selection-rules.md): the candidate rules and the first hit of each.
- [Group orders from complex multiplication](wiki/concepts/cm-order-computation.md): how the search gets group orders without counting points.
- [Twist security and the cofactor floor of 3](wiki/concepts/twist-security.md): why the twist matters and why 3 × prime is the best possible.
- [The GLV endomorphism](wiki/concepts/glv-endomorphism.md): the map, the split, its bound, and why every candidate has it.
- [Which libsecp256k1 techniques carry over](wiki/concepts/libsecp256k1-techniques.md): each technique, the property it needs, and whether it's implemented.
- [2-cycle partner curves](wiki/concepts/two-cycle.md): the secq-style partner of each candidate.
- [How SECG seems to have picked its Koblitz primes](wiki/concepts/secg-selection-rule.md): a first-hit rule that reproduces three of the four SECG primes.

## Implementation

- [Field arithmetic](wiki/implementation/field-arithmetic.md): six saturated limbs, two carry chains per row, one-word fold, weak reduction.
- [Scalar arithmetic](wiki/implementation/scalar-arithmetic.md): reduction modulo `n` by its 193-bit complement.
- [Group operations and point multiplication](wiki/implementation/point-multiplication.md): Jacobian formulas, wNAF, Strauss, the shared-z table, the fixed-base table.
- [Modular inversion (safegcd)](wiki/implementation/inversion.md): the divstep inverse, constant-time and variable-time, and why 18 batches.
- [Constant-time signing path](wiki/implementation/constant-time.md): complete addition, masked lookups, and what the claim does and doesn't cover.
- [Scalar blinding and randomized coordinates](wiki/implementation/blinding.md): `sign_blinded`, what it hides and what it doesn't.
- [Batch verification and Pippenger](wiki/implementation/batch-verification.md): the batch equation, the bucket method, measured crossover.
- [Schnorr signatures](wiki/implementation/schnorr.md): BIP340 moved to 48-byte keys and SHA-384.
- [SIMD](wiki/implementation/simd.md): where Go's experimental `simd` package lost (field multiplication) and won (table lookup).
- [The Rust port](wiki/implementation/rust-port.md): what the Rust crate keeps from the Go original, what it changes, what it leaves out, and how it was checked.
- [Benchmarks](wiki/implementation/benchmarks.md): timings on an M4 Max, with baselines.
- [Project hardening and release checks](wiki/implementation/project-hardening.md): local validation, CI coverage, and what automated checks do not establish.

## Verification

- [Verification status](wiki/verification/status.md): which claim is checked by Go, Lean or PARI/GP, and what was actually run.
- [Lean proofs](wiki/verification/lean-proofs.md): what the Lean project proves for each curve, including the main curve's group order and embedding degree, and how to run it.
- [Lean proofs of the limb arithmetic](wiki/verification/limb-proofs.md): the model extracted from the Go, the nineteen theorems about field and scalar code, what they rest on, and the Goose trial.
- [Constant-time testing](wiki/verification/constant-time-testing.md): memcheck and timing tests, the branch they found, results on one machine.
- [Rust to Lean conformance](wiki/verification/rust-lean-conformance.md): the Rust limb code checked against the Lean model, and what a real proof needs.
- [Audit brief](wiki/verification/audit-brief.md): the remaining external review questions.
- [2026-12-07 source review](audit/SOURCE_REVIEW.md): findings from the Rust/curve review and reproducible parameter checks.
- [Response to the review](audit/RESPONSE_TO_REVIEW.md): per-finding status, and what the Lean situation is.
- [Rust-to-Lean traceability](audit/RUST_LEAN_TRACEABILITY.md): exact boundary between Lean theorems and Rust conformance tests.

## Sources

- [The original k384 write-up](wiki/sources/original-writeup.md): the btcd branch documents this repo grew from, and the status of each claim. (2026-12-04)
- [First implementation review](wiki/sources/implementation-review.md): findings of the adversarial review and what was done about each. (2026-12-05)
- [Search output](wiki/sources/search-data.md): the scan files, their columns, and what they show. (2026-12-05)
- [Second implementation review](wiki/sources/second-review.md): the review of the faster arithmetic, safegcd, the signing path and Schnorr. (2026-12-06)

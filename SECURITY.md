# Security policy and cryptographic status

## Security status

**This repository is research software. Do not use it to generate, store, or
protect production keys, real funds, user identities, or other valuable data.**

The curve in this repository is a custom construction and is not a curve
specified by SEC 2 or another widely adopted standard. The signature format is
a project-specific, BIP340-inspired Schnorr scheme using SHA-384; it is not
BIP340 and has no external interoperability standard. Neither the curve nor the
protocol has received a published, independent cryptographic security audit.

The code contains substantial arithmetic work and verification artifacts, but
those are not substitutes for cryptanalysis or implementation review. In
particular:

- The Rust implementation has not received an external, independent cryptographic audit. A bounded source review is recorded in `docs/audit/SOURCE_REVIEW.md`; it is not a substitute for a specialist audit.
- The signing path is designed to avoid secret-dependent branches and table
  indices. It has been tested with Valgrind memcheck and a dudect-style timing
  test on x86-64 Linux VMs with one compiler version. Other CPUs, compilers
  and operating systems have not been measured; a CI workflow is provided to
  do so. Those tests led to fixes for a compiler-introduced branch in the
  inverse and for early-exit comparisons that showed at opt-levels other than
  3. They cannot prove the absence of leaks.
- `PrivateKey::sign_blinded` adds scalar blinding and randomized projective
  coordinates to the nonce multiplication. `sign` and `from_bytes` do not use
  them, and the scalar arithmetic that forms `s` is not blinded. The blinding
  has not been evaluated against a real power or EM measurement setup.
- Fault detection is limited. `PrivateKey::sign_verified` verifies the result
  before returning it, but this is not a general fault-attack defense.
- Secret wiping is best-effort. It cannot guarantee removal of compiler-created
  copies, register contents, stack spills, crash dumps, or swapped memory.
- The Lean limb proofs concern a model extracted from the Go reference, not a
  formally verified compilation of the Rust implementation. A test checks that
  the Rust limb code agrees with the Lean model on random and boundary inputs.
  That is testing, not a proof.
- Batch verification (`verify_batch`) and Pippenger multi-scalar
  multiplication are implemented and tested against single verification and the
  big-integer oracle. They have had no review beyond that.

The repository's tests establish agreement with its Go reference and big-
integer oracle for the cases exercised. Passing tests do not establish a
cryptographic security level. See
[`docs/wiki/verification/status.md`](docs/wiki/verification/status.md) and
[`docs/wiki/open-questions.md`](docs/wiki/open-questions.md) for the evidence
and remaining work.

## Reporting a vulnerability

Please do not publish a plausible private-key recovery, timing, fault, or
signature-forgery exploit before maintainers have had an opportunity to assess
it. Use the repository host's private vulnerability-reporting mechanism when
available. Otherwise, contact the maintainers through a trusted private
channel associated with the repository. Include the affected commit, build
configuration, reproduction steps, expected impact, and any relevant test
vectors. Do not include production secrets.

## Supported versions

There are currently no production-supported releases. The workspace is marked
`publish = false`; users should treat every revision as experimental research
code.

---
title: Project hardening and release checks
type: implementation
updated: 2026-12-06
sources: [SECURITY.md, CONTRIBUTING.md, .github/workflows/ci.yml, scripts/check.sh, Cargo.toml]
---

# Project hardening and release checks

The repository includes a repeatable validation path, but automated checks do
not make the custom curve or signature protocol production-ready.

## Local validation

Run `scripts/check.sh` from a Unix-like shell or `pwsh -File scripts/check.ps1`
on Windows. They check Rust formatting, run the Rust workspace tests and
Clippy, verify curve parameters with the Rust `k384` command, and then test,
vet, and verify the Go reference. If
PARI/GP is installed, the script also runs `verify.gp`. Lean is intentionally a
separate step; its pinned Lean and mathlib toolchain and proof commands are
documented in `lean/README.md`.

The same mandatory Rust and Go checks run in GitHub Actions on pushes and pull
requests through `.github/workflows/ci.yml`. CI is a regression gate, not an
external cryptographic audit. It does not measure side-channel leakage, test
fault resistance, prove the Rust implementation, or establish the security of
the curve.

## Contribution requirements

New arithmetic must be checked against the independent big-integer oracle,
including boundary values and overflow-sensitive cases. Algorithms shared with
the Go reference should have cross-language vectors. Changes involving secrets
must describe their timing assumptions and the limits of memory clearing. A
change to a documented mathematical or implementation claim must update the
relevant wiki page and the append-only log.

See [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) for the practical checklist
and [`SECURITY.md`](../../../SECURITY.md) for the security status and reporting
policy.

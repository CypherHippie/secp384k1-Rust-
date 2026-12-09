#!/usr/bin/env sh
# Run the normal Rust and Go validation suite from any working directory.
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT"

need() {
    if ! command -v "$1" >/dev/null 2>&1; then
        printf 'error: required tool not found: %s\n' "$1" >&2
        exit 127
    fi
}

need cargo
need go
need python3

printf '\n== Independent curve parameter cross-check ==\n'
python3 scripts/audit_parameters.py

printf '\n== Rust formatting ==\n'
cargo fmt --all -- --check

printf '\n== Rust workspace tests ==\n'
cargo test --workspace

printf '\n== Rust Clippy ==\n'
cargo clippy --workspace --all-targets

printf '\n== Rust curve parameter verification ==\n'
cargo run --release -p k384 -- verify

printf '\n== Go reference tests ==\n'
(
    cd reference-go
    go test ./...
)

printf '\n== Go static vet ==\n'
(
    cd reference-go
    go vet ./...
)

printf '\n== Cross-language vector reproducibility ==\n'
vector_tmp=$(mktemp)
trap 'rm -f "$vector_tmp"' EXIT HUP INT TERM
(
    cd reference-go
    go run ./cmd/genvectors
) > "$vector_tmp"
cmp "$vector_tmp" tests/vectors/go_reference.txt

printf '\n== Go curve parameter verification ==\n'
(
    cd reference-go
    go run ./cmd/k384 verify
)

if command -v lake >/dev/null 2>&1; then
    printf '\n== Lean proof build and axiom report ==\n'
    (
        cd lean
        lake exe cache get Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point Mathlib.NumberTheory.LucasPrimality Mathlib.Tactic.ReduceModChar Mathlib.Tactic.NormNum.Prime Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic Mathlib.NumberTheory.LegendreSymbol.ZModChar Mathlib.Tactic
        lake build
        lake env lean Audit.lean
    )
else
    printf '\n== Lean proofs skipped (lake not installed; GitHub CI runs them) ==\n'
fi

if command -v gp >/dev/null 2>&1; then
    printf '\n== PARI/GP mathematical cross-check ==\n'
    gp -fq verify.gp
else
    printf '\n== PARI/GP skipped (gp not installed) ==\n'
fi

printf '\nAll available checks passed. Skipped optional checks are listed above.\n'

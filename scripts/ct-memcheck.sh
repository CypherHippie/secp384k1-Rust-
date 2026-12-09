#!/usr/bin/env sh
# Valgrind memcheck (ctgrind-style) check of the constant-time path.
#
# The secret input is uninitialised memory, so memcheck reports any branch or
# memory address that depends on it. Every constant-time target must be clean,
# except that `sign` and `sign_blinded` are allowed exactly one report: the
# deliberate `if !ok` check for a zero nonce in `sign_with`, which reveals only
# that the nonce point is the identity (probability about 2^-383). The
# positive controls must produce reports, or the tool is not seeing leaks.
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT"
command -v valgrind >/dev/null 2>&1 || { echo "error: valgrind not found" >&2; exit 127; }

TARGET_DIR=${CT_TARGET_DIR:-target/ct-memcheck}
CARGO_PROFILE_RELEASE_DEBUG=line-tables-only \
    cargo build --release -p ctcheck --target-dir "$TARGET_DIR"
BIN="$TARGET_DIR/release/ctcheck"

fail=0
run() {
    name=$1
    log=$(mktemp)
    valgrind -q --error-exitcode=9 "$BIN" memcheck "$name" >"$log" 2>&1 || true
    n=$(grep -c 'depends on uninitialised\|Use of uninitialised' "$log" || true)
    echo "$name: $n report(s)" >&2
    echo "$n $log"
}

for t in field_mul field_square field_inverse_ct scalar_mul scalar_inverse_ct \
         base_mult_ct base_mult_blinded; do
    set -- $(run "$t" | tail -1)
    if [ "$1" -ne 0 ]; then echo "FAIL: $t has reports"; head -12 "$2"; fail=1; fi
    rm -f "$2"
done

for t in sign sign_blinded; do
    set -- $(run "$t" | tail -1)
    if [ "$1" -ne 1 ] || ! grep -q 'sign_with' "$2"; then
        echo "FAIL: $t should have exactly the zero-nonce report in sign_with"
        head -12 "$2"; fail=1
    fi
    rm -f "$2"
done

for t in leaky_scalar_base_mult leaky_field_inverse_var; do
    set -- $(run "$t" | tail -1)
    if [ "$1" -eq 0 ]; then echo "FAIL: positive control $t not detected"; fail=1; fi
    rm -f "$2"
done

[ "$fail" -eq 0 ] && echo "memcheck: all expectations met" || exit 1

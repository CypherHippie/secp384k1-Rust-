#!/usr/bin/env sh
# Regression guard on the compiled constant-time code.
#
# It counts conditional jumps in the functions of the constant-time path and
# compares the counts with scripts/ct-asm-baseline.<arch>.txt. The counts
# include loop-control branches on public bounds, so a number is not a verdict.
# What matters is a change: LLVM added two jumps on a secret-derived sign in
# modinv::normalize62 once, and a count like that moving is the signal to read
# the disassembly and rerun scripts/ct-memcheck.sh.
#
# Usage: ct-asm-guard.sh          compare with the baseline (exit 1 on change)
#        ct-asm-guard.sh --update rewrite the baseline for this architecture
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT"
command -v objdump >/dev/null 2>&1 || { echo "error: objdump not found" >&2; exit 127; }
ARCH=$(uname -m)
BASE="scripts/ct-asm-baseline.$ARCH.txt"
cargo build --release -p ctcheck
BIN=target/release/ctcheck
OUT=$(mktemp)
objdump -d --no-show-raw-insn -C "$BIN" | awk '
  /^[0-9a-f]+ <.*>:$/ { name=$0; sub(/^[0-9a-f]+ </,"",name); sub(/>:$/,"",name) }
  # x86-64 jcc, and aarch64 b.cond, cbz, cbnz, tbz, tbnz.
  /\tj[a-z]+ / && !/\tjmp/ { c[name]++ }
  /\t(b\.[a-z]+|cbz|cbnz|tbz|tbnz)\t/ { c[name]++ }
  END { for (n in c) print n, c[n] }' |
  grep -E '^(secp384k1::(ct::base_mult_from|modinv::(mod_inv|update_fg|update_de|normalize62|divsteps)|ct::scalar_base_mult)|<secp384k1::(field::FieldVal|scalar::Scalar)>::mul_impl) ' |
  sort > "$OUT"
if [ "${1:-}" = "--update" ]; then
  cp "$OUT" "$BASE"; echo "baseline written: $BASE"; cat "$BASE"; rm -f "$OUT"; exit 0
fi
[ -f "$BASE" ] || { echo "no baseline for $ARCH; run with --update after review" >&2; exit 2; }
if diff -u "$BASE" "$OUT"; then echo "asm guard: conditional-jump counts unchanged"; rm -f "$OUT"
else echo "asm guard: counts changed; read the disassembly and rerun ct-memcheck.sh" >&2; rm -f "$OUT"; exit 1; fi

#!/usr/bin/env bash
# Compile each kernel with B2 on QEMU RISC-V, run it, compare with `-- expect`, with semrun (reference semantics, run
# from REFPKG, default the root package) and with ref.py. Extra inputs: lines `-- case (hex): ...` (expect from ref.py).
# UNPROVEN glue. usage: run.sh [k.lean ...]
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../../.." && pwd); B2=${B2:-$ROOT/Testing/nano/v2self/B2.bin}
REFPKG=${REFPKG:-$ROOT}; T=$(mktemp -d); QRV=$(command -v qemu-riscv64-static || command -v qemu-riscv64)
riscv64-linux-gnu-gcc -O2 -static "$ROOT/Testing/nano/v2self/run/shim/shim_rv.c" -o "$T/shim_rv"
hex() { od -An -v -tx1 "$1" | tr -d ' \n'; }
[ $# -gt 0 ] || set -- "$D"/*.lean
fail=0
for p in "$@"; do
  n=$(basename "$p" .lean); grep -v '^--' "$p" > "$T/$n.src"
  "$QRV" "$T/shim_rv" "$B2" < "$T/$n.src" > "$T/$n.bin" 2> "$T/$n.clog" || true
  [ -s "$T/$n.bin" ] || { echo "$n: REJECTED by B2"; fail=1; continue; }
  k=0
  for h in "$(sed -n 's/^-- input *(hex): *//p' "$p")" $(sed -n 's/^-- case *(hex): *//p' "$p" | tr ' ' '_'); do
    h=${h//_/ }; k=$((k+1)); : > "$T/in"; for b in $h; do printf "\\x$b" >> "$T/in"; done
    : > "$T/out"; st=0; "$QRV" "$T/shim_rv" "$T/$n.bin" < "$T/in" > "$T/out" 2> "$T/rlog" || st=$?
    exp=$(python3 "$D/ref.py" "$n" "$(hex "$T/in")" | tr -d ' ')
    (cd "$REFPKG" && SRC="$T/$n.src" INP="$T/in" OUT="$T/sem" lake env lean "$ROOT/Testing/nano/v2self/fuzz/semrun_batch.lean" >/dev/null)
    r=OK; [ "$(hex "$T/out")" = "$exp" ] || r=FAIL; cmp -s "$T/out" "$T/sem" || r="$r semFAIL($(hex "$T/sem"))"
    [ "$r" = OK ] || fail=1
    echo "$n#$k: out=$(hex "$T/out") ref=$exp exit=$st $r"
  done
done
exit $fail

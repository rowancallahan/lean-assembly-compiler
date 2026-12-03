#!/usr/bin/env bash
# ksw check. UNPROVEN glue. usage: LEANALIGN=../lean-align-checkout ksw_run.sh   (default: <repo>/../lean-align)
# 1. the PORT block of KswPort.lean = the non-comment lines of ksw.lean
# 2. `lake env lean KswPort.lean` in lean-align: `m x = ref x` (ref = MapSpec.bandEnd) on 3006 inputs, prints KSWCASE lines
# 3. ksw.lean compiled by B2.bin under qemu-riscv64; each KSWCASE input run on RISC-V and compared with the Lean reference
# 4. KswTodo.lean (sorry file) still elaborates after KswPort.lean (statements type-check)
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../../../.." && pwd); B2=${B2:-$ROOT/Testing/nano/v2self/B2.bin}
LA=${LEANALIGN:-$ROOT/../lean-align}; T=$(mktemp -d); QRV=$(command -v qemu-riscv64-static || command -v qemu-riscv64)
grep -v '^--' "$D/ksw.lean" > "$T/ksw.src"
diff <(sed -n '/^-- BEGIN PORT/,/^-- END PORT/p' "$D/KswPort.lean" | grep -v '^--') "$T/ksw.src"
(cd "$LA" && lake env lean "$D/KswPort.lean") > "$T/lean.out" 2>&1 || { cat "$T/lean.out"; exit 1; }
! grep -q "error\|sorry" "$T/lean.out"
grep KSWTEST "$T/lean.out"
riscv64-linux-gnu-gcc -O2 -static "$ROOT/Testing/nano/v2self/run/shim/shim_rv.c" -o "$T/shim_rv"
"$QRV" "$T/shim_rv" "$B2" < "$T/ksw.src" > "$T/ksw.bin" 2> "$T/clog"
[ -s "$T/ksw.bin" ]
n=0
while IFS= read -r l; do
  h=${l#KSWCASE }; i=${h%% =>*}; e=${h##*=> }; [ "$i" != "$h" ] || { i=""; e=${h#=> }; }
  : > "$T/in"; for b in $i; do printf "\\x$b" >> "$T/in"; done
  "$QRV" "$T/shim_rv" "$T/ksw.bin" < "$T/in" > "$T/out" 2> "$T/rlog"
  o=$(od -An -v -tx1 "$T/out" | tr -d ' \n'); [ "$o" = "${e// /}" ] || { echo "RISC-V FAIL in=$i out=$o ref=$e"; exit 1; }
  n=$((n+1))
done < <(grep '^KSWCASE' "$T/lean.out")
echo "KSW RISC-V ok: $n cases, B2-compiled code under qemu = lean-align bandEnd"
if [ -f "$D/KswTodo.lean" ]; then
  sed '/^end KswPort/d' "$D/KswPort.lean" | grep -v '^#eval' > "$T/All.lean"; cat "$D/KswTodo.lean" >> "$T/All.lean"
  (cd "$LA" && lake env lean "$T/All.lean") > "$T/todo.out" 2>&1 || { cat "$T/todo.out"; exit 1; }
  echo "KswTodo.lean elaborates; sorry count: $(grep -c "declaration uses .sorry" "$T/todo.out" || true)"
fi

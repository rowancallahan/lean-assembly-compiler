#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# TEST, not proof: nano's AArch64 code of Box/Program.lean gives the same bytes as its RISC-V code
# on the 400 cases of ../restricted/nanocheck.sh (which compares the RISC-V code with Lean).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); V=$H/../nano/v2self; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
"$H/decide.sh" "$H/../restricted/Box/Program.lean" "$W/decide.a64" "$W"
aarch64-linux-gnu-gcc -O2 -static "$V/run/shim/shim_arm.c" -o "$W/shim_arm"
sed -n "/<<'PY'$/,/^PY$/p" "$H/../restricted/nanocheck.sh" | sed '1d;$d' > "$W/cases.py"
test -s "$W/cases.py"
mkdir "$W/c"; python3 -I "$W/cases.py" "$W/c"
for i in $(seq 0 399); do
  "$W/nanorun" "$W/program.rv" "$W/c/$i.in" "$W/rv.out" 1024 2> "$W/log"
  qemu-aarch64-static "$W/shim_arm" "$W/decide.a64" < "$W/c/$i.in" > "$W/a64.out" 2> "$W/log"
  test "$(stat -c %s "$W/rv.out")" = 24
  cmp "$W/rv.out" "$W/a64.out"
done
echo "PASS: 400 cases, AArch64 code = RISC-V code"

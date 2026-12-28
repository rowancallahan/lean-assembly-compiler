#!/usr/bin/env bash
# build.sh OUTDIR [TOOL ..]: compiles tools/*.lean with nano (B2.bin run by nanorun) and its x86-64 translator into programs OUTDIR/TOOL. No Lean needed. UNPROVEN GLUE around the compiler.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); V=$H/../../nano/v2self; O=$(mkdir -p "$1" && cd "$1" && pwd); shift
mkdir -p "$O/w"; cc -O2 "$V/run/nanorun.c" -o "$O/w/nanorun"
[ -s "$O/w/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/w/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/w/jx86.bin" 1024 2> "$O/w/jx86.log"; }
[ $# -gt 0 ] || set -- $(cd "$H/tools" && ls *.lean | sed 's/\.lean$//')
for t; do
  s=$H/tools/$t.lean; rm -f "$O/w/$t".*
  "$O/w/nanorun" "$V/B2.bin" "$s" "$O/w/$t.rv" 1024 2> "$O/w/$t.log" || true
  [ -s "$O/w/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$O/w/$t.log")"; exit 1; }
  "$O/w/nanorun" "$O/w/jx86.bin" "$O/w/$t.rv" "$O/w/$t.x86" 1024 2> "$O/w/$t.xlog"; [ -s "$O/w/$t.x86" ]
  cc -O2 -DCODE_FILE="\"$O/w/$t.x86\"" -DSTDIN=$(grep -q '^-- stdin: yes' "$s" && echo 1 || echo 0) -DEMPTY=$(sed -n 's/^-- empty: //p' "$s" | grep . || echo 0) -DFILES=$(sed -n 's/^-- files: //p' "$s" | grep . || echo 0) -DSTATUS=$(grep -c '^-- status: first' "$s" || true) "$H/cli_x86.c" -o "$O/$t"
  echo "$t: $(stat -c %s "$O/w/$t.x86") bytes of code"
done

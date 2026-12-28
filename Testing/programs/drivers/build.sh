#!/usr/bin/env bash
# build.sh OUTDIR [NANODIR]: nano compiles the programs in nano/ (or in NANODIR) into Linux programs OUTDIR/NAME (tests) and code OUTDIR/w/NAME.x86; also OUTDIR/font.bin. No Lean needed. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); V=$H/../../nano/v2self; O=$(mkdir -p "$1/w" && cd "$1" && pwd); export T=${2:-$H/nano} H V O
cc -O2 "$V/run/nanorun.c" -o "$O/w/nanorun"
[ -s "$O/w/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/w/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/w/jx86.bin" 1024 2> "$O/w/jx86.log"; }
one() { set -euo pipefail; w=$O/w/$1; rm -f "$w".*
  "$O/w/nanorun" "$V/B2.bin" "$T/$1.lean" "$w.rv" 1024 2> "$w.log" || true; [ -s "$w.rv" ] || { echo "nano refuses $1: $(tail -1 "$w.log")"; exit 1; }
  "$O/w/nanorun" "$O/w/jx86.bin" "$w.rv" "$w.x86" 1024 2> "$w.xlog"; [ -s "$w.x86" ]
  echo "T($1, \"$w.x86\", 1, 0, 0, 0, 0, 0)" > "$w.inc"; cc -O2 -DTABLE_FILE="\"$w.inc\"" "$H/../cli/cli_x86.c" -o "$O/$1"; echo "$1: $(stat -c %s "$w.x86") bytes of code"; }
export -f one; (cd "$T" && ls *.lean | sed 's/\.lean$//') | xargs -P 4 -I{} bash -c 'one {}'
PYTHONPATH=$H python3 -c '
import sys, screen_model
for n in "small", "medium", "large": w, h, g = screen_model.pgm(f"{sys.argv[1]}/{n}.pgm"); open(f"{sys.argv[2]}/{n}.font", "wb").write(bytes([w, h]) + g)' "$H/fonts" "$O"

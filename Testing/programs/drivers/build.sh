#!/usr/bin/env bash
# build.sh OUTDIR [NANODIR]: nano compiles the programs in nano/ (or in NANODIR) into Linux programs OUTDIR/NAME (tests) and code OUTDIR/w/NAME.x86; also OUTDIR/font.bin. No Lean needed. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); V=$H/../../nano/v2self; O=$(mkdir -p "$1/w" && cd "$1" && pwd); export T=${2:-$H/nano} H V O
cc -O2 "$V/run/nanorun.c" -o "$O/w/nanorun"
[ -s "$O/w/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/w/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/w/jx86.bin" 1024 2> "$O/w/jx86.log"; }
one() { set -euo pipefail; w=$O/w/$1; rm -f "$w".*
  "$O/w/nanorun" "$V/B2.bin" "$T/$1.lean" "$w.rv" 1024 2> "$w.log" || true; [ -s "$w.rv" ] || { echo "nano refuses $1: $(tail -1 "$w.log")"; exit 1; }
  "$O/w/nanorun" "$O/w/jx86.bin" "$w.rv" "$w.x86" 1024 2> "$w.xlog"; [ -s "$w.x86" ]
  cc -O2 -DCODE_FILE="\"$w.x86\"" -DSTDIN=1 -DEMPTY=0 -DFILES=0 -DSTATUS=0 "$H/../cli/cli_x86.c" -o "$O/$1"; echo "$1: $(stat -c %s "$w.x86") bytes of code"; }
export -f one; (cd "$T" && ls *.lean | sed 's/\.lean$//') | xargs -P 4 -I{} bash -c 'one {}'
python3 -c '
import sys; g = {int(l[:2], 16): bytes.fromhex(l[3:]) for l in open(sys.argv[1]) if l[0] != "#"}; assert sorted(g) == list(range(32, 127)) and all(len(b) == 16 for b in g.values())
open(sys.argv[2], "wb").write(b"".join(g.get(i, bytes(16)) for i in range(256)))' "$H/font.txt" "$O/font.bin"

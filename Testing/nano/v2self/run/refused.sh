#!/usr/bin/env bash
# refused.sh WORKDIR: nanorun says "program refused" and exits with 4 when the compiler writes nothing; a program with an empty
# output is not refused; status -34 has its name.  UNPROVEN test glue.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); B2=$H/../B2.bin; mkdir -p "$1"; cd "$1"
cc -O2 "$H/nanorun.c" -o nanorun; cc -O2 -DOUT_CAP=4 "$H/nanorun.c" -I "$H" -o nanorun_small
M='def m (x : List UInt8) : List UInt8 := '
printf 'hello world' > junk.lean; printf '\357\273\277%sput [] 1' "$M" > bom.lean; : > empty.lean
printf '%sput [] 1' "$M" > good.lean; printf '%s[]' "$M" > nothing.lean; printf '%sput (put (put (put (put [] 1) 2) 3) 4) 5' "$M" > long.lean
# $1 runner, $2 code, $3 input, $4 the exit code, $5 text that the status line has
check() { local rc=0; ./$1 "$2" "$3" out.bin 64 2> log || rc=$?; [ $rc = "$4" ] && grep -qF "$5" log || { echo "refused: $2 $3: exit $rc: $(cat log)"; exit 1; }; }
for t in junk bom empty; do check nanorun "$B2" $t.lean 4 "nano: program refused"; [ ! -s out.bin ]; mv out.bin $t.bin; done
for t in good nothing long; do check nanorun "$B2" $t.lean 0 "status 0 (ok)"; mv out.bin $t.bin; done
check nanorun good.bin empty.lean 0 "status 0 (ok), 1 output"
check nanorun nothing.bin empty.lean 0 "status 0 (ok), 0 output"
check nanorun_small long.bin empty.lean 1 "status -34 (output longer than its block)"
echo "refused: 9 checks, all as expected"

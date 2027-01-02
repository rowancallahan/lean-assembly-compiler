#!/bin/bash
# nr.sh FILE.nano: compile with B2 to FILE.bin; loud if rejected
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd)
# several run at once: each builds a file of its own and renames it, so that none starts a half-written one
C=$H/../nano/v2self/run/nanorun.c; mkdir -p $H/.lake; [ $H/.lake/nanorun -nt $C ] || { cc -O2 $C -o $H/.lake/nanorun.$$; mv $H/.lake/nanorun.$$ $H/.lake/nanorun; }
rc=0; $H/.lake/nanorun $H/../nano/v2self/B2.bin "$1" "${1%.nano}.bin" 1024 2> "${1%.nano}.log" || rc=$?
[ $rc = 0 ] || [ $rc = 4 ]                  # 4: refused; anything else is a crash
[ -s "${1%.nano}.bin" ] || { echo "REJECTED $1"; exit 1; }
echo "ok $1 $(stat -c%s "${1%.nano}.bin") bytes of code"

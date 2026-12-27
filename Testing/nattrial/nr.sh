#!/bin/bash
# nr.sh FILE.nano: compile with B2 to FILE.bin; loud if rejected
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd)
mkdir -p $H/.lake; [ -x $H/.lake/nanorun ] || cc -O2 $H/../nano/v2self/run/nanorun.c -o $H/.lake/nanorun
$H/.lake/nanorun $H/../nano/v2self/B2.bin "$1" "${1%.nano}.bin" 1024 2> "${1%.nano}.log"
[ -s "${1%.nano}.bin" ] || { echo "REJECTED $1"; exit 1; }
echo "ok $1 $(stat -c%s "${1%.nano}.bin") bytes of code"

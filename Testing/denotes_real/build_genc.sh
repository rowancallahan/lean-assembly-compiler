#!/bin/bash
# compile the GenC_<i> chunk modules in order (lean 4.35.0-rc3), each against the previous ones' .olean
set -e
cd "$(dirname "$0")/../../bridge/_tmp/genc"
L=~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
last=$(cat LAST); n=${last#GenC_}
for i in $(seq 0 $n); do
  s=$(date +%s)
  LEAN_PATH=$L/lib/lean:$PWD timeout 3000 $L/bin/lean GenC_$i.lean -o GenC_$i.olean > GenC_$i.log 2>&1 || { echo "GenC_$i FAILED"; grep -m5 -A5 error GenC_$i.log; exit 1; }
  echo "GenC_$i ok $(( $(date +%s)-s ))s"
done

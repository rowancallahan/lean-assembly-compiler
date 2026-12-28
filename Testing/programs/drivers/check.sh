#!/usr/bin/env bash
# check.sh OUTDIR: everything in one go, what does not depend on each other at the same time: theorems, build, fuzz, QEMU, planted mistakes. Stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")"; O=$1; mkdir -p "$O"
all() { local p=(); for c; do $c > "$O/log.$(echo "$c" | tr -c 'a-z\n' _)" 2>&1 & p+=($!); done; for i in "${!p[@]}"; do c=${@:i+1:1}; wait "${p[i]}" && echo "ok   $c" || { echo "FAIL $c"; tail -20 "$O/log.$(echo "$c" | tr -c 'a-z\n' _)"; kill "${p[@]}" 2> /dev/null; exit 1; }; done; }
all ./prove.sh "./image.sh $O"
all "./fuzz.py $O" "./test.py $O"
all "./faults.py $O --vm"

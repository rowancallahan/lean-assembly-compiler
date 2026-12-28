#!/usr/bin/env bash
# check.sh OUTDIR [--all]: everything in one go; the planted mistakes in QEMU, and the theorem on Kraken, which needs its clone, only with --all, before a push; what does not depend on each other at the same time: theorems, build, fuzz, QEMU, planted mistakes. Stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")"; O=$1; mkdir -p "$O"
all() { local p=(); for c; do $c > "$O/log.$(echo "$c" | tr -c 'a-z\n' _)" 2>&1 & p+=($!); done; for i in "${!p[@]}"; do c=${@:i+1:1}; wait "${p[i]}" && echo "ok   $c" || { echo "FAIL $c"; tail -20 "$O/log.$(echo "$c" | tr -c 'a-z\n' _)"; kill "${p[@]}" 2> /dev/null; exit 1; }; done; }
all ./prove.sh "./image.sh $O" $([ "${2:-}" = --all ] && echo ./prove_kraken.sh)
all "./fuzz.py $O"; all "./test.py $O"      # not together: the typing needs its time
all "./faults.py $O $([ "${2:-}" = --all ] && echo --vm)"

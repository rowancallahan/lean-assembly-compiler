#!/usr/bin/env bash
# Testing/startwitness/check.sh [Riscv|...]: elaborate the witnesses (not part of the lake build) and show their axioms.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../.." && pwd); O=$(mktemp -d); cd "$G"
lake build Spec.Loader Spec.RiscvMachine > "$O/build.log" || { cat "$O/build.log"; exit 1; }
for f in Common "$@"; do
  LEAN_PATH="$O:$(lake env printenv LEAN_PATH)" lake env bash -c "LEAN_PATH=$O:\$LEAN_PATH lean -R '$H' -o '$O/$f.olean' '$H/$f.lean'" > "$O/$f.log" || { cat "$O/$f.log"; exit 1; }
  cat "$O/$f.log"
done
if grep -q sorry "$O"/*.log; then echo "FAIL: sorry"; exit 1; fi

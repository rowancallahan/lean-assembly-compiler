#!/bin/bash
# run.sh WORKDIR [SEED] : structures in nano's own front end (Testing/notes/STRUCT_NATIVE.md), against REAL Lean and the binary B2.bin.  UNPROVEN test glue.
# The compiler accepts exactly what `emitXs` accepts; Lean accepts each such program, before and after lowering, with the values the machine code gives.
# About 8 min.  lean, leanc, gcc on PATH.  Every script exits 1 on a finding.  prove.py (a kernel proof per program) needs keep_round1_trialexport: by hand.
set -euo pipefail
export OUT=$(mkdir -p "$1" && cd "$1" && pwd); SEED=${2:-20261203}
cd "$(dirname "$0")"
./build.sh
run() { echo "== $*"; python3 "$@" > "$OUT/log" 2>&1 || { tail -30 "$OUT/log"; echo "structnative: FAILED: $*"; exit 1; }; grep "BAD\|Counter\|list" "$OUT/log" | tail -3 | cut -c1-300; }
run fldnames.py
run chk.py
run typerec.py
run enumrec.py
run traps.py
run combo.py
run proj.py
run pat.py
run bufcases.py
run buffuzz.py $SEED 150
run names.py
run cmp.py 11
run fldty.py 61
run typeplace.py 11
run typeplace.py plain 7
run grid.py ${GRID:-41}   # every 41st program; GRID=1: all 30,294, about 1.5 hours
run fuzz.py $SEED 300 small
run fuzz.py $((SEED + 1000)) 200
run fuzz.py $((SEED + 2000)) 200 mut
run mut.py $SEED 800
run code.py $SEED 600
run leanrec.py   # last: on the programs of all the scripts above
echo "structnative: OK"

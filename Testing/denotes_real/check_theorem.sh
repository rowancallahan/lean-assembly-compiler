#!/bin/bash
# (T): the final theorem Joint.$T + closure, checked by (L) Lean's paranoid re-check (leanchecker --fresh) and (C) con-leche --verified
# on the leanexport. Needs: v4.35.0-rc3 toolchain on PATH; in Main/: `lake build Joint` and `lake build con-leche:exe`.
set -e   # usage: check_theorem.sh [outdir] [theorem, default nano_close]
cd "$(dirname "$0")/../../Main"
T=${2:-nano_close}; O=${1:-/tmp/check_theorem}; mkdir -p $O; LP=$(lake env printenv LEAN_PATH)
printf "import Joint\n#print axioms Joint.${T}\n" > $O/ax.lean; lake env lean $O/ax.lean
echo "== (T)x(L) leanchecker --fresh"; time LEAN_PATH=$LP leanchecker --fresh Joint; echo "leanchecker exit $?"
echo "== (T)x(C) con-leche"
time LEAN_PATH=$LP leanexport Joint -- Joint.$T > $O/joint.ndjson
wc -lc $O/joint.ndjson; sha256sum $O/joint.ndjson
git -C ../bridge/.lake/packages/con-leche rev-parse HEAD
time ../bridge/.lake/packages/con-leche/.lake/build/bin/con-leche --verified $O/joint.ndjson 2>&1 | grep -v "slowest\|pool"

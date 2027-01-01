#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUT: do Level.lean and sail-x86 agree? The model is commit 95fb41a02 of this repository (branch keep_round1_deps-sailx86), used as it is; `lake` fetches lean-sail, which is pinned there. About two minutes with 4 processors.
set -euo pipefail
M=95fb41a02; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; O=$(cd "$1" && pwd); M=$(git -C "$H" rev-parse "$M^{commit}")
if [ "$(cat "$O/model.commit" 2> /dev/null)" != "$M" ]; then
  rm -rf "${O:?}/model" "${O:?}/model.commit"; mkdir "$O/model"; git -C "$H/../.." archive "$M" | tar -x -C "$O/model"
  (cd "$O/model"; lake build X86S.FetchExecute) > "$O/model.log" 2>&1 || { tail -30 "$O/model.log"; exit 1; }
  echo "$M" > "$O/model.commit"
fi
P=$(cd "$O/model"; lake env printenv LEAN_PATH); mkdir -p "$O/o"; rm -rf "${O:?}/src"; mkdir "$O/src"; cp "$H"/*.lean "$H"/../{Level,Down,Example}.lean "$O/src"; cd "$O/src"
for f in Level Down Example Runs Loop Read Walk Translate Cr3 Write Iret Machine Pages Bridge Faults Both Push Trap Up Deliver Whole; do LEAN_PATH=$P:$O/o lean --tstack=400000 -o "$O/o/$f.olean" "$f.lean" > "$O/$f.log" 2>&1 || { cat "$O/$f.log"; exit 1; }; done
t="iret_goes iretq_agrees iretq_faults both_go both_fault cr3_forgets cr4_forgets fill_global trap_agrees good_away trap_delivered"; { printf "import Both\nimport Cr3\nimport Whole\n"; for x in $t; do echo "#print axioms Runs.$x"; done; } > "$O/axioms.lean"; cd "$O"
[ "$(LEAN_PATH=$P:$O/o lean axioms.lean)" = "$(for x in $t; do echo "'Runs.$x' depends on axioms: [propext, Classical.choice, Quot.sound]"; done)" ]
echo "ok   iretq: where Level.lean says that it goes to ring 3, or that it is a fault, sail-x86 does the same (iretq_agrees, iretq_faults), with only the three axioms"

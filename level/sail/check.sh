#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUT: do Level.lean and sail-x86 agree? The model is commit 95fb41a02 of this repository (branch keep_round1_deps-sailx86), used as it is; `lake` fetches lean-sail, which is pinned there. About eight minutes with 4 processors, half of it for the model.
set -euo pipefail
M=95fb41a02; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; O=$(cd "$1" && pwd); M=$(git -C "$H" rev-parse "$M^{commit}")
if [ "$(cat "$O/model.commit" 2> /dev/null)" != "$M" ]; then
  rm -rf "${O:?}/model" "${O:?}/model.commit"; mkdir "$O/model"; git -C "$H/../.." archive "$M" | tar -x -C "$O/model"
  (cd "$O/model"; lake build X86S.FetchExecute) > "$O/model.log" 2>&1 || { tail -30 "$O/model.log"; exit 1; }
  echo "$M" > "$O/model.commit"
fi
P=$(cd "$O/model"; lake env printenv LEAN_PATH); mkdir -p "$O/o"; rm -rf "${O:?}/src"; mkdir "$O/src"; cp "$H"/*.lean "$H"/../{Level,Down,Example}.lean "$O/src"; cd "$O/src"
for f in Level Down Example Runs Loop Read Walk Translate Cr3 Write Iret Machine Pages Bridge Faults Both Push Trap Up Deliver Whole Refuse BothUp Start Clean Sets Task Busy Load First; do LEAN_PATH=$P:$O/o lean --tstack=400000 -o "$O/o/$f.olean" "$f.lean" > "$O/$f.log" 2>&1 || { cat "$O/$f.log"; exit 1; }; done
t="iret_goes iretq_agrees iretq_faults both_go both_fault cr3_forgets cr4_forgets fill_global trap_agrees good_away trap_delivered trap_refused refused_delivered both_up both_refused cr4_clean keeps_translate first_known cr0_agrees cr3_agrees cr4_agrees wrmsr_agrees lldt_agrees ltr_agrees seg_agrees both_cr0 both_cr3 both_cr4 both_efer both_sysenter both_lldt both_ltr both_seg both_first"; { printf "import Both\nimport Cr3\nimport BothUp\nimport First\n"; for x in $t; do echo "#print axioms Runs.$x"; done; } > "$O/axioms.lean"; cd "$O"
LEAN_PATH=$P:$O/o lean axioms.lean > axioms.out || { cat axioms.out; exit 1; }
for x in $t; do grep -qxE "'Runs.$x' depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, )?)+\]" axioms.out || { echo "FAIL $x: not proved, or from other axioms"; cat axioms.out; exit 1; }; done
echo "ok   sail-x86 does what Level.lean says: iretq (goes to ring 3, or a fault), a trap (goes through, or is refused); cr0, cr3, cr4, EFER, lldt, ltr, ds es fs gs; behind our first instructions no old page entry is left. Only Lean's three axioms"

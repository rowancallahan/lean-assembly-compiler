#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults_shell.sh OUTDIR LEANDIR: after shell.py: plants mistakes in copies of spec/Shell.lean; shell.py must notice each. UNPROVEN test glue.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd)
one() { set -euo pipefail; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; cp -rp "$O/shell" "$D/"
  ! FAULT="$1 ==> $2" "$H/shell.py" "$D" "$L" 1500 9 > "$D/log" 2>&1 && grep -q "not as bash\|not as wanted\|does not want more\|not the status" "$D/log" && echo "ok   noticed: '$1' -> '$2'" || { echo "BAD  not noticed: '$1' -> '$2': $(tail -1 "$D/log" | cut -c1-300)"; exit 1; }; }
export -f one; "$H/shell.py" "$O" "$L" 1500 9 > /dev/null      # without a mistake it passes
printf '%s\0' 'b ≠ 42 ∧ b ≠ 63' 'b ≠ 42'  'n.head? = some 46 →' 'n.head? = some 47 →'  'found.mergeSort before' 'found'  'if found = [] then [flat s w]' 'if found = [] then []'  'getD []).map (·, true)' 'getD []).map (·, false)'  'flat s w) :: s.vars, status := 0' 'flat s w) :: s.vars' \
  '| .nothing, s => { s with status := 0 }' '| .nothing, s => s'  'some { s with status := 2 }' 'some s'  '| .blank, s => s ' '| .blank, s => { s with status := 0 } '  'if ws = [] then { s with status := 0 }' 'if ws = [] then s'  'then run W b s else s' 'then s else run W b s'  '| none => (1, [])' '| none => (0, [])'  'none => W.tool ws inp' 'none => W.tool ws none'  'W.tool ws (some i)' 'W.tool ws inp' \
  'chain n (.and a b) t' '(do let (b, t) ← chain n b t; .ok (.and a b, t))'  'chain n (.or a b) t' '(do let (b, t) ← chain n b t; .ok (.or a b, t))'  'lex n .single (some (w.getD [] ++ [.quote]))' 'lex n .single (some (w.getD []))'  'digits s.status.toNat' 'digits 0'  '.quote => true | _ => false' '.quote => true | _ => true' \
  'digit b | _ => false then said' 'digit b ∧ b = 1 | _ => false then said'  '(x, w) :: s.vars' '(x, w ++ [32]) :: s.vars'  'letter b ∨ b ∈ txt "*?' 'letter b ∨ b ∈ txt "~*?'  'if lines t.tail = [] then .more' 'if lines t.tail = [] then said "x"' | xargs -0 -n 2 -P 4 bash -c 'one "$@"' _

#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults.sh LEANDIR WORK: after check.sh LEANDIR: does pins.sh notice a changed statement? WORK: a new folder. First a small file with one theorem, changed in seven ways; then a main theorem that is weakened by `or True` and still has a proof.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) L=$(cd "$1" && pwd); mkdir "$2"; W=$(cd "$2" && pwd); mkdir "$W/pins"; cp "$H"/pins.{sh,lean} "$W/pins"; cd "$W"
good='structure Two where
  (a b : Nat)
def low (n : Nat) : Prop := n < 5
def far (t : Two) : Prop := low t.a
/-- a word -/
theorem main (t : Two) (h : t.a = 3) : far t := by unfold far low; omega'
put() { printf '%s\n' "$1" > M.lean; rm -f M.olean; lean -o M.olean M.lean; }      # each of them is accepted by Lean
n=0
ask() { n=$((n + 1)); if LEAN_PATH=$1 ./pins/pins.sh $2 > out 2>&1; then r=ok; else r=FAIL; fi; [ $r = "$3" ] || { cat out; echo "BAD $4: pins.sh says $r"; exit 1; }; echo "ok $4: $r"; }
echo 'M main' > pins/m.names; put "$good"; LEAN_PATH=. PINS=new ./pins/pins.sh m; ask . m ok "nothing changed"
put "${good/by unfold far low; omega/by show t.a < 5; rw [h]; decide}"; ask . m ok "another proof"
put "$(printf '%s' "$good" | sed 's/: far t := by/: far t ∨ True := by left;/')"; ask . m FAIL "or True"
put "${good/t.a = 3/t.a = 2}"; ask . m FAIL "a stronger assumption"
put "${good/n < 5/n < 6}"; ask . m FAIL "a definition two steps below"
put "${good/(a b : Nat)/(a b c : Nat)}"; ask . m FAIL "a structure with one part more"
put "${good/theorem main/theorem other}"; ask . m FAIL "the theorem is gone"; grep -q "there is no main" out
put "axiom main : 1 = 1"; ask . m FAIL "an axiom in its place"; grep -q "main is no theorem" out
echo > pins/m.names; put "$good"; ask . m FAIL "an empty line for a name"
cp "$H"/check.{names,says,defs} pins; ask "$L" check ok "the main theorems"
sed 's/(phase ⟨M28, d, x28⟩ = 17) ∧/((phase ⟨M28, d, x28⟩ = 17) ∨ True) ∧/; s/round_27 same, p, k⟩\|(round_27 same), p, k⟩/(round_27 same), .inl p, k⟩/' "$L/Given.lean" > Given.lean; ! cmp -s Given.lean "$L/Given.lean"
LEAN_PATH=$L lean -M 8000 -Dlinter.all=false -DmaxRecDepth=100000 -o Given.olean Given.lean; ask ".:$L" check FAIL "given_met says: 17, or True"; grep -q "∨ True" out
echo "$n of $n"

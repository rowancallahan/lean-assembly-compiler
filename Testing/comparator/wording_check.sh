#!/usr/bin/env bash
# wording_check.sh CHECKOUT TEXT.md: does Main/Joint.lean of CHECKOUT prove the theorems as TEXT.md (the text shown to the owner) words them?
# TEXT.md is THEOREM_VERSIONS.md (the general theorem) followed by conleche/STATEMENT.md (its words, out_unique): cat them into one file.
# The judge is `lake comparator` of Lean 4.37 (it needs `bwrap`).  It sees only what is inside the project, so CHECKOUT is changed: use a clean clone, with con-leche as a real directory in .lake/packages.
# Then two planted wordings have to be refused: one without `NoCap`, and one that says "in ONE model" instead of "in every model".
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); TEXT=$(realpath "$2"); cd "$1"; W="nano_theorem out_unique"
[ -d .lake/packages/con-leche ]; [ ! -L .lake/packages/con-leche ]; command -v bwrap
python3 - $W <<'P'
import json, sys
s = open("Main/lakefile.toml").read()
for a, b in (('srcDir = "."', 'srcDir = "Main"'), ('srcDir = ".."', 'srcDir = "."'), ('srcDir = "../bridge"', 'srcDir = "bridge"'), ('packagesDir = "../bridge/.lake/packages"', 'packagesDir = ".lake/packages"')): assert a in s, a; s = s.replace(a, b)
open("lakefile.toml", "w").write(s + '\n[[lean_lib]]\nname = "Challenge"\nsrcDir = "Main"\n')
m = open("Main/lake-manifest.json").read(); a = '"packagesDir": "../bridge/.lake/packages"'; assert a in m; open("lake-manifest.json", "w").write(m.replace(a, '"packagesDir": ".lake/packages"'))
json.dump({"challenge_module": "Challenge", "solution_module": "Joint", "theorem_names": ["Joint." + x for x in sys.argv[1:]], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "external_kernels": {}}, open("comparator.json", "w"))
P
python3 "$H/challenge.py" "$TEXT" Main/Joint.lean $W > Main/Challenge.lean; cp Main/Challenge.lean .lake/Challenge.keep
lake build Joint Challenge > .lake/build.log 2>&1 || { tail -20 .lake/build.log; exit 1; }
lake comparator > .lake/cmp.log 2>&1 || { grep '^error' .lake/cmp.log; exit 1; }; grep -q 'Your solution is okay!' .lake/cmp.log; echo "ok   the wording of $2 is proved"
plant() {   # NAME OLD NEW
  python3 - "$2" "$3" <<'P'
import sys
s = open(".lake/Challenge.keep").read(); assert s.count(sys.argv[1]) == 1; open("Main/Challenge.lean", "w").write(s.replace(sys.argv[1], sys.argv[2]))
P
  lake build Challenge > .lake/build.log 2>&1 || { tail -20 .lake/build.log; exit 1; }
  if lake comparator > .lake/cmp.log 2>&1; then echo "BAD  accepted: $1"; exit 1; fi; grep -q "statement do not match: 'Joint.nano_theorem'" .lake/cmp.log; echo "ok   refused: $1"; }
plant "without NoCap" " ∧ (NoCap src input) ∧" " ∧"
A="model : Name → List Nat → V, IsModel V model (Consts pre o)"; plant "in one model only" "∃ out : List UInt8, (∀ $A → MainIs" "∃ out : List UInt8, (∃ $A ∧ MainIs"
cp .lake/Challenge.keep Main/Challenge.lean

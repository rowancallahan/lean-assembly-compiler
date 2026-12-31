#!/usr/bin/env bash
# release_check.sh CHECKOUT OLD: does Main/Joint.lean of CHECKOUT (a clean worktree that may be changed) prove the headline theorems as the approved commit OLD words them, and do five checkers accept the proofs?
# `lake comparator` sees nothing outside of the project, so the lakefile moves to the root and the packages into .lake. About 40 min on 4 cores with the build, 6 GB of memory, 3 GB of disk.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); cd "$1"; OLD=$2; T=$(lean --print-prefix)/bin
W="nano_correct nano_correct_loaded nano_theorem nano_theorem_loaded nano_close nano_close_loaded ev_exists EmittedModel.out_unique"
python3 - $W <<'P'
import json, sys
s = open("Main/lakefile.toml").read()
for a, b in (('srcDir = "."', 'srcDir = "Main"'), ('srcDir = ".."', 'srcDir = "."'), ('srcDir = "../bridge"', 'srcDir = "bridge"'), ('packagesDir = "../bridge/.lake/packages"', 'packagesDir = ".lake/packages"')): assert a in s, a; s = s.replace(a, b)
open("lakefile.toml", "w").write(s + '\n[[lean_lib]]\nname = "Challenge"\nsrcDir = "Main"\n')
m = open("Main/lake-manifest.json").read(); a = '"packagesDir": "../bridge/.lake/packages"'; assert a in m; open("lake-manifest.json", "w").write(m.replace(a, '"packagesDir": ".lake/packages"'))
json.dump({"challenge_module": "Challenge", "solution_module": "Joint", "theorem_names": ["Joint." + x for x in sys.argv[1:]], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "external_kernels": {}}, open("comparator.json", "w"))
P
cp Main/lean-toolchain lean-toolchain; git show "$OLD:Main/Joint.lean" > .lake-old.lean 2>/dev/null; python3 "$H/challenge.py" .lake-old.lean > Main/Challenge.lean
lake build Joint Challenge con-leche/con-leche > build.log 2>&1 || { tail -20 build.log; exit 1; }
lake comparator > comparator.log 2>&1 || { grep '^error' comparator.log; exit 1; }; grep -q 'Your solution is okay!' comparator.log; echo "ok   comparator: the wording of $OLD, Lean's kernel"
# the judge must say no to another wording: the same without NoCap
python3 - <<'P'
s = open("Main/Challenge.lean").read(); a = "(compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧"; assert a in s; open("Main/Challenge.lean", "w").write(s.replace(a, "(compile (SrcC.mk src) = some compiled) ∧"))
P
if lake comparator > plant.log 2>&1; then echo "BAD  a changed wording was accepted"; exit 1; fi; grep -q "statement do not match: 'Joint.nano_theorem" plant.log; echo "ok   a changed wording is refused"
lake env "$T/leanexport" Joint -- $(printf 'Joint.%s ' $W) > joint.ndjson
.lake/packages/con-leche/.lake/build/bin/con-leche --verified joint.ndjson > leche.log 2>&1; grep accepted leche.log      # the pinned one; the one in Lean's toolchain is older and declines ConLeche.Rules.Red
printf '{"export_file_path":"joint.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}' > nanoda.json
(ulimit -s 8000000; "$T/nanoda_bin" nanoda.json); echo "ok   nanoda"      # one thread: the others have a stack that is too small
rm joint.ndjson

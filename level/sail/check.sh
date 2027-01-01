#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUT MODEL SAIL: is what level/sail says of `iretq` true in sail-x86? MODEL: a commit of this repository that holds the model (branch keep_round1_deps-sailx86, a5950ef3f); SAIL: a checkout of lean-sail at v10. Takes a minute or two with 4 processors.
# The model was made for Lean 4.29 and lean-sail v6. For our Lean two things are changed in a copy, in OUT, and nothing else: the name of `assert` is now `sail_assert`, and one `if` needs brackets.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; O=$(cd "$1" && pwd); M=$(git -C "$H" rev-parse "$2^{commit}"); L=$(cd "$3" && pwd)
[ "$(git -C "$L" rev-parse HEAD)" = e4745c82fe329f162700020dcd31da6b342473b9 ]; git -C "$L" diff --quiet HEAD
if [ "$(cat "$O/model.commit" 2> /dev/null)" != "$M" ]; then
  rm -rf "${O:?}/model"; mkdir "$O/model"; git -C "$H/../.." archive "$M" | tar -x -C "$O/model"
  python3 - "$O/model" "$L" << 'P'
import glob, re, sys
d, l = sys.argv[1:]; n = k = 0
a = re.compile(r"exit_instr_length := ← (if \(\(typ == 0b011#3\) : Bool\)\s+then \(pure \(zeros \(n := \(\(31 -i 0\) \+i 1\)\)\)\)\s+else) do\s+(\(pure \(Sail\.BitVec\.extractLsb \(\(← readReg decode_pos\) - \(← readReg insn_start\)\) 31\s+0\)\)) \}")
for p in glob.glob(d + "/X86S/*.lean"):
    s = open(p).read(); s, i = re.subn(r'(^|[^_a-zA-Z"])assert ', r"\1sail_assert ", s, flags=re.M); s, j = a.subn(r"exit_instr_length := (← (\1 (do \2))) }", s); n += i; k += j; open(p, "w").write(s)
assert k == 1 and n > 250, (n, k)
t = open(d + "/lakefile.toml").read(); open(d + "/lakefile.toml", "w").write(t[:t.index("[[require]]")] + f'[[require]]\nname = "Sail"\npath = "{l}"\n'); open(d + "/lean-toolchain", "w").write("leanprover/lean4:v4.35.0-rc3\n")
P
  rm "$O/model/lake-manifest.json"; (cd "$O/model"; lake update; lake build X86S.FetchExecute) > "$O/model.log" 2>&1 || { tail -30 "$O/model.log"; exit 1; }
  echo "$M" > "$O/model.commit"
fi
P=$(cd "$O/model"; lake env printenv LEAN_PATH); mkdir -p "$O/o"; rm -rf "${O:?}/src"; mkdir "$O/src"; cp "$H"/*.lean "$H"/../{Level,Down,Example}.lean "$O/src"; cd "$O/src"
for f in Level Down Example Runs Loop Read Walk Translate Iret Machine Pages Bridge Both; do LEAN_PATH=$P:$O/o lean --tstack=400000 -o "$O/o/$f.olean" "$f.lean" > "$O/$f.log" 2>&1 || { cat "$O/$f.log"; exit 1; }; done
t="iret_goes iretq_agrees both_go"; { echo "import Both"; for x in $t; do echo "#print axioms Runs.$x"; done; } > "$O/axioms.lean"; cd "$O"
[ "$(LEAN_PATH=$P:$O/o lean axioms.lean)" = "$(for x in $t; do echo "'Runs.$x' depends on axioms: [propext, Classical.choice, Quot.sound]"; done)" ]
echo "ok   iretq from ring 0 to ring 3: Level.lean and sail-x86 agree (Runs.iretq_agrees), with only the three axioms"

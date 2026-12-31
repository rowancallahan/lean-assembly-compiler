#!/usr/bin/env bash
# optionnative/run.sh OUTDIR : `Option` and types whose constructors have fields (Testing/notes/OPTION_DESIGN.md) in nano's front end, against REAL Lean, against its rules, and in the binary B2.bin.  UNPROVEN test glue.
# facts (programs with Lean's answer written down), natural (programs as a user writes them), attack (traps), derive (`deriving` with every class and type of a field; comments, attributes, `private` … at every place), grid and sums (value x place x use; EVERY=n: every n-th, 1 = all 18,910), design (the pairs written by hand);
# front.py: unrelated declarations in front change no verdict; binary.py runs the texts of all of them through the stage's code and through the compiler itself; plant.py: planted mistakes that these tests must find.  About 15 min; all of it (EVERY=1) about 1.5 hours.
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$H/../../.." && pwd); cd "$R"; E=${EVERY:-13}
# RESUME=1: go on in OUTDIR where a run was cut off: parts and planted mistakes that passed are left out.  Only for the same files of this repository (stamp)
ST=$( { git rev-parse HEAD; git diff HEAD; git ls-files -o --exclude-standard Nano Spec Testing/nano | xargs -r sha256sum; echo "$E"; } | sha256sum | cut -c1-64); mkdir -p "$O/done"
if [ "${RESUME:-0}" = 1 ]; then [ "$(cat "$O/stamp")" = "$ST" ] || { echo "optionnative: RESUME=1, but the files are not those of the run in $O"; exit 1; }; else rm -rf "$O/done" "$O/plants.done"; mkdir -p "$O/done"; echo "$ST" > "$O/stamp"; fi
pkg() { mkdir -p "$O/$1"; cp lean-toolchain "$O/$1/"
  printf 'name = "%s"\nmoreLeanArgs = ["--tstack=400000"]\n[[lean_lib]]\nname = "Src"\nsrcDir = "%s"\nroots = ["Nano.Parser.NumSpec"]\nglobs = ["Nano.+", "Spec.+"]\n[[lean_exe]]\nname = "%s"\nsrcDir = "%s"\nroot = "%s"\n' "$1" "$R" "$1" "$2" "$1" > "$O/$1/lakefile.toml"
  ( cd "$O/$1" && lake build "$1" > build.log 2>&1 ) || { tail -20 "$O/$1/build.log"; exit 1; }; }
pkg check "$R/Testing/nano/v2self/numrule"
mkdir -p "$O/code"; [ -d "$O/code/.lake" ] || cp -r "$O/check/.lake" "$O/code/"; pkg code "$H/../enumnative"
CH="$O/check/.lake/build/bin/check"; CO="$O/code/.lake/build/bin/code"; gcc -O2 -o "$O/nanorun" Testing/nano/v2self/run/nanorun.c
run() { local n=$1; shift; echo "== $n"; [ ! -e "$O/done/$n" ] || { echo "   passed in an earlier run"; return 0; }; rm -rf "$O/$n"; "$@" > "$O/$n.log" 2>&1 || { tail -30 "$O/$n.log" | cut -c1-600; echo "optionnative: FAILED: $n"; exit 1; }; cut -c1-240 "$O/$n.log" | grep -v "^  " | tail -2; touch "$O/done/$n"; }
run leanfacts python3 "$H/facts.py" "$O/leanfacts"
run facts python3 "$H/user.py" "$CH" "$O/facts" facts
run natural python3 "$H/user.py" "$CH" "$O/natural" natural
run attack python3 "$H/attack.py" "$CH" "$O/attack"
run wordtok python3 "$H/../v2self/fuzz/wordtok.py" "$CH" "$O/wordtok"   # words that end in a sign: `value_of%`
run derive python3 "$H/derive.py" "$CH" "$O/derive"   # `deriving` and other words that nano reads and drops
run sums python3 "$H/user.py" "$CH" "$O/sums" sums "$(( (E + 1) / 2 ))"
run grid python3 "$H/user.py" "$CH" "$O/grid" grid "$E"
run design python3 "$H/grid.py" "$CH" "$O/design" "$((7 * E))"
run dsums python3 "$H/sums.py" "$CH" "$O/dsums" "$((7 * E))"
run dnatural python3 "$H/natural.py" "$CH" "$O/dnatural"
for d in facts natural attack wordtok sums grid; do run "binary-$d" python3 "$H/../enumnative/binary.py" "$CH" "$CO" "$O/nanorun" "$O/$d"; done
run many python3 "$H/many.py" Testing/nano/v2self/B2.bin "$O/nanorun" "$O/many"   # 60 matches of each kind and 60 structures in 896 MB
run front python3 Testing/scripts/front.py "$O/nanorun" Testing/nano/v2self/B2.bin "$O/attack" "$O/natural"   # the same verdict with unrelated declarations in front
run copy python3 "$H/../structnative/copy.py" "$CH" "$O/copy" "$O/nanorun" Testing/nano/v2self/B2.bin   # `let q := p` and `match p` of a variable
run plant python3 "$H/plant.py" "$O"
echo "optionnative: OK"

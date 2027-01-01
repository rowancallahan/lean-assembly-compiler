#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# run.sh OUT SAND NANO: `Programs.sem` (code/Calls86.lean, for the sandbox by code/sand86.py) for the six programs of the image: what nano's compiled program gives for an input is what our Lean function says. One theorem `Texts.NAME` per program in OUT/End_NAME.lean; with all six, Use.lean.
# SAND: OUTDIR/sand86 of code/sand86.sh (the libraries Use.lean needs suffice, see TEXTS.md). NANO: the worktree of nano; its proof tool is built by sand86.sh.
# ONLY="words fat": these programs only. SRC=FILE with one name in ONLY: take the text from FILE (for faults.sh).
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1" && cd "$1" && pwd) S=$(cd "$2" && pwd) N=$(cd "$3" && pwd)
export G=$N/Testing/trialexport; J=$G/join/x86; K=$N/../deps/kraken; export SRC=${SRC:-}
bash "$H/../code/at.sh" "$N" cdec48c6ded4c0fd603a08db4990624773d4cbe3
bash "$H/../code/at.sh" "$K" 120924f904a2c541a446c2cd898a24b44c0181a7
export ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain"); P=$(lean --print-prefix); export PATH=$P/bin:$PATH
export LEAN_PATH=$O:$S:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$P/lib/lean
lc() { lean --tstack=400000 -DmaxRecDepth=100000 -DElab.async=false -DmaxHeartbeats=0 -o "$O/$1.olean" "$O/$1.lean" > "$O/$1.log" 2>&1 || { head -c 1500 "$O/$1.log"; echo "BAD  $1"; exit 1; }; }
export -f lc
axioms_ok() { local t; for t in "${@:2}"; do grep -qxF "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$O/$1.log" || { head -c 1500 "$O/$1.log"; echo "BAD  $1: axioms of $t"; exit 1; }; done; }
export -f axioms_ok
cp "$H"/../code/{Same,TextReads}.lean "$H/Use.lean" "$O/"; (cd "$O" && lc Same && lc TextReads)
# sandbox/show.lean has no Lean function elsewhere: made here from the text, as check.sh does for words.lean
{ echo "import Tools"; echo "namespace Show"; cat "$H/../sandbox/show.lean"; echo "end Show"; } > "$O/ProgramShow.lean"; (cd "$O" && lc ProgramShow)
one() { set -euo pipefail; p=$1; s=$(date +%s); cd "$O"; D=$N/Testing/programs/drivers/nano
  case $p in sys) f=$H/../sandbox/sys.lean F=Sys I=ProgramSys;; show) f=$H/../sandbox/show.lean F=Show I=ProgramShow;; words) f=$H/../sandbox/words.lean F=Words I=ProgramWords;;
    fat) f=$D/fat.lean F=Fat I=ProgramFat;; boxtables) f=$D/boxtables.lean F=Box I=BoxTables;; boxgates) f=$D/boxgates.lean F=Gat I=BoxGates;; *) echo "BAD  $p"; exit 1;; esac
  f=${SRC:-$f}; f=$(cd "$(dirname "$f")" && pwd)/$(basename "$f")
  # the text of sys is too long for the tool's own check of the reading (15 GB): TextReads does it pass by pass
  if [ $p = sys ]; then skip=skip; else skip=; fi
  { echo "import ProofGen"; echo "namespace Txt.$p"; sed 's/\bover\b/«over»/g' "$f"; echo; echo "end Txt.$p"; echo "namespace Txt.$p"; echo "nano_prove check \"$f\""; echo "end Txt.$p"; } > P_$p.lean
  NANO_TEXT=$skip lc P_$p
  grep -q "nano_prove ok" P_$p.log
  T=; if [ $p = sys ]; then T="import Text_$p"; printf 'import P_%s\nimport TextReads\ntext_is_read Txt.%s.nano "%s"\n' $p $p "$f" > Text_$p.lean; lc Text_$p; fi
  cat > End_$p.lean <<X
-- made by texts/run.sh
import P_$p
$T
import SandCalls
import Same
import $I
same Txt.$p $F m
/-- \`Programs.sem\` for the program $p: the text is the file $f -/
theorem Texts.$p (comp : Proven.Top.Alloc.CompiledA) (x l : List UInt8) (h : Sand.Bytes.semOf Txt.$p.nano.src comp x = some l) : l = $F.m x := by
  rw [← Txt.$p.m.same]; exact Sand.Bytes.gives_of Txt.$p.nano.computes Txt.$p.nano.reads h
text_is Txt.$p.nano.src "$f"
#print axioms Texts.$p
X
  lc End_$p; axioms_ok End_$p Texts.$p
  echo "ok   $p: semOf $p = $F.m, $(stat -c %s "$f") bytes of text [$(($(date +%s) - s)) s]"; }
export -f one
all="words boxgates boxtables fat show sys"
for p in ${ONLY:-$all}; do bash -c "one $p"; done
[ -z "${ONLY:-}" ] || exit 0
(cd "$O" && lc Use)
axioms_ok Use Texts.sem Texts.programs
lean --run "$H/../there.lean" Use
echo "ok   Programs.sem for the six texts"

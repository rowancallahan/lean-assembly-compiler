#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# run.sh OUT LEANDIR GREEN: for each program NAME in OUT/w (made by nano/build.sh) the theorem OUT/code/NAME.lean, `code_computes`: any correct compiler gives code for this text that computes our Lean function.
# LEANDIR: made by check.sh. GREEN: a worktree of nano at cdec48c6ded4c0fd603a08db4990624773d4cbe3, whose Testing/trialexport (nano's proof tool) is built here if it is not (13 minutes). ONLY="step cat": these programs only.
# A program is left out if nothing that its proof is made of has changed since it was last proved here: key.py. FULL=1: all of them, for a release.
# For step.lean, drive.lean and parse.lean the tool's check that nano reads the text as this program would need more than 15 GB; Reads.lean does it in smaller steps (6 GB and 8 minutes each).
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport
[ "$(git -C "$G" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$G" diff --quiet HEAD
P=$(lean --print-prefix); export PATH=$P/bin:$PATH ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain") D=$O/code; mkdir -p "$D"; [ -f "$G/.lake/build/lib/lean/ProofGen.olean" ] || (cd "$G" && lake build ProofGen NoStop Nano.Main.TopOn > "$D/build.log" 2>&1)
export LEAN_PATH=$D:$G/.lake/build/lib/lean:$P/lib/lean
R=$G/../../Nano/Main/Prelude.lean; n=$(wc -l < "$R"); cmp <(head -n "$n" "$L/Tools.lean") "$R"; { echo "import Nano.Main.Prelude"; tail -n +$((n + 1)) "$L/Tools.lean"; } > "$D/Tools.lean"      # the same definitions, but nano's own copy of its prelude
own() { lean --tstack=400000 -DmaxRecDepth=100000 -o $1.olean $1.lean > $1.log 2>&1 || { tail -20 $1.log; echo "BAD  $1"; exit 1; }; }
cp "$H"/{Same,Space,Grow,Keep,Reads}.lean "$L"/Program{Step,Pixels,Path,List,Fat,Dir,Once,Tree,Drive,Swap,Hex,Sha256sum,Cmp,Du,Help,Parse,Glob}.lean "$L"/{Chains,Lengths}.lean "$D/"; cd "$D"; for f in Same Space Grow Keep Reads Tools ProgramFat ProgramStep ProgramPixels ProgramPath ProgramList ProgramDir ProgramOnce ProgramTree ProgramDrive ProgramSwap ProgramHex ProgramSha256sum ProgramCmp ProgramDu ProgramHelp ProgramParse ProgramGlob Chains Lengths; do own $f; done; cd "$H"
one() { set -euo pipefail; p=$1; s=$(date +%s); mkdir -p "$D/$p.d"
  case $p in list) N=Entries I=Lengths;; tree) N=Tree I=Lengths;; step|pixels|path|dir|fat|once|drive|swap|parse|glob) N=${p^} I=Program${p^};; hex|sha256sum|cmp|du|help) N=Tool.$p I=Program${p^};; *) N=Tool.$p I=Tools;; esac
  k=$("$H/key.py" "$D" "$O/w/$p.lean" $I "$(git -C "$G" rev-parse HEAD)" "$H/run.sh" "$H/opt.txt" $(ls "$D/room/${p}_room.txt" 2> /dev/null)); if [ -z "${FULL:-}" ] && [ -s "$D/$p.d/End_$p.olean" ] && [ "$(cat "$D/$p.key" 2> /dev/null)" = "$k" ]; then echo "ok   $p: proved before, nothing has changed"; exit 0; fi; rm -f "$D/$p.key"
  if [[ " step drive parse cut od help " = *" $p "* ]]; then export NANO_TEXT=skip; S="_if_read NanoUser.nano.reads" T=Text; else S= T=P; fi
  SECS=1500 "$G/prove.sh" check "$O/w/$p.lean" "$D/$p.d" > "$D/$p.log" 2>&1 || { grep -a "error\|FAIL\|PANIC" "$D/$p.log" | head -5; echo "BAD  $p"; exit 1; }
  if [ $T = Text ]; then printf 'import P_%s\nimport Reads\ntext_is_read NanoUser.nano "%s"\n' $p "$O/w/$p.lean" > "$D/$p.d/Text_$p.lean"; (cd "$D/$p.d"; LEAN_PATH=$LEAN_PATH:. lean --tstack=400000 -DmaxRecDepth=100000 -DmaxHeartbeats=0 -DElab.async=false -o Text_$p.olean Text_$p.lean) || { echo "BAD  $p: its text"; exit 1; }; fi
  E=$([ ! -f "$D/room/${p}_room.txt" ] || sed -n 's/.*_fits .*(out : \(.*\)) : .*NoCap.*/\1/p' "$D/room/${p}_room.txt" | sed "s/) (few : .*//; s/\bx\b/input/g; s/(\([A-Za-z]*\.\)*m input)/($N.m input)/"); W= w=; [ -z "$E" ] || { W="(out : $E) " w=" out"; }; [ $p != sort ] || { W="$W(few : (input.drop 1).count 10 ≤ 100000) " w="$w few"; }
  echo $N > "$D/$p.d/name"; cat > "$D/$p.lean" <<X
import $I
import ${T}_$p
import Same
import Space
import Grow
import Keep
import Nano.Expr.Chk
$(if grep -q '^structure Opt ' "$O/w/$p.lean"; then for f in inSet argEnd argsEnd; do echo "same NanoUser $N $f"; done; tail -n +2 "$H/opt.txt"; fi)
same NanoUser $N m
/-- code for the text of $p, from any correct compiler, computes \`$N.m\`, on any machine -/
theorem code_computes : Trial.CodeComputesLoaded NanoUser.nano.src $N.m := NanoUser.m.same ▸ NanoUser.nano.correct_loaded$S
text_is NanoUser.nano.src "$O/w/$p.lean"
#print axioms code_computes
work_memory_of NanoUser.nano
$([ ! -f "$D/room/${p}_room.txt" ] || { tail -n +2 "$D/room/${p}_room.txt"; cat <<Y
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc in
/-- **$p, with no condition on lists but \`out\`, if there is one, and for \`sort\` that it has at most 100000 lines, and with a number for the memory.** \`space\`: the compiler reports nano's work bound, as nano's own do. -/
theorem runs (machine : Machine) (executable writable : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) (correct : CompileCorrectLoaded machine executable writable compile)
    (space : ∀ c x, compile (SrcC.mk NanoUser.nano.src) = some c → memoryNeeded c x = spaceC NanoUser.nano.src x)
    (code : CompiledA) (input : List UInt8) (small : input.length ≤ $([ $p = path ] && echo '2 ^ 17' || echo '2 ^ 20')) $W(start : machine.State) (call : Call) (compiled : compile (SrcC.mk NanoUser.nano.src) = some code) (started : StartCorrect machine start call code.code input)
    (mapped : LoaderMaps executable writable start call code.code) (memory : 33555255 ≤ call.workLength) (fits : ($N.m input).length ≤ call.outputLength) : ∃ finish, Finishes machine start call ($N.m input) finish :=
  code_computes machine executable writable compile correct code input start call ⟨compiled, ${p}_fits input small$w, started, mapped, by rw [space _ _ compiled]; exact Nat.le_trans (NanoUser.nano.work_memory input) (Nat.le_trans (by decide) memory), fits⟩
#print axioms runs
Y
})
X
  cd "$D"; LEAN_PATH=$LEAN_PATH:$D/$p.d lean --tstack=400000 -DmaxRecDepth=100000 -o "$D/$p.d/End_$p.olean" $p.lean > "$D/$p.out" 2>&1 || { head -c 900 "$D/$p.out"; echo "BAD  $p"; exit 1; }
  [ ! -f "$D/room/${p}_room.txt" ] || grep -qx "'runs' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$D/$p.out" || { head -c 900 "$D/$p.out"; echo "BAD  $p"; exit 1; }
  grep -qx "'code_computes' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$D/$p.out" || { head -c 900 "$D/$p.out"; echo "BAD  $p"; exit 1; }
  echo "$k" > "$D/$p.key"
  echo "ok   $p: code computes $N.m$(sed -n 's/^\(.*: \)\?\(work memory: .*\)/, \2 for every input/p' "$D/$p.out")$([ ! -f "$D/room/${p}_room.txt" ] || echo ", no list gets over the limit${E:+ if $E}") [$(($(date +%s) - s)) s]"; }
export -f one
# the sizes of a program's lists: its own file here, or else room.py's, if it is in Shelf.lean
rm -rf "$D/room"; mkdir "$D/room"; cp "$H"/*_room.txt "$D/room/"; { sed -n 's/^  ⟨"\(.*\)", \([^ ]*\), .*/\1 \2/p' "$H/../proofs/Shelf.lean"; echo glob Glob.m; } | while read -r p m; do [ -f "$D/room/${p}_room.txt" ] || "$H/room.py" $p "$O/w/$p.lean" $m > "$D/room/${p}_room.txt"; done
echo ${ONLY:-$(sed -n 's/^  ⟨"\(.*\)", .*/\1/p' "$H/../proofs/Shelf.lean") parse glob} | tr ' ' '\n' | xargs -P ${JOBS:-2} -I{} bash -c 'one {}'

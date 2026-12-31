#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# x86.sh OUT CHK NANO: for step, paint and desk the theorem `on_x86`: the code that nano's compiler for x86-64 gives for the text, started as described on Kraken's model of the processor, ends with what our Lean function says. As ../code/run.sh and ../code/x86.sh do it for the tools, with their files.
# OUT: made by build.sh, CHK: by check.sh. NANO: a worktree at cdec48c6; its proof tool and its theorem for x86-64 are built if they are not (half an hour). Kraken (MIT) at NANO/../deps/kraken, at 120924f904a2c541a446c2cd898a24b44c0181a7: read only. ONLY="step": this one only
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport; K=$G/../../../deps/kraken J=$G/join/x86; export R=$H/../code D=$O/x86; mkdir -p "$D"
. "$(dirname "$0")/commits.sh"; nano_at "$G"; kraken_at "$K"
P=$(lean --print-prefix); export ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain")
(cd "$G" && lake build ProofGen NoStop Nano.Main.TopOn > "$D/tool.log" 2>&1) || { tail -5 "$D/tool.log"; exit 1; }; (cd "$J" && lake build > "$D/join.log" 2>&1) || { tail -5 "$D/join.log"; exit 1; }
export LEAN_PATH=$D:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$P/lib/lean
own() { lean --tstack=400000 -DmaxRecDepth=100000 -o $1.olean $1.lean > $1.log 2>&1 || { tail -20 $1.log; echo "BAD  $1"; exit 1; }; }
cd "$D"; cp "$L"/Program{Step,Paint,Desk}.lean .; for f in Same Space Grow Keep Reads; do sed 's/^import Grow$/import TGrow/' "$R/$f.lean" > T$f.lean; done; cp "$R/Sem86.lean" BSem86.lean; sed 's/^import Prelude$/import Nano.Main.Prelude/' "$L/ProgramTree.lean" > ProgramTree.lean      # the same definitions, over nano's own copy of its prelude. T and B: so that Joined.lean can stand on these and on the files of base.sh together
for f in TSame TSpace TGrow TKeep TReads BSem86 ProgramTree ProgramStep ProgramPaint ProgramDesk; do own $f; done
one() { set -euo pipefail; t=$1 N=$2; s=$(date +%s); mkdir -p "$D/$t.d"
  [ "$t" = paint ] && { export NANO_TEXT=skip; S="_if_read NanoUser.nano.reads" T=Text; } || S= T=P
  # as nano's prove.sh does it, with a namespace of its own around `NanoUser`: so all three can stand in one file
  cd "$D/$t.d"; U=X86$N.NanoUser; { echo "import ProofGen"; echo "namespace $U"; cat "$O/w/$t.lean"; echo; echo "end $U"; echo "namespace $U"; echo "nano_prove check \"$O/w/$t.lean\""; } > P_$t.lean
  lean --tstack=400000 -DElab.async=false -DmaxRecDepth=100000 -o P_$t.olean P_$t.lean > prove.log 2>&1 && grep -q "nano_prove ok" prove.log && ! grep -q "PANIC\|out of bounds" prove.log || { grep -a "error\|PANIC" prove.log | head -5; echo "BAD  $t"; exit 1; }
  if [ $T = Text ]; then printf 'import P_%s\nimport TReads\ntext_is_read %s.nano "%s"\n' $t $U "$O/w/$t.lean" > Text_$t.lean; LEAN_PATH=$LEAN_PATH:. lean --tstack=400000 -DmaxRecDepth=100000 -DmaxHeartbeats=0 -DElab.async=false -o Text_$t.olean Text_$t.lean || { echo "BAD  $t: its text"; exit 1; }; fi
  cd "$D"
  "$R/room.py" $t "$O/w/$t.lean" $N.m > "$D/$t.room"
  cat > "$D/End_$t.lean" <<X
import Program${t^}
import ${T}_$t
import TSame
import TSpace
import TGrow
import TKeep
import BSem86
import Nano.Expr.Chk
import X86Join
same $U $N m
namespace X86$N
theorem code_computes : Trial.CodeComputesLoaded NanoUser.nano.src $N.m := NanoUser.m.same ▸ NanoUser.nano.correct_loaded$S
text_is $U.nano.src "$O/w/$t.lean"
work_memory_of $U.nano
$(tail -n +2 "$D/$t.room")
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
/-- **the code for $t computes \`$N.m\` on x86-64**, if the output is not over nano's limit for lists: desk/proofs/Checked.lean says that it never is -/
theorem on_x86 (code : CompiledA) (input : List UInt8) (start : x86K.State) (call : Call) (compiled : X86K.compileNanoX86 (SrcC.mk NanoUser.nano.src) = some code)
    (started : StartCorrect x86K start call code.code input) (mapped : LoaderMaps X86Executable X86Writable start call code.code)
    (small : input.length ≤ 2 ^ 20) (out : ($N.m input).length ≤ 2 ^ 21) (memory : 33555255 ≤ call.workLength) (fits : ($N.m input).length ≤ call.outputLength) : ∃ finish, Finishes x86K start call ($N.m input) finish :=
  code_computes x86K X86Executable X86Writable X86K.compileNanoX86 X86K.C_correct_release_x86K code input start call ⟨compiled, ${t}_fits input small out, started, mapped, by rw [Space.gen_space compiled]; exact Nat.le_trans (NanoUser.nano.work_memory input) (Nat.le_trans (by decide) memory), fits⟩
/-- **its part of \`Bytes.Meant\`** (desk/base/x86/OnX86.lean): what this text means. The base gives 384 MiB of work memory, the code needs less than 34 -/
theorem means (comp : CompiledA) (made : X86K.compileNanoX86 (SrcC.mk NanoUser.nano.src) = some comp) (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (out : ($N.m x).length ≤ 2 ^ 21) : Bytes.semOf NanoUser.nano.src comp x = some ($N.m x) := by
  have := Bytes.gives_all NanoUser.nano.computes NanoUser.nano.reads hx (${t}_fits x hx out) (by rw [Space.gen_space made]; exact Nat.le_trans (NanoUser.nano.work_memory x) (by decide)); rwa [NanoUser.m.same] at this
end X86$N
#print axioms X86$N.on_x86
#print axioms X86$N.means
X
  LEAN_PATH=$LEAN_PATH:$D/$t.d lean --tstack=400000 -DmaxRecDepth=100000 -o "End_$t.olean" "End_$t.lean" > "$D/$t.out" 2>&1 || { head -c 1500 "$D/$t.out"; echo "BAD  $t"; exit 1; }
  [ "$(grep -cx "'X86$N.\(on_x86\|means\)' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$D/$t.out")" = 2 ] || { head -c 900 "$D/$t.out"; echo "BAD  $t"; exit 1; }
  echo "ok   $t: on_x86, means [$(($(date +%s) - s)) s]"; }
export -f one
for p in step:Step paint:Paint desk:Loop; do [ -z "${ONLY:-}" ] || [[ " $ONLY " = *" ${p%:*} "* ]] || continue; echo ${p/:/ }; done | xargs -P ${JOBS:-1} -L 1 bash -c 'one "$0" "$1"'

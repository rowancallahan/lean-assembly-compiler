#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# x86.sh OUT GREEN: after run.sh. For each program the theorem `on_x86`: started as described on Kraken's model of x86-64, the code that nano's compiler for x86-64 gives for our text ends with what our Lean function says; and `gives`, which code/System.lean wants of it.
# Kraken (MIT) must lie at GREEN/../deps/kraken, at the commit below; nano's proof for it is built here if it is not (30 minutes of processor time). It is read only, nothing of it is copied. ONLY and JOBS as for run.sh.
set -euo pipefail
export D=$(cd "$1/code" && pwd) G=$(cd "$2" && pwd)/Testing/trialexport H=$(cd "$(dirname "$0")" && pwd); K=$G/../../../deps/kraken; J=$G/join/x86
[ "$(git -C "$G" rev-parse HEAD)" = cda6fcdf858504916394ed47fea22effc7cde2bc ] && git -C "$G" diff --quiet HEAD
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && git -C "$K" diff --quiet HEAD
P=$(lean --print-prefix); export PATH=$P/bin:$PATH ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain"); (cd "$J" && lake build > "$D/x86.log" 2>&1) || { tail -5 "$D/x86.log"; exit 1; }
export LEAN_PATH=$D:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$P/lib/lean
lean -o "$D/Sem86.olean" "$H/Sem86.lean"
one() { set -euo pipefail; p=$1; N=$(cat "$D/$p.d/name"); s=$(date +%s)
  A="(started : StartCorrect x86K start call code.code input) (mapped : LoaderMaps X86Executable X86Writable start call code.code)"
  if [ $p = step ] || [ $p = drive ]; then T="(text : ExprSpec.emitXs NanoUser.nano.src = .ok NanoUser.nano.table)" C="(capacity : NoCap NanoUser.nano.src input)" M="spaceC NanoUser.nano.src input" U="code_computes text" cap=capacity mem=memory R=text
  else T= R=NanoUser.nano.reads M=33554807 U=code_computes mem="Nat.le_trans (NanoUser.nano.work_memory input) (Nat.le_trans (by decide) memory)"
    if [ -f "$H/${p}_room.txt" ]; then C="(small : input.length ≤ $([ $p = path ] && echo '2 ^ 17' || echo '2 ^ 20'))" cap="${p}_fits input small"; else C="(capacity : NoCap NanoUser.nano.src input)" cap=capacity; fi; fi
  cat > "$D/x86_$p.lean" <<X
import End_$p
import Sem86
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
/-- **the code for $p computes \`$N.m\` on x86-64** -/
theorem on_x86 $T (code : CompiledA) (input : List UInt8) (start : x86K.State) (call : Call) (compiled : X86K.compileNanoX86 (SrcC.mk NanoUser.nano.src) = some code)
    $A
    $C (memory : $M ≤ call.workLength) (fits : ($N.m input).length ≤ call.outputLength) : ∃ finish, Finishes x86K start call ($N.m input) finish :=
  $U x86K X86Executable X86Writable X86K.compileNanoX86 X86K.C_correct_release_x86K code input start call ⟨compiled, $cap, started, mapped, by rw [Space.gen_space compiled]; exact $mem, fits⟩
/-- **what the code for $p gives is what \`$N.m\` says**: its part of \`Bytes.Meant\` in code/System.lean -/
theorem gives $T (comp : CompiledA) (x l : List UInt8) (h : Bytes.semOf NanoUser.nano.src comp x = some l) : l = $N.m x := by
  rw [← NanoUser.m.same]; exact Bytes.gives_of NanoUser.nano.computes $R h
#print axioms on_x86
#print axioms gives
X
  cd "$D"; LEAN_PATH=$LEAN_PATH:$D/$p.d lean x86_$p.lean > "$D/x86_$p.out" 2>&1 || true
  [ "$(cat "$D/x86_$p.out")" = "$(printf "'%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" on_x86 gives)" ] || { head -c 1500 "$D/x86_$p.out"; echo "BAD  $p"; exit 1; }
  echo "ok   $p: on_x86, gives [$(($(date +%s) - s)) s]"; }
export -f one
echo ${ONLY:-cat echo once fat list path pixels wc head tail sort grep dir tree swap drive step} | tr ' ' '\n' | xargs -P ${JOBS:-2} -I{} bash -c 'one {}'

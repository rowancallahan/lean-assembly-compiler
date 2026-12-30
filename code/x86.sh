#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# x86.sh OUT GREEN: after run.sh. For each program the theorem `on_x86`: started as described on Kraken's model of x86-64, the code that nano's compiler for x86-64 gives for our text ends with what our Lean function says; and `field`, the statement that `Meant` in code/System.lean has for it, taken from there.
# Kraken (MIT) must lie at GREEN/../deps/kraken, at the commit below; nano's proof for it is built here if it is not (30 minutes of processor time). It is read only, nothing of it is copied. ONLY and JOBS as for run.sh.
set -euo pipefail
export D=$(cd "$1/code" && pwd) G=$(cd "$2" && pwd)/Testing/trialexport H=$(cd "$(dirname "$0")" && pwd); K=$G/../../../deps/kraken; J=$G/join/x86
[ "$(git -C "$G" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$G" diff --quiet HEAD
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && git -C "$K" diff --quiet HEAD
P=$(lean --print-prefix); export PATH=$P/bin:$PATH ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain"); (cd "$J" && lake build > "$D/x86.log" 2>&1) || { tail -5 "$D/x86.log"; exit 1; }
export LEAN_PATH=$D:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$P/lib/lean
(cd "$H" && lean -o "$D/Sem86.olean" Sem86.lean)
one() { set -euo pipefail; p=$1; N=$(cat "$D/$p.d/name"); s=$(date +%s)
  A="(started : StartCorrect x86K start call code.code input) (mapped : LoaderMaps X86Executable X86Writable start call code.code)"
  if [ -f "$H/${p}_room.txt" ]; then C="(small : input.length ≤ $([ $p = path ] && echo '2 ^ 17' || echo '2 ^ 20'))" cap="${p}_fits input small"
    E=$(sed -n 's/.*_fits .*(out : \(.*\)) : .*NoCap.*/\1/p' "$H/${p}_room.txt" 2> /dev/null | sed "s/) (few : .*//; s/\bx\b/input/g; s/(\([A-Za-z]*\.\)*m input)/($N.m input)/")      # what else the room wants
    if [ -n "$E" ]; then C="$C (out : $E)" cap="$cap out"; w=" out"; else w=; fi; [ $p != sort ] || { C="$C (few : (input.drop 1).count 10 ≤ 100000)" cap="$cap few" w="$w few"; }; else C="(capacity : NoCap NanoUser.nano.src input)" cap=capacity; fi
  # its field of `Meant`, word for word from System.lean, and its number, which must be its place in base.lean's list
  F=$(sed -n '/^structure Meant/,/^theorem/p' "$H/System.lean" | sed -n "s/^  $p : //p"); [ -n "$F" ]; k=$(sed 's/.*(src \([0-9]*\)).*/\1/' <<< "$F"); [ "$(sed -n 's/^def names .*:= \[\(.*\)\]$/\1/p' "$H/../start/base.lean" | tr -d '" ' | cut -d, -f$((k + 1)))" = $p ] || { echo "BAD  $p: its place"; exit 1; }
  F2=$(sed -n '/^structure Meant/,/^theorem/p' "$H/System.lean" | sed -n "s/^  $p' : //p"); T="on_x86 gives field${F2:+ answers}"      # and the second one
  cat > "$D/x86_$p.lean" <<X
import End_$p
import Sem86
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
/-- **the code for $p computes \`$N.m\` on x86-64** -/
theorem on_x86 (code : CompiledA) (input : List UInt8) (start : x86K.State) (call : Call) (compiled : X86K.compileNanoX86 (SrcC.mk NanoUser.nano.src) = some code)
    $A
    $C (memory : 33555255 ≤ call.workLength) (fits : ($N.m input).length ≤ call.outputLength) : ∃ finish, Finishes x86K start call ($N.m input) finish :=
  code_computes x86K X86Executable X86Writable X86K.compileNanoX86 X86K.C_correct_release_x86K code input start call ⟨compiled, $cap, started, mapped, by rw [Space.gen_space compiled]; exact Nat.le_trans (NanoUser.nano.work_memory input) (Nat.le_trans (by decide) memory), fits⟩
/-- **what the code for $p gives is what \`$N.m\` says**: its part of \`Bytes.Meant\` in code/System.lean -/
theorem gives (comp : CompiledA) (x l : List UInt8) (h : Bytes.semOf NanoUser.nano.src comp x = some l) : l = $N.m x := by
  rw [← NanoUser.m.same]; exact Bytes.gives_of NanoUser.nano.computes NanoUser.nano.reads h
open Bytes in
/-- the field of \`Meant\` itself, if this is the text -/
theorem field (src : Nat → List UInt8) (comp : Nat → CompiledA) (this : src $k = NanoUser.nano.src) : $F := by
  rw [this]; exact fun x l h => gives _ x l h
$([ -z "$F2" ] || cat <<Y
open Bytes in
/-- **$p gives up only if its output is over nano's limit, or never**: the other field of \`Meant\` -/
theorem answers (src : Nat → List UInt8) (comp : Nat → CompiledA) (this : src $k = NanoUser.nano.src) : $F2 := by
  rw [this]; intro made x hx out$([ $p != sort ] || echo ' few'); rw [gives_all NanoUser.nano.computes NanoUser.nano.reads hx (${p}_fits x $([ $p = path ] && echo out || echo hx)$w) (by rw [Space.gen_space made]; exact Nat.le_trans (NanoUser.nano.work_memory x) (by decide))]; exact Option.some_ne_none _
Y
)
$(for t in $T; do echo "#print axioms $t"; done)
X
  cd "$D"; LEAN_PATH=$LEAN_PATH:$D/$p.d lean x86_$p.lean > "$D/x86_$p.out" 2>&1 || true
  [ "$(cat "$D/x86_$p.out")" = "$(printf "'%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" $T)" ] || { head -c 1500 "$D/x86_$p.out"; echo "BAD  $p"; exit 1; }
  echo "ok   $p: ${T// /, } [$(($(date +%s) - s)) s]"; }
export -f one
echo ${ONLY:-cat echo once fat list path pixels wc head tail sort grep hex dir tree sha256sum strings cmp du help swap drive step} | tr ' ' '\n' | xargs -P ${JOBS:-2} -I{} bash -c 'one {}'

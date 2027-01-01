#!/bin/bash
# TRIAL: join.sh riscv|arm|x86 USER.lean [OUTDIR]: the theorem about a user's own `m` on the real machine model, checked by Lean's kernel: OUTDIR/OnMachine.lean.
# Needs `lake build` in the folder riscv, arm or x86 first (the models: see its lakefile.toml). Any failure is a non-zero exit.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=$1; U=$(readlink -f "$2"); N=$(basename "$U" .lean); O=${3:-$PWD/$N.$T}; mkdir -p "$O"; O=$(readlink -f "$O"); D=$H/../../../../deps
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$H/../lean-toolchain")}   # in a folder without lean-toolchain elan would take the machine's default Lean, or none
case $T in
  riscv) J=RiscvJoin M=riscv NAME=RISC-V COMP=compileC THM=NanoMain.C_correctLO OUTC=NanoMain.C_outcomeO LD= LDA= C=nano.correct
    DEPS=$D/sail-riscv-lean-435/.lake/build/lib/lean:$H/riscv/.lake/packages/Sail/.lake/build/lib/lean;;
  arm) J=ArmJoin M=armDM NAME=ARM COMP=compileNano THM=Proven.Apc.Blocks.C_correct_native_release_armDM OUTC=Proven.Apc.Blocks.C_outcome_native_release_armDM
    LD="ArmDMExecutable ArmDMWritable" LDA=" loaded" C=nano.correct_loaded DEPS=$D/code-verification/arm64-semantics/Arm64/.lake/build/lib/lean;;
  x86) J=X86Join M=x86K NAME=x86-64 COMP=X86K.compileNanoX86 THM=X86K.C_correct_release_x86K OUTC=X86K.C_outcome_release_x86K
    LD="X86Executable X86Writable" LDA=" loaded" C=nano.correct_loaded DEPS=$D/kraken/.lake/build/lib/lean;;
  *) echo "usage: join.sh riscv|arm|x86 USER.lean [OUTDIR]" >&2; exit 2;;
esac
[ -f "$H/$T/.lake/build/lib/lean/$J.olean" ] || { echo "first: cd $H/$T && lake build" >&2; exit 2; }
export PGLIB=$H/$T/.lake/build/lib/lean:$DEPS
NORUN=${NORUN-1} "$H/../prove.sh" gen "$U" "$O" > "$O/prove.out" || { cat "$O/prove.out" >&2; exit 1; }
grep -q "nano_prove ok: NanoUser.nano.correct;" "$O/prove.log"
NAT=0; if grep -q "; MODE nat" "$O/prove.log"; then NAT=1; [ $C = nano.correct_loaded ] || C=nano.correct.1; fi
L=; [ -z "$LD" ] || L="
    (loaded : LoaderMaps $LD start call code.code)"
{ cat <<X
import P_$N
import $J
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace NanoUser

/-- the code nano makes from \`nano.src\` (= $N.nano) computes \`m\`, on $NAME -/
theorem m_on_$T (code : CompiledA) (input : List UInt8) (start : $M.State) (call : Call)
    (compiled : $COMP (SrcC.mk nano.src) = some code)
    (started : StartCorrect $M start call code.code input)$L
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap nano.src input)
    (numbers : UsesNat nano.src = true → NoBig nano.src input)
    (fits : (m input).length ≤ call.outputLength) :
    ∃ finish, Finishes $M start call (m input) finish :=
  Trial.on_$T $C code input start call compiled started$LDA memory capacity numbers fits
X
[ $NAT = 0 ] || cat <<X

/-- every correctly started run stops visibly or ends with exactly \`m input\` -/
theorem m_on_${T}_or_stops (code : CompiledA) (input : List UInt8) (start : $M.State) (call : Call)
    (compiled : $COMP (SrcC.mk nano.src) = some code)
    (started : StartCorrect $M start call code.code input)$L :
    ((call.workLength < memoryNeeded code input) ∧ (∃ finish, StopsWith $M oomFlag start call finish)) ∨
    ((¬ NoBig nano.src input) ∧ (∃ finish, StopsWith $M bigStatus start call finish)) ∨
    ((¬ NoCap nano.src input) ∧ (∃ finish, StopsWith $M capStatus start call finish)) ∨
    (((m input).length ≤ call.workLength / 8) ∧
      (((m input).length ≤ call.outputLength) → (∃ finish, EndsWith $M start call (m input) finish))) :=
  Trial.on_${T}_or_stops nano.correct.2 code input start call compiled started$LDA
X
echo; echo "end NanoUser"; } > "$O/OnMachine.lean"
cd "$O"; { cat OnMachine.lean; echo "#print axioms NanoUser.m_on_$T"; echo "#print axioms $THM"; [ $NAT = 0 ] || { echo "#print axioms NanoUser.m_on_${T}_or_stops"; echo "#print axioms $OUTC"; }; } > ax.lean
LEAN_PATH=.:$PGLIB:$(lean --print-prefix)/lib/lean lean --tstack=400000 ax.lean > ax.log 2>&1 || { cat ax.log >&2; echo "FAIL: OnMachine.lean" >&2; exit 1; }
# the program's theorems may use no axiom that the compiler's theorem does not use
python3 -I - ax.log "$T" "$THM" $((2 + 2 * NAT)) <<'P'
import re, sys
a = [set(x.replace('\n', ' ').replace(' ', '').split(',')) for x in re.findall(r"depends on axioms: \[(.*?)\]", open(sys.argv[1]).read(), re.S)]; assert len(a) == int(sys.argv[4]), open(sys.argv[1]).read()
for p, c in zip(a[::2], a[1::2]): assert 'sorryAx' not in p | c and p <= c, p - c
print(f'proved: NanoUser.m_on_{sys.argv[2]}; axioms: {len(a[0])}, all of them used by nano\'s own theorem ({sys.argv[3]})')
P
sed -n '/^\/--/,$p' OnMachine.lean

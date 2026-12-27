#!/bin/bash
# TRIAL: join.sh USER.lean [OUTDIR]: the theorem about a user's own `m` on the real RISC-V machine model, checked by Lean's kernel: OUTDIR/OnRiscv.lean.
# Needs `lake build` in this folder first (the Sail model, see lakefile.toml). Any failure is a non-zero exit.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); U=$(readlink -f "$1"); N=$(basename "$U" .lean); O=${2:-$PWD/$N.riscv}; mkdir -p "$O"; O=$(readlink -f "$O"); D=$H/../../../../deps/sail-riscv-lean-435
[ -f "$H/.lake/build/lib/lean/RiscvJoin.olean" ] || { echo "first: cd $H && lake build" >&2; exit 2; }
export PGLIB=$H/.lake/build/lib/lean:$D/.lake/build/lib/lean:$(ls -d "$H"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
NORUN=1 "$H/../prove.sh" gen "$U" "$O" > "$O/prove.out" || { cat "$O/prove.out" >&2; exit 1; }
grep -q "nano_prove ok: NanoUser.nano.correct;" "$O/prove.log"
if grep -q "; MODE nat" "$O/prove.log"; then C=nano.correct.1; else C=nano.correct; fi
{ cat <<L
import P_$N
import RiscvJoin
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace NanoUser

/-- the code nano makes from \`nano.src\` (= $N.nano) computes \`m\`, on RISC-V -/
theorem m_on_riscv (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk nano.src) = some code)
    (started : StartCorrect riscv start call code.code input)
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap nano.src input)
    (fits : (m input).length ≤ call.outputLength) :
    ∃ finish, Finishes riscv start call (m input) finish :=
  Trial.on_riscv $C code input start call compiled started memory capacity fits
L
[ $C = nano.correct ] || cat <<L

/-- every correctly started run stops visibly or ends with exactly \`m input\` -/
theorem m_on_riscv_or_stops (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk nano.src) = some code)
    (started : StartCorrect riscv start call code.code input) :
    ((call.workLength < memoryNeeded code input) ∧ (∃ finish, StopsWith riscv oomFlag start call finish)) ∨
    ((¬ NoCap nano.src input) ∧ (∃ finish, StopsWith riscv capStatus start call finish)) ∨
    (((m input).length ≤ 2 ^ 21) ∧
      (((m input).length ≤ call.outputLength) → (∃ finish, EndsWith riscv start call (m input) finish))) :=
  Trial.on_riscv_or_stops nano.correct.2 code input start call compiled started
L
echo; echo "end NanoUser"; } > "$O/OnRiscv.lean"
cp "$O/OnRiscv.lean" "$O/ax.lean"; printf '#print axioms NanoUser.m_on_riscv\n#print axioms NanoMain.C_correctLO\n' >> "$O/ax.lean"
cd "$O"; LEAN_PATH=.:$PGLIB:$(lean --print-prefix)/lib/lean lean --tstack=400000 ax.lean > ax.log 2>&1 || { cat ax.log >&2; echo "FAIL: OnRiscv.lean" >&2; exit 1; }
# the program's theorem may use no axiom that the compiler theorem does not use
python3 -I - ax.log <<'P'
import re, sys
a = [set(x.replace('\n', ' ').replace(' ', '').split(',')) for x in re.findall(r"depends on axioms: \[(.*?)\]", open(sys.argv[1]).read(), re.S)]; assert len(a) == 2, open(sys.argv[1]).read()
assert 'sorryAx' not in a[0] | a[1] and a[0] <= a[1], a[0] - a[1]
print(f'proved: NanoUser.m_on_riscv; axioms: {len(a[0])}, all of them used by nano\'s own RISC-V theorem (NanoMain.C_correctLO)')
P
sed -n '/^\/--/,$p' OnRiscv.lean

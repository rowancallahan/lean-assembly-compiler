#!/bin/bash
# checks RightOrStopsRV.lean.proposal without the Sail model: `riscv`, `compileC` and the two theorems about them become parameters of the same types
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d)/T.lean; export LEAN_PATH=$H/../trialexport/.lake/build/lib/lean
sed 's/^import Nano.Main.RvTop/import Nano.Main.CleanStop/; s/^namespace RightOrStopsRV/&\nvariable {riscv : Machine} {compileC : SrcC → Option CompiledA} (C_outcomeO : CompileOutcome riscv (fun _ _ _ _ => True) compileC) (C_correctLO : CompileCorrect riscv compileC)\ninclude C_outcomeO C_correctLO/' "$H/RightOrStopsRV.lean.proposal" > $T
echo '#print axioms RightOrStopsRV.nat_prog_rv' >> $T; lean $T && echo "the proposal's proofs check"

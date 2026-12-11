/- JointCloseRV: `Joint.nano_theorem` on the Sail RISC-V machine (`Proven.Top.riscv`, Spec/RiscvMachine.lean) with the
compiler `NanoMain.compileC` and `H := NanoMain.C_correctLO` (Nano/Main/RvTop.lean). Built only by the ROOT package
(lakefile.toml, lib JointRV: it needs the Sail RV model, ../deps/sail-riscv-lean-435), not by Main/lakefile*.toml.
AXIOMS: not the 3 standard ones alone. `riscv` is the Sail model, which declares axioms of its own (float primitives,
reservations, platform hooks); `nano_theorem_rv` depends on exactly the axioms of `C_correctLO`
(Testing/scripts/review_axioms.txt), checked by main_checks.sh step `rv`. -/
import Joint
import Nano.Main.RvTop

namespace JointCloseRV
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on Sail RISC-V** (`Joint.nano_theorem` with `compileC` on `riscv`) -/
theorem nano_theorem_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.riscv startState call out finishState)) :=
  nano_theorem V Proven.Top.riscv compileC C_correctLO src o pre envPre h

end JointCloseRV

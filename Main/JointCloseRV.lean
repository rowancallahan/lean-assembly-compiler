/- JointCloseRV: `Joint.nano_theorem` on the Sail RISC-V machine (`Proven.Top.riscv`, Spec/RiscvMachine.lean) with the
compiler `NanoMain.compileC` and `H := NanoMain.C_correctLO` (Nano/Main/RvTop.lean). Built only by the ROOT package
(lakefile.toml, lib JointRV: it needs the Sail RV model, ../deps/sail-riscv-lean-435), not by Main/lakefile*.toml.
AXIOMS: not the 3 standard ones alone. `riscv` is the Sail model, which declares axioms of its own (float primitives,
reservations, platform hooks); `nano_theorem_rv` depends on exactly the axioms of `C_correctLO`
(Testing/scripts/review_axioms.txt), checked by main_checks.sh step `rv`. -/
import Joint
import CleanStop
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

/-! ## Runs that stop (the companions of the headline; generic: Main/CleanStop.lean) -/

/-- **the capacity stop on Sail RISC-V** (`Joint.nano_stop_capacity`): enough work memory, and the reference semantics stops
at the buffer capacity: the run returns with status −2, output length 0, and only the work block changed -/
theorem nano_stop_capacity_rv (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.riscv.State) (call : Call)
    (h : (compileC (SrcC.mk src) = some compiled) ∧ (¬ NoCap src input) ∧
      (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    ∃ finishState, StopsWith Proven.Top.riscv capStatus startState call finishState :=
  nano_stop_capacity Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO
    src compiled input startState call ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩

/-- **the memory stop on Sail RISC-V** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −1,
output length 0, and only the work block changed -/
theorem nano_stop_memory_rv (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.riscv.State) (call : Call)
    (h : (compileC (SrcC.mk src) = some compiled) ∧
      (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
      (call.workLength < memoryNeeded compiled input)) :
    ∃ finishState, StopsWith Proven.Top.riscv oomFlag startState call finishState :=
  nano_stop_memory Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO
    src compiled input startState call ⟨h.1, h.2.1, trivial, h.2.2⟩

/-- **every run on Sail RISC-V** (`Joint.nano_outcome`): a clean stop with status −1, a clean stop with status −2, or the
output main denotes (in the output block when it fits; an output that does not fit is the one open case) -/
theorem nano_outcome_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith Proven.Top.riscv oomFlag startState call finishState)) ∨
        ((¬ NoCap src input) ∧ (∃ finishState, StopsWith Proven.Top.riscv capStatus startState call finishState)) ∨
        (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.workLength / 8) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, EndsWith Proven.Top.riscv startState call out finishState))) :=
  let ⟨S, hS⟩ := nano_outcome V Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO src o pre envPre h
  ⟨S, fun compiled input s call hr => hS compiled input s call ⟨hr.1, hr.2, trivial⟩⟩

/-- **the right answer or a visible stop on Sail RISC-V** (`Joint.nano_outcome_full`): with an output block of at least an
eighth of the work block, every correctly started run ends with the output main denotes, or stops cleanly with status −2 or −1 -/
theorem nano_outcome_full_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (call.workLength / 8 ≤ call.outputLength)) →
        ∃ finishState,
          (∃ out : List UInt8, (S.MainDenotes input out) ∧
            (EndsWith Proven.Top.riscv startState call out finishState)) ∨
          (StopsWith Proven.Top.riscv capStatus startState call finishState) ∨
          (StopsWith Proven.Top.riscv oomFlag startState call finishState) :=
  let ⟨S, hS⟩ := nano_outcome_full V Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO src o pre envPre h
  ⟨S, fun compiled input s call hr => hS compiled input s call ⟨hr.1, hr.2.1, trivial, hr.2.2⟩⟩

end JointCloseRV

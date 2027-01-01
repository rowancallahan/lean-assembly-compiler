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
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on Sail RISC-V** (`Joint.nano_theorem` with `compileC` on `riscv`).  There is no assumption that no list is full: with enough work memory
none is (`never_full_rv`) -/
theorem nano_theorem_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.riscv startState call out finishState)) := by
  obtain ⟨S, hS⟩ := nano_theorem V Proven.Top.riscv compileC C_correctLO src o pre h
  exact ⟨S, fun compiled input s call a => hS compiled input s call ⟨a.1, fun p hp => never_full_rv src compiled input s call ⟨a.1, a.2.2.1, trivial, a.2.2.2⟩ p hp (noBig_of a.2.1 p hp), a.2⟩⟩

/-- the former statement, with the assumption `NoCap` -/
theorem nano_theorem_rv_noCap (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.riscv startState call out finishState)) :=
  let ⟨S, hS⟩ := nano_theorem_rv V src o pre h
  ⟨S, fun compiled input s call a => hS compiled input s call ⟨a.1, a.2.2⟩⟩

/-! ## Runs that stop (the companions of the headline; generic: Main/CleanStop.lean) -/

/-- **the memory stop on Sail RISC-V** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −12,
output length 0, and only the work block changed -/
theorem nano_stop_memory_rv (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.riscv.State) (call : Call)
    (h : (compileC (SrcC.mk src) = some compiled) ∧
      (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
      (call.workLength < memoryNeeded compiled input)) :
    ∃ finishState, StopsWith Proven.Top.riscv oomFlag startState call finishState :=
  nano_stop_memory Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO
    src compiled input startState call ⟨h.1, h.2.1, trivial, h.2.2⟩

/-- **the stop at a large number on Sail RISC-V** (`Joint.nano_stop_big`): a `Nat` reaches 2^64 on this input: the run returns with status −75,
output length 0, and only the work block changed -/
theorem nano_stop_big_rv (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.riscv.State) (call : Call)
    (h : (compileC (SrcC.mk src) = some compiled) ∧ (¬ NoBig src input) ∧
      (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    (UsesNat src = true) ∧ (∃ finishState, StopsWith Proven.Top.riscv bigStatus startState call finishState) :=
  nano_stop_big Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO
    src compiled input startState call ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩

/-- **every run on Sail RISC-V** (`Joint.nano_outcome_nf`): a clean stop with status −12 (too little work memory) or −75 (a `Nat` reaches 2^64), or the
output main denotes: in the output block if it fits, else a clean stop with status −34 -/
theorem nano_outcome_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith Proven.Top.riscv oomFlag startState call finishState)) ∨
        ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith Proven.Top.riscv bigStatus startState call finishState)) ∨
        (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith Proven.Top.riscv roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith Proven.Top.riscv startState call out finishState)))) :=
  let ⟨S, hS⟩ := nano_outcome_nf V Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO never_full_rv src o pre h
  ⟨S, fun compiled input s call hr => hS compiled input s call ⟨hr.1, hr.2, trivial⟩⟩

/-- **the right answer or a visible stop on Sail RISC-V** (`Joint.nano_outcome_full_nf`): every correctly started run ends with the output main denotes,
or stops cleanly, with status −34 if that output is longer than its block, with status −75 if a `Nat` reaches 2^64, else with status −12 -/
theorem nano_outcome_full_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input)) →
        ∃ finishState,
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.outputLength) ∧ (EndsWith Proven.Top.riscv startState call out finishState)) ∨
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (call.outputLength < out.length) ∧ (StopsWith Proven.Top.riscv roomStatus startState call finishState)) ∨
          ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (StopsWith Proven.Top.riscv bigStatus startState call finishState)) ∨
          (StopsWith Proven.Top.riscv oomFlag startState call finishState) :=
  let ⟨S, hS⟩ := nano_outcome_full_nf V Proven.Top.riscv (fun _ _ _ _ => True) compileC C_outcomeO never_full_rv src o pre h
  ⟨S, fun compiled input s call hr => hS compiled input s call ⟨hr.1, hr.2, trivial⟩⟩

end JointCloseRV

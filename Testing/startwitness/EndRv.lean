/- Testing/startwitness/EndRv: the premises of the RISC-V theorems about nano's compiler that speak of the machine's
state, met together.
* `rv_premises`: for every text that `compileC` accepts and every input, if code, input, output block and the work
  memory the run needs fit into the RAM, there is a start state and a call with all of them.
* `rv_headline_applies`: `JointCloseRV.nano_theorem_rv` used with such a state.
* `ex1_runs`: a real small program (`Nano/Tests/AuditWitness.lean`, `ex1`) on input [5], from a start state that is
  built here.  One hypothesis is left, `hy`: the parser's run, checked only natively (Nano/Tests/MainWitness.lean). -/
import Riscv
import JointCloseRV
import Nano.Tests.AuditWitness

namespace StartWitness
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven Proven.Top
  Proven.Top.Alloc Joint
universe w

theorem rv_premises (src : SrcC) (compiled : CompiledA) (input : List UInt8) (outputLength : Nat)
    (compiles : compileC src = some compiled) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 31) compiled.code input outputLength (memoryNeeded compiled input)) :
    ∃ (s : riscv.State) (call : Call), (compileC src = some compiled) ∧
      (StartCorrect riscv s call compiled.code input) ∧ (memoryNeeded compiled input ≤ call.workLength) ∧
      call.outputLength = outputLength := by
  obtain ⟨s, call, h, ho, hw⟩ := riscv_start_exists _ _ _ _ small fit
  exact ⟨s, call, compiles, h, Nat.le_of_eq hw.symm, ho⟩

/-- **the headline theorem on RISC-V is not empty**: whenever its premises about the text and the compiler hold and the
sizes fit, there is a run that it speaks about, and main's output is in the output block at its end (if it is not longer
than the block that was chosen) -/
theorem rv_headline_applies (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre))
    (compiled : CompiledA) (input : List UInt8) (outputLength : Nat)
    (compiles : compileC (SrcC.mk src) = some compiled) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 31) compiled.code input outputLength (memoryNeeded compiled input)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧ ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call compiled.code input ∧
      call.outputLength = outputLength ∧
      ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
        ((out.length ≤ outputLength) → ∃ finish, Finishes riscv s call out finish) := by
  obtain ⟨S, hS⟩ := JointCloseRV.nano_theorem_rv V src o pre h
  obtain ⟨s, call, hc, hs, hm, ho⟩ := rv_premises _ _ _ _ compiles small fit
  obtain ⟨out, hd, hf⟩ := hS compiled input s call ⟨hc, hs, hm⟩
  exact ⟨S, s, call, hs, ho, out, hd, ho ▸ hf⟩

set_option maxRecDepth 100000 in
/-- the code of `ex1` is Gen's output on the words that Nano/Tests/MainWitness gives -/
theorem ex1_code (hy : C.y16 (C.s10 Witness.x2) = Witness.a2) : mC Witness.x2 = C.g41 Witness.x2 Witness.a2 := by
  have d : C.t10 (C.s10 Witness.x2) = C.s10 Witness.x2 := by decide +kernel
  have u : C.u10 Witness.a2 = Witness.a2 := by decide +kernel
  have own : C.o41 Witness.a2 = Witness.a2 := by decide +kernel
  have front : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 Witness.x2)))) = Witness.a2 :=
    ((congrArg (fun w => C.o41 (C.u10 (C.y16 w))) d).trans (congrArg (fun w => C.o41 (C.u10 w)) hy)).trans
      ((congrArg C.o41 u).trans own)
  exact (mC_ne (Witness.w2.2.2 hy)).2.trans (congrArg (C.g41 Witness.x2) front)

set_option maxRecDepth 100000 in
theorem ex1_runs (hy : C.y16 (C.s10 Witness.x2) = Witness.a2) :
    ∃ (s finish : riscv.State) (call : Call), StartCorrect riscv s call (mC Witness.x2) [5] ∧ readMemory (riscv.observe s) call.returnAddress 4 = some [0x13, 0, 0, 0] ∧ RunsTo riscv call.returnAddress s finish ∧
      (riscv.observe finish).register riscv.mapping.status = 0 ∧
      readMemory (riscv.observe finish) call.outputAddress 1 = some (NanoMain.Ex1.m [5]) := by
  have code : (mC Witness.x2).length ≤ 2 ^ 20 := by
    have len : (C.g41 Witness.x2 Witness.a2).length ≤ 2 ^ 20 := by decide +kernel
    rw [ex1_code hy]; exact len
  have m : maxInput = 2 ^ 20 := rfl
  have fit : Fits (2 ^ 31) (mC Witness.x2) [5] 1 2352 := by
    unfold Fits; rw [show ([5] : List UInt8).length = 1 from rfl]; omega
  obtain ⟨s, call, hs, ins, ho, hw⟩ := riscv_return_nop (mC Witness.x2) [5] 1 2352 (by rw [m]; decide) fit
  obtain ⟨finish, run, ok, out⟩ := NanoMain.Audit.ex1_applies_5 hy s call hs (Nat.le_of_eq ho.symm) (Nat.le_of_eq hw.symm)
  exact ⟨s, finish, call, hs, ins, run, ok, out⟩

#print axioms rv_premises
#print axioms rv_headline_applies
#print axioms ex1_runs
end StartWitness

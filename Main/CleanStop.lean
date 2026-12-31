/- CleanStop: **the companions of the headline for runs that stop**, machine-generic.

`Joint.nano_theorem` (Main/Joint.lean) speaks only of runs that do not hit the buffer capacity (`NoCap`) and have
enough work memory. The theorems here speak of the others:
* `nano_stop_capacity`: at the capacity, a clean stop with status −2;
* `nano_stop_memory`: with too little work memory, a clean stop with status −1;
* `nano_outcome`: every correctly started run stops cleanly or ends with the output that main denotes;
* `nano_outcome_full`: the same as one list of ends, each with its state; an output longer than its block is a clean stop with status −3.
`StopsWith`, `EndsWith` and `CompileOutcome` are defined in Nano/Main/CleanStop.lean (a proposal: outside Spec/). `ld` is
the machine's loader contract. Per target: Main/JointCloseRV.lean, JointCloseDM.lean, JointCloseX86.lean. -/
import Joint
import Nano.Main.CleanStop
import Nano.Main.NeverFull

namespace Joint
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc

universe w

/-- a run has only one end: two halted states reached from the same start are equal. So the end that a theorem below
gives is the end the caller sees. -/
theorem end_unique {machine : Machine} {startState end1 end2 : machine.State} (h1 : Runs machine startState end1)
    (n1 : Halted machine end1) (h2 : Runs machine startState end2) (n2 : Halted machine end2) : end1 = end2 := by
  induction h1 with
  | stop =>
    cases h2 with
    | stop => rfl
    | step hs _ => unfold Halted at n1; rw [n1] at hs; cases hs
  | step hs _ ih =>
    cases h2 with
    | stop => unfold Halted at n2; rw [n2] at hs; cases hs
    | step hs' h2' => rw [hs] at hs'; cases hs'; exact ih n1 h2'

/-- a normal end is what the headline calls `Finishes`; its status is 0 or 1, so none of −1, −2 and −3 -/
theorem endsWith_finishes {machine : Machine} {startState finishState : machine.State} {call : Call} {out : List UInt8}
    (h : EndsWith machine startState call out finishState) :
    (Finishes machine startState call out finishState) ∧
      (((machine.observe finishState).register machine.mapping.status = 0) ∨
        ((machine.observe finishState).register machine.mapping.status = 1)) := by
  obtain ⟨r, pc, st, rest⟩ := h
  refine ⟨⟨r, pc, by rw [st]; exact ok_ne_oom out, rest⟩, ?_⟩
  rw [st]; split
  · exact .inr rfl
  · exact .inl rfl

/-- **THE CAPACITY STOP.** If the compiled program is started correctly with enough work memory, and the reference
semantics stops at the buffer capacity on this input (`NoCap` fails), then the run returns to the caller with status −2
and output length 0. It changes no byte outside the work block, so the output block is as before, and it keeps the
kept registers. -/
theorem nano_stop_capacity (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (¬ NoCap src input) ∧
      (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    ∃ finishState, StopsWith machine capStatus startState call finishState := by
  obtain ⟨hc, hcap, hst, hld, hmem⟩ := h
  unfold NoCap at hcap
  simp only [Classical.not_forall] at hcap
  obtain ⟨p, hp, hs⟩ := hcap
  exact ((H src compiled input startState call ⟨hc, hst, hld⟩).2 hmem p hp).1 (Classical.not_not.1 hs)

/-- **THE MEMORY STOP.** If the compiled program is started correctly with less work memory than it needs, then the run
returns to the caller with status −1 and output length 0. It changes no byte outside the work block, so the output
block is as before, and it keeps the kept registers. This holds whether or not the capacity would also be hit. -/
theorem nano_stop_memory (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (h : (compile (SrcC.mk src) = some compiled) ∧
      (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
      (call.workLength < memoryNeeded compiled input)) :
    ∃ finishState, StopsWith machine oomFlag startState call finishState :=
  (H src compiled input startState call ⟨h.1, h.2.1, h.2.2.1⟩).1 h.2.2.2

/-- **EVERY RUN.** If the compiler accepts the source and the prelude fact holds, there is a model `S` of the emitted
program such that every correctly started run does one of three things:
* it has too little work memory, and stops cleanly with status −1;
* it hits the buffer capacity, and stops cleanly with status −2;
* there is an output `out` of at most `workLength / 8` bytes (a list has 8 bytes for a number) that main denotes at the input. If `out` fits the output block,
  the run ends with `out` there and status 0 or 1 (`EndsWith`, `endsWith_finishes`). If not, it stops cleanly with status −3: the output block is as before.
The model, its trust boundary and its uniqueness of outputs are those of `nano_theorem`. -/
theorem nano_outcome (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
        ((¬ NoCap src input) ∧ (∃ finishState, StopsWith machine capStatus startState call finishState)) ∨
        (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith machine roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith machine startState call out finishState)))) := by
  obtain ⟨hemit, hpre⟩ := h
  refine ⟨model_exists V hemit hpre, fun compiled input s call hr => ?_⟩
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hr.2.1.inputSmall (by decide)
  obtain ⟨hroom, hrun⟩ := H src compiled input s call hr
  by_cases hm : call.workLength < memoryNeeded compiled input
  · exact .inl ⟨hm, hroom hm⟩
  obtain ⟨p, ds, st, dm, hp, he, hnd, -, hdm, hmn, hmp, hmr⟩ := emitXs_slice hemit
  obtain ⟨hcap, hok⟩ := hrun (Nat.le_of_not_lt hm) p hp
  rcases hs : Sem κC p input with e | out
  · cases e
    · exact .inr (.inl ⟨fun hn => hn p hp hs, hcap hs⟩)
    · exact absurd hs (sem_not_stuck hp κC input)
  · have hev : Ev (progOf o) [.l input] mainX (.l out) := eval_emit he hnd hin hdm hmn hmp hmr hs
    exact .inr (.inr ⟨out, fun _ hM => (Close.every_model V hemit hpre.ok hM _ _ _).1 input out hev, (hok out hs).1,
      (Nat.lt_or_ge call.outputLength out.length).imp (fun q => ⟨q, (hok out hs).2.2 q⟩) (fun q => ⟨q, (hok out hs).2.1 q⟩)⟩)

/-- **THE RIGHT ANSWER OR A VISIBLE STOP.** Every correctly started run returns to the caller, and either ends with the output that main denotes and status 0 or 1,
or stops cleanly with no output: with status −3 if the output is longer than its block, else with status −2 or −1. No case is left open. -/
theorem nano_outcome_full (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ∃ finishState,
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.outputLength) ∧ (EndsWith machine startState call out finishState)) ∨
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (call.outputLength < out.length) ∧ (StopsWith machine roomStatus startState call finishState)) ∨
          (StopsWith machine capStatus startState call finishState) ∨
          (StopsWith machine oomFlag startState call finishState) := by
  obtain ⟨S, hS⟩ := nano_outcome V machine ld compile H src o pre h
  refine ⟨S, fun compiled input s call hr => ?_⟩
  rcases hS compiled input s call hr with ⟨-, f, hf⟩ | ⟨-, f, hf⟩ | ⟨out, hd, -, ⟨hl, f, hf⟩ | ⟨hl, f, hf⟩⟩
  · exact ⟨f, .inr (.inr (.inr hf))⟩
  · exact ⟨f, .inr (.inr (.inl hf))⟩
  · exact ⟨f, .inr (.inl ⟨out, hd, hl, hf⟩)⟩
  · exact ⟨f, .inl ⟨out, hd, hl, hf⟩⟩

/-! ## Machines whose memory is too small for a full list (`NeverFull`, Nano/Main/NeverFull.lean: a full list has 2 GiB) -/

/-- **every run, where no list can be full**: `nano_outcome` without the case of status −2 -/
theorem nano_outcome_nf (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile) (hN : NeverFull machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
        (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith machine roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith machine startState call out finishState)))) := by
  obtain ⟨S, hS⟩ := nano_outcome V machine ld compile H src o pre h
  refine ⟨S, fun compiled input s call hr => ?_⟩
  by_cases hm : call.workLength < memoryNeeded compiled input
  · exact .inl ⟨hm, nano_stop_memory machine ld compile H src compiled input s call ⟨hr.1, hr.2.1, hr.2.2, hm⟩⟩
  rcases hS compiled input s call hr with x | ⟨x, -⟩ | x
  · exact .inl x
  · exact absurd (hN src compiled input s call ⟨hr.1, hr.2.1, hr.2.2, Nat.le_of_not_lt hm⟩) x
  · exact .inr x

/-- **the right answer or a visible stop, where no list can be full**: `nano_outcome_full` without the case of status −2 -/
theorem nano_outcome_full_nf (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile) (hN : NeverFull machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ∃ finishState,
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.outputLength) ∧ (EndsWith machine startState call out finishState)) ∨
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (call.outputLength < out.length) ∧ (StopsWith machine roomStatus startState call finishState)) ∨
          (StopsWith machine oomFlag startState call finishState) := by
  obtain ⟨S, hS⟩ := nano_outcome_nf V machine ld compile H hN src o pre h
  refine ⟨S, fun compiled input s call hr => ?_⟩
  rcases hS compiled input s call hr with ⟨-, f, hf⟩ | ⟨out, hd, -, ⟨hl, f, hf⟩ | ⟨hl, f, hf⟩⟩
  · exact ⟨f, .inr (.inr hf)⟩
  · exact ⟨f, .inr (.inl ⟨out, hd, hl, hf⟩)⟩
  · exact ⟨f, .inl ⟨out, hd, hl, hf⟩⟩

end Joint

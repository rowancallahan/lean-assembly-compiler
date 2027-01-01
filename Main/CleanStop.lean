/- CleanStop: **the companions of the headline for runs that stop**, machine-generic.

`Joint.nano_theorem` (Main/Joint.lean) speaks only of runs that do not hit the buffer capacity (`NoCap`) and have
enough work memory. The theorems here speak of the others:
* `nano_stop_capacity`: at the capacity, a clean stop with status −105;
* `nano_stop_big`: at a `Nat` of 2^64 or more, a clean stop with status −75;
* `nano_stop_memory`: with too little work memory, a clean stop with status −12;
* `nano_outcome`: every correctly started run stops cleanly or ends with the output that main denotes;
* `nano_outcome_full`: the same as one list of ends, each with its state; an output longer than its block is a clean stop with status −34.
`StopsWith`, `EndsWith` and `CompileOutcome` are defined in Nano/Main/CleanStop.lean (a proposal: outside Spec/). `ld` is
the machine's loader contract. Per target: Main/JointCloseRV.lean, JointCloseDM.lean, JointCloseX86.lean. -/
import Joint
import Nano.Main.CleanStop
import Nano.Main.NeverFull

namespace Joint
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc

universe w

/-- a run arrives at the return address for the first time only once: two states that a run from the same start arrives in are equal. So the end that a theorem below
gives is the end the caller sees. -/
theorem end_unique {machine : Machine} {address : UInt64} {startState end1 end2 : machine.State} (h1 : RunsTo machine address startState end1)
    (h2 : RunsTo machine address startState end2) : end1 = end2 := h1.unique h2

/-- a normal end is what the headline calls `Finishes`; its status is 0, so none of −12, −105 and −34 -/
theorem endsWith_finishes {machine : Machine} {startState finishState : machine.State} {call : Call} {out : List UInt8}
    (h : EndsWith machine startState call out finishState) :
    Finishes machine startState call out finishState := h

/-- **THE CAPACITY STOP.** If the compiled program is started correctly with enough work memory, and the reference
semantics stops at the buffer capacity on this input (`NoCap` fails) and reaches no `Nat` of 2^64, then the run returns to the caller with status −105
and output length 0. It changes no byte outside the work block, so the output block is as before, and it keeps the
kept registers. -/
theorem nano_stop_capacity (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (¬ NoCap src input) ∧
      (UsesNat src = true → NoBig src input) ∧
      (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    ∃ finishState, StopsWith machine capStatus startState call finishState := by
  obtain ⟨hc, hcap, hbig, hst, hld, hmem⟩ := h
  unfold NoCap at hcap
  simp only [Classical.not_forall] at hcap
  obtain ⟨p, hp, hs⟩ := hcap
  exact ((H src compiled input startState call ⟨hc, hst, hld⟩).2 hmem p hp).2.1 (noBig_of hbig p hp) (Classical.not_not.1 hs)

/-- **THE STOP AT A LARGE NUMBER.** If the compiled program is started correctly with enough work memory, and on this input it computes a `Nat` of 2^64 or more
(`NoBig` fails; then the source has `+` or `*` on `Nat`s), then the run returns to the caller with status −75 and output length 0. It changes no byte outside the
work block, so the output block is as before, and it keeps the kept registers. -/
theorem nano_stop_big (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (¬ NoBig src input) ∧
      (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    (UsesNat src = true) ∧ (∃ finishState, StopsWith machine bigStatus startState call finishState) := by
  obtain ⟨hc, hbig, hst, hld, hmem⟩ := h
  refine ⟨Classical.byContradiction fun hu => hbig (noBig_of fun h => absurd h hu), ?_⟩
  unfold NoBig at hbig
  simp only [Classical.not_forall] at hbig
  obtain ⟨p, hp, hs⟩ := hbig
  exact ((H src compiled input startState call ⟨hc, hst, hld⟩).2 hmem p hp).1 (Classical.not_not.1 hs)

/-- **THE MEMORY STOP.** If the compiled program is started correctly with less work memory than it needs, then the run
returns to the caller with status −12 and output length 0. It changes no byte outside the work block, so the output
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
program such that every correctly started run does one of four things:
* it has too little work memory, and stops cleanly with status −12;
* the source adds or multiplies `Nat`s, one of them reaches 2^64 on this input, and it stops cleanly with status −75;
* it hits the buffer capacity, and stops cleanly with status −105;
* there is an output `out` of at most `workLength / 8` bytes (a list has 8 bytes for a number) that main denotes at the input. If `out` fits the output block,
  the run ends with `out` there and status 0 (`EndsWith`, `endsWith_finishes`). If not, it stops cleanly with status −34: the output block is as before.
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
        ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith machine bigStatus startState call finishState)) ∨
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
  by_cases hb : NoBig src input
  rotate_left
  · obtain ⟨hu, hf⟩ := nano_stop_big machine ld compile H src compiled input s call ⟨hr.1, hb, hr.2.1, hr.2.2, Nat.le_of_not_lt hm⟩
    exact .inr (.inl ⟨hu, hb, hf⟩)
  obtain ⟨-, hcap, hok⟩ := hrun (Nat.le_of_not_lt hm) p hp
  rcases hs : Sem κC p input with e | out
  · cases e
    · exact .inr (.inr (.inl ⟨fun hn => hn p hp hs, hcap (hb p hp) hs⟩))
    · exact absurd hs (sem_not_stuck hp κC input)
    · exact absurd ⟨κC, hs⟩ (hb p hp)
  · have hev : Ev (progOf o) [.l input] mainX (.l out) := eval_emit he hnd hin hdm hmn hmp hmr hs
    exact .inr (.inr (.inr ⟨out, fun _ hM => (Close.every_model V hemit hpre.ok hM _ _ _).1 input out hev, (hok out hs).1,
      (Nat.lt_or_ge call.outputLength out.length).imp (fun q => ⟨q, (hok out hs).2.2 q⟩) (fun q => ⟨q, (hok out hs).2.1 q⟩)⟩))

/-- **THE RIGHT ANSWER OR A VISIBLE STOP.** Every correctly started run returns to the caller, and either ends with the output that main denotes and status 0,
or stops cleanly with no output: with status −34 if the output is longer than its block, with status −75 if a `Nat` reaches 2^64, else with status −105 or −12. No case is left open. -/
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
          ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (StopsWith machine bigStatus startState call finishState)) ∨
          (StopsWith machine capStatus startState call finishState) ∨
          (StopsWith machine oomFlag startState call finishState) := by
  obtain ⟨S, hS⟩ := nano_outcome V machine ld compile H src o pre h
  refine ⟨S, fun compiled input s call hr => ?_⟩
  rcases hS compiled input s call hr with ⟨-, f, hf⟩ | ⟨hu, hb, f, hf⟩ | ⟨-, f, hf⟩ | ⟨out, hd, -, ⟨hl, f, hf⟩ | ⟨hl, f, hf⟩⟩
  · exact ⟨f, .inr (.inr (.inr (.inr hf)))⟩
  · exact ⟨f, .inr (.inr (.inl ⟨hu, hb, hf⟩))⟩
  · exact ⟨f, .inr (.inr (.inr (.inl hf)))⟩
  · exact ⟨f, .inr (.inl ⟨out, hd, hl, hf⟩)⟩
  · exact ⟨f, .inl ⟨out, hd, hl, hf⟩⟩

/-! ## Machines whose memory is too small for a full list (`NeverFull`, Nano/Main/NeverFull.lean: a full list has 2 GiB) -/

/-- **every run, where no list can be full**: `nano_outcome` without the case of status −105 -/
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
        ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith machine bigStatus startState call finishState)) ∨
        (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith machine roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith machine startState call out finishState)))) := by
  obtain ⟨S, hS⟩ := nano_outcome V machine ld compile H src o pre h
  refine ⟨S, fun compiled input s call hr => ?_⟩
  by_cases hm : call.workLength < memoryNeeded compiled input
  · exact .inl ⟨hm, nano_stop_memory machine ld compile H src compiled input s call ⟨hr.1, hr.2.1, hr.2.2, hm⟩⟩
  by_cases hb : NoBig src input
  rotate_left
  · obtain ⟨hu, hf⟩ := nano_stop_big machine ld compile H src compiled input s call ⟨hr.1, hb, hr.2.1, hr.2.2, Nat.le_of_not_lt hm⟩
    exact .inr (.inl ⟨hu, hb, hf⟩)
  rcases hS compiled input s call hr with x | x | ⟨x, -⟩ | x
  · exact .inl x
  · exact .inr (.inl x)
  · exact absurd (fun p hp => hN src compiled input s call ⟨hr.1, hr.2.1, hr.2.2, Nat.le_of_not_lt hm⟩ p hp (hb p hp)) x
  · exact .inr (.inr x)

/-- **the right answer or a visible stop, where no list can be full**: `nano_outcome_full` without the case of status −105 -/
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
          ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (StopsWith machine bigStatus startState call finishState)) ∨
          (StopsWith machine oomFlag startState call finishState) := by
  obtain ⟨S, hS⟩ := nano_outcome_nf V machine ld compile H hN src o pre h
  refine ⟨S, fun compiled input s call hr => ?_⟩
  rcases hS compiled input s call hr with ⟨-, f, hf⟩ | ⟨hu, hb, f, hf⟩ | ⟨out, hd, -, ⟨hl, f, hf⟩ | ⟨hl, f, hf⟩⟩
  · exact ⟨f, .inr (.inr (.inr hf))⟩
  · exact ⟨f, .inr (.inr (.inl ⟨hu, hb, hf⟩))⟩
  · exact ⟨f, .inr (.inl ⟨out, hd, hl, hf⟩)⟩
  · exact ⟨f, .inl ⟨out, hd, hl, hf⟩⟩

end Joint

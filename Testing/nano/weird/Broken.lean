/- Broken compilers that OUR SPECIFICATION allows. Each theorem here is a hole or an oddity for the owner to judge. -/
import Spec.Loader
open Proven.Top Proven.Top.Alloc
namespace Weird

/-- 1. A compiler that refuses every program is "correct". -/
theorem refuses_all {P : Type} [Program P] (machine : Machine) : CompileCorrect machine (fun _ : P => none) := by
  intro _ _ _ _ _ _ _ _ _ _ h; cases h

/-- 2. ANY code at all is "correct" if the compiler claims that it needs more memory than the machine has. -/
theorem any_code {P : Type} [Program P] (machine : Machine) (code : P → List UInt8) :
    CompileCorrect machine (fun p => some ⟨code p, 1, fun _ => [.alloc (machine.ramEnd + 1)]⟩) := by
  intro _ _ _ compiled _ _ _ _ start call h _ hs _ hm
  cases h
  have := hs.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  simp [memoryNeeded, peak, inUse] at hm this
  omega

/-- 3. ... and so it is on machines with a loader (ARM). -/
theorem any_code_loaded {P : Type} [Program P] (machine : Machine) (X W : machine.State → Nat → Prop) (code : P → List UInt8) :
    CompileCorrectLoaded machine X W (fun p => some ⟨code p, 1, fun _ => [.alloc (machine.ramEnd + 1)]⟩) := by
  intro _ _ _ compiled _ _ _ _ start call h _ hs _ _ hm
  cases h
  have := hs.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  simp [memoryNeeded, peak, inUse] at hm this
  omega

/-- Repaired: with `CompileServes` (end of Spec/Alloc.lean) beside `CompileCorrect`, a compiler that refuses every program does not pass any more ... -/
theorem refuses_all_out {P : Type} [Program P] (ofText : List UInt8 → P) : ¬ CompileServes (fun _ : P => none) ofText := fun h => by
  obtain ⟨-, _, c, -⟩ := h copyProgram (by simp [named]); cases c

/-- ... and neither does one that claims more memory than a machine has -/
theorem any_code_out {P : Type} [Program P] (machine : Machine) (big : 2 ^ 31 ≤ machine.ramEnd) (code : P → List UInt8) (ofText : List UInt8 → P) :
    ¬ CompileServes (fun p => some ⟨code p, 1, fun _ => [.alloc (machine.ramEnd + 1)]⟩) ofText := fun h => by
  obtain ⟨-, _, c, m⟩ := h copyProgram (by simp [named]); cases c
  have := m [] (by simp [maxInput]); simp [memoryNeeded, peak, inUse, memoryRoom] at this; omega

/-- 4. Repaired (A5): a byte at the return address, as on a real computer, was refused by the start conditions.  Now they ask only that the address is in none of the call's blocks. -/
theorem real_return {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8} (h : StartCorrect machine s call code input) :
    ∀ block ∈ call.blocks (machine.observe s).programCounter code.length, Outside call.returnAddress block := h.returnOutside


/-- a toy machine that runs past the return address 0x80004000, does something else, and comes back to it -/
def passer : Machine where
  State := Nat
  step s := if s < 3 then some (s + 1) else none
  observe s := ⟨if s = 0 then 0x80000000 else if s = 2 then 0x80000004 else 0x80004000, fun _ => s.toUInt64, fun _ => none⟩
  configured _ := True
  mapping := riscvMapping
  ramStart := 0x80000000
  ramEnd := 0x100000000
  returnAlignment := 4

/-- it is at the start or at the first visit -/
def early (n : Nat) : Prop := n ≤ 1
theorem passer_stops {s f : passer.State} (h : RunsTo passer 0x80004000 s f) : early s → early f := by
  induction h with
  | stop _ => exact id
  | @step s next _ n e _ ih =>
    intro hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with q | q
    · subst q; cases e; exact ih (Nat.le_refl 1)
    · subst q; exact absurd rfl n

/-- PLANTED: with `Runs` and the program counter, the state after the second visit counts as the end, although the caller already went on at the first.  `RunsTo` refuses it, and
takes the state of the first visit. -/
theorem second_visit_out : (Runs passer (0 : Nat) (3 : Nat) ∧ (passer.observe (3 : Nat)).programCounter = 0x80004000) ∧
    (¬ RunsTo passer 0x80004000 (0 : Nat) (3 : Nat)) ∧ RunsTo passer 0x80004000 (0 : Nat) (1 : Nat) :=
  ⟨⟨.step (next := (1 : Nat)) rfl (.step (next := (2 : Nat)) rfl (.step (next := (3 : Nat)) rfl .stop)), rfl⟩, fun h => absurd (passer_stops h (Nat.zero_le 1)) (by unfold early; decide), .step (by decide) (next := (1 : Nat)) rfl (.stop (show (passer.observe (1 : Nat)).programCounter = 0x80004000 from rfl))⟩

/-! ## Round two -/

/-- 5. A compiler may take a text that has NO meaning (a syntax error, a wrong type) and emit any code for it: both theorems speak only about programs that compute something. -/
theorem no_meaning_any_code {P : Type} [Program P] (machine : Machine) (code : P → List UInt8) (bad : P → Prop) [DecidablePred bad]
    (h : ∀ p, bad p → ∀ x, Program.run p x = none) :
    CompileCorrect machine (fun p => if bad p then some ⟨code p, 1, fun _ => []⟩ else none) ∧
    CompileRuns machine (fun p => if bad p then some ⟨code p, 1, fun _ => []⟩ else none) := by
  constructor <;>
  · intro _ _ program _ f enc encOut argument _ _ hc computes
    intros
    dsimp only at hc
    split at hc
    · have := computes argument
      rw [h program ‹_›] at this
      cases this
    · cases hc

/-- 6. A correct start with a block of length 0 still needs a pointer into RAM: an empty input passed as (null, 0) is outside the theorems. -/
theorem null_empty_input {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8}
    (ram : 0 < machine.ramStart) (null : call.inputAddress = 0) : ¬ StartCorrect machine s call code input := fun hs => by
  have := (hs.inRam (call.inputAddress, call.inputLength) (by simp [Call.blocks])).1
  simp [null] at this
  omega

/-- 7. ... and it may not point into the middle of another block, although it has no byte. -/
theorem empty_input_inside_work {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8}
    (empty : call.inputLength = 0) (lo : call.workAddress.toNat < call.inputAddress.toNat)
    (hi : call.inputAddress.toNat < call.workAddress.toNat + call.workLength) : ¬ StartCorrect machine s call code input := fun hs => by
  have d := hs.disjoint
  simp [Call.blocks, Apart, empty] at d
  omega

/-- a toy machine with the RISC-V registers and RAM: one step from any loaded instruction "gives up" (status −12, length 0) and returns -/
def quitter : Machine where
  State := MachineState
  step s := if (s.memory s.programCounter).isSome then
    some ⟨s.register 1, fun n => if n = 10 then oomFlag else if n = 11 then 0 else s.register n, s.memory⟩ else none
  observe s := s
  configured _ := True
  mapping := riscvMapping
  ramStart := 0x80000000
  ramEnd := 0x100000000
  returnAlignment := 4

/-- 8. On it, the compiler that ALWAYS answers "out of memory" satisfies both theorems: it only has to claim that it needs more than the machine has. -/
theorem always_gives_up {P : Type} [Program P] :
    CompileCorrect quitter (fun _ : P => some ⟨[0, 0, 0, 0], 1, fun _ => [.alloc (quitter.ramEnd + 1)]⟩) ∧
    CompileRuns quitter (fun _ : P => some ⟨[0, 0, 0, 0], 1, fun _ => [.alloc (quitter.ramEnd + 1)]⟩) := by
  refine ⟨any_code quitter (fun _ => [0, 0, 0, 0]), ?_⟩
  intro _ _ _ compiled _ _ _ _ start call h _ hs _
  cases h
  have room := hs.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  have loaded := hs.codeLoaded
  have first : ((start : MachineState).memory (start : MachineState).programCounter).isSome = true := by
    cases e : (start : MachineState).memory (start : MachineState).programCounter with
    | none => simp [readMemory, quitter, List.range_succ, e] at loaded
    | some _ => rfl
  have ret : (start : MachineState).register 1 = call.returnAddress := hs.returnRegister
  have apart : (start : MachineState).programCounter ≠ call.returnAddress := fun e => by
    have := hs.returnOutsideCode
    simp [Apart, quitter] at this; rw [e] at this; omega
  let done : MachineState := ⟨call.returnAddress,
    fun n => if n = 10 then oomFlag else if n = 11 then 0 else (start : MachineState).register n, (start : MachineState).memory⟩
  have one : quitter.step start = some done := by
    show (if ((start : MachineState).memory (start : MachineState).programCounter).isSome then _ else _) = _
    rw [first]; subst done; rw [← ret]; rfl
  refine ⟨done, .step apart one (.stop rfl), fun _ _ _ => rfl, ?_, ?_, trivial⟩
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    simp [OutOfMemory, memoryNeeded, peak, inUse, quitter] at room ⊢
    omega
  · intro r hr
    simp [quitter, riscvMapping] at hr ⊢
    show (if r = 10 then oomFlag else if r = 11 then 0 else (start : MachineState).register r) = (start : MachineState).register r
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- the start state of the next theorem: 4 code bytes, 1 input byte, 16 bytes of work, 8 of output -/
def someStart : MachineState where
  programCounter := 0x80000000
  register n := if n = 1 then 0x80004000 else if n = 10 then 0x80001000 else if n = 11 then 1 else
    if n = 12 then 0x80002000 else if n = 2 then 0x80002010 else if n = 13 then 0x80003000 else if n = 14 then 8 else 0
  memory a := if a.toNat < 0x80000000 then none else if 0x80003008 ≤ a.toNat then none else some 0

/-- 9. The conditions of a correct start do not contradict each other: here is one, on the toy machine. The real machines: Testing/startwitness. -/
theorem start_exists : StartCorrect quitter someStart
    ⟨0x80004000, 0x80001000, 1, 0x80002000, 16, 0x80003000, 8⟩ [0, 0, 0, 0] [0] where
  configured := trivial
  codeLoaded := by decide
  inputLoaded := by decide
  inputLength := rfl
  inputSmall := by decide
  returnRegister := by decide
  inputRegister := by decide
  lengthRegister := by decide
  workRegister := by decide
  workTopRegister := by decide
  outputRegister := by decide
  outputRoomRegister := by decide
  codeAligned := by decide
  returnAligned := by decide
  workAligned := by decide
  returnOutsideCode := by unfold Apart; decide
  returnInRam := by decide
  returnOutside := by simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false]; unfold Outside; rintro b (h | h | h | h) <;> subst h <;> decide
  inRam := by simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false]; rintro b (h | h | h | h) <;> subst h <;> decide
  disjoint := by unfold Call.blocks Apart; decide
  outputPresent := by unfold Present; decide
  workPresent := by unfold Present; decide


#print axioms second_visit_out
#print axioms any_code
#print axioms refuses_all_out
#print axioms any_code_out
#print axioms any_code_loaded
#print axioms no_meaning_any_code
#print axioms null_empty_input
#print axioms empty_input_inside_work
#print axioms always_gives_up
#print axioms start_exists
end Weird

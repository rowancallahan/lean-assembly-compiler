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
/-! ## Round four: the lines that are to ENTER Spec

`RunsTo`, `StartReturns` are copied word for word from `Nano/Main/ReturnTo.lean` of commit aa67a710 (WEIRD.md A5; the file
is not in d65598eb).  `NamedProgram`, `memoryRoom`, `Serves` are the lines of `Testing/membound/Clause.lean` (branch
keep_round1_membound), except that the list is a parameter here: `CompileServes` is `Serves named`. -/

inductive RunsTo (machine : Machine) (address : UInt64) : machine.State → machine.State → Prop
  | stop {state} : (machine.observe state).programCounter = address → RunsTo machine address state state
  | step {state next finish} : (machine.observe state).programCounter ≠ address → machine.step state = some next →
      RunsTo machine address next finish → RunsTo machine address state finish

structure StartReturns (machine : Machine) (state : machine.State) (call : Call) (code input : List UInt8) :
    Prop where
  configured : machine.configured state
  codeLoaded : readMemory (machine.observe state) (machine.observe state).programCounter code.length = some code
  inputLoaded : readMemory (machine.observe state) call.inputAddress input.length = some input
  inputLength : call.inputLength = input.length
  inputSmall : input.length ≤ maxInput
  returnRegister : (machine.observe state).register machine.mapping.returnAddress = call.returnAddress
  inputRegister : (machine.observe state).register machine.mapping.inputAddress = call.inputAddress
  lengthRegister : (machine.observe state).register machine.mapping.inputLength = input.length.toUInt64
  workRegister : (machine.observe state).register machine.mapping.workAddress = call.workAddress
  workTopRegister : (machine.observe state).register machine.mapping.workTop =
    call.workAddress + call.workLength.toUInt64
  outputRegister : (machine.observe state).register machine.mapping.outputAddress = call.outputAddress
  outputRoomRegister : (machine.observe state).register machine.mapping.outputRoom = call.outputLength.toUInt64
  codeAligned : (machine.observe state).programCounter.toNat % 4 = 0
  returnAligned : call.returnAddress.toNat % 4 = 0
  workAligned : call.workAddress.toNat % 8 = 0
  returnOutsideCode : Apart (call.returnAddress, 4) ((machine.observe state).programCounter, code.length)
  returnInRam : machine.ramStart ≤ call.returnAddress.toNat ∧ call.returnAddress.toNat + 4 ≤ machine.ramEnd
  returnOutside : ∀ block ∈ call.blocks (machine.observe state).programCounter code.length, Outside call.returnAddress block
  inRam : ∀ block ∈ call.blocks (machine.observe state).programCounter code.length,
    machine.ramStart ≤ block.1.toNat ∧ block.1.toNat + block.2 ≤ machine.ramEnd
  disjoint : (call.blocks (machine.observe state).programCounter code.length).Pairwise Apart
  outputPresent : Present (machine.observe state) call.outputAddress call.outputLength
  workPresent : Present (machine.observe state) call.workAddress call.workLength

structure NamedProgram where
  text : String
  meaning : List UInt8 → List UInt8

def memoryRoom (inputLength : Nat) : Nat := 65536 + 64 * inputLength

def Serves (named : List NamedProgram) {P : Type} [Program P] (compile : P → Option CompiledA) (ofText : List UInt8 → P) : Prop :=
  ∀ p ∈ named,
    (∀ input, input.length ≤ maxInput → Program.run (ofText p.text.toUTF8.toList) input = some (p.meaning input)) ∧
    ∃ compiled, compile (ofText p.text.toUTF8.toList) = some compiled ∧
      ∀ input, input.length ≤ maxInput → memoryNeeded compiled input ≤ memoryRoom input.length

/-- 10. A caller whose return address is not a multiple of 4 is not spoken of: neither today nor with the new lines. -/
theorem odd_caller {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8}
    (odd : call.returnAddress.toNat % 4 ≠ 0) :
    ¬ StartCorrect machine s call code input ∧ ¬ StartReturns machine s call code input :=
  ⟨fun h => odd h.returnAligned, fun h => odd h.returnAligned⟩

open Classical in
/-- what is left of a compiler that knows the texts of the list and refuses every other program -/
noncomputable def only {P : Type} (named : List NamedProgram) (ofText : List UInt8 → P)
    (compile : P → Option CompiledA) : P → Option CompiledA :=
  fun p => if ∃ q ∈ named, p = ofText q.text.toUTF8.toList then compile p else none

/-- 11. Every correct compiler that serves the list can be cut down to the list: still correct, still serving. -/
theorem only_the_named {P : Type} [Program P] (machine : Machine) (named : List NamedProgram) (ofText : List UInt8 → P)
    (compile : P → Option CompiledA) (correct : CompileCorrect machine compile) (serves : Serves named compile ofText) :
    CompileCorrect machine (only named ofText compile) ∧ Serves named (only named ofText compile) ofText := by
  refine ⟨?_, fun p hp => ⟨(serves p hp).1, ?_⟩⟩
  · intro α β program compiled f eI eO a s call h
    have : compile program = some compiled := by
      unfold only at h; split at h
      · exact h
      · cases h
    exact correct program compiled f eI eO a s call this
  · obtain ⟨c, hc, hm⟩ := (serves p hp).2
    exact ⟨c, by unfold only; rw [ite_eq_left ⟨p, hp, rfl⟩]; exact hc, hm⟩

open Classical in
/-- the named texts as `compile` does them; every OTHER program becomes `junk`, with a claim of more memory than there is -/
noncomputable def elsewhere {P : Type} (named : List NamedProgram) (ofText : List UInt8 → P) (machine : Machine)
    (junk : P → List UInt8) (compile : P → Option CompiledA) : P → Option CompiledA :=
  fun p => if ∃ q ∈ named, p = ofText q.text.toUTF8.toList then compile p
    else some ⟨junk p, 1, fun _ => [.alloc (machine.ramEnd + 1)]⟩

/-- 12. The list protects only itself: any other program may be compiled into ANY bytes, and both lines hold. -/
theorem junk_elsewhere {P : Type} [Program P] (machine : Machine) (named : List NamedProgram) (ofText : List UInt8 → P)
    (junk : P → List UInt8) (compile : P → Option CompiledA) (correct : CompileCorrect machine compile)
    (serves : Serves named compile ofText) :
    CompileCorrect machine (elsewhere named ofText machine junk compile) ∧
      Serves named (elsewhere named ofText machine junk compile) ofText := by
  refine ⟨?_, fun p hp => ⟨(serves p hp).1, ?_⟩⟩
  · intro α β program compiled f eI eO a s call h comp sc ld fits
    unfold elsewhere at h; split at h
    · exact correct program compiled f eI eO a s call h comp sc ld fits
    · cases h
      have := sc.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
      simp [memoryNeeded, peak, inUse] at fits this
      omega
  · obtain ⟨c, hc, hm⟩ := (serves p hp).2
    exact ⟨c, by unfold elsewhere; rw [ite_eq_left ⟨p, hp, rfl⟩]; exact hc, hm⟩

/-- 13. The clause alone says nothing about code or language: a made-up "language" and EMPTY code with no memory serve
any list whose texts differ.  It bites only together with `CompileCorrect` and with `ofText` fixed to nano's reading. -/
theorem serves_with_no_code (named : List NamedProgram)
    (distinct : ∀ p ∈ named, ∀ q ∈ named, p.text.toUTF8.toList = q.text.toUTF8.toList → p = q) :
    ∃ language : Program (List UInt8),
      @Serves named (List UInt8) language (fun _ => some ⟨[], 1, fun _ => []⟩) id := by
  refine ⟨⟨fun t x => (named.find? fun p => p.text.toUTF8.toList == t).map (·.meaning x)⟩, fun p hp => ⟨fun x _ => ?_, ?_⟩⟩
  · show (named.find? fun q => q.text.toUTF8.toList == p.text.toUTF8.toList).map (·.meaning x) = _
    cases e : named.find? fun q => q.text.toUTF8.toList == p.text.toUTF8.toList with
    | none => simpa using (List.find?_eq_none.1 e p hp)
    | some q =>
      have h1 := List.find?_some e
      rw [distinct q (List.mem_of_find?_eq_some e) p hp (by simpa using h1)]; rfl
  · exact ⟨_, rfl, fun x _ => by simp [memoryNeeded, peak]⟩

/-- a start in which the output block begins ONE byte after the return address, and memory is there -/
def nextDoor : MachineState where
  programCounter := 0x80000000
  register n := if n = 1 then 0x80004000 else if n = 10 then 0x80001000 else if n = 11 then 1 else
    if n = 12 then 0x80002000 else if n = 2 then 0x80002010 else if n = 13 then 0x80004001 else if n = 14 then 8 else 0
  memory a := if a.toNat < 0x80000000 then none else if 0x80005000 ≤ a.toNat then none else some 0

/-- 14. The output may lie on the caller's next instruction: bytes 1 to 3 at the return address belong to no rule. -/
theorem output_on_the_caller : StartReturns quitter nextDoor
    ⟨0x80004000, 0x80001000, 1, 0x80002000, 16, 0x80004001, 8⟩ [0, 0, 0, 0] [0] where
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
  returnOutside := by
    simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false]; rintro b (h | h | h | h) <;> subst h <;>
      unfold Outside <;> decide
  inRam := by simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false]; rintro b (h | h | h | h) <;> subst h <;> decide
  disjoint := by unfold Call.blocks Apart; decide
  outputPresent := by unfold Present; decide
  workPresent := by unfold Present; decide

/-- 15. CANNOT happen: a run that "returns" without taking a step (when there is code). -/
theorem return_takes_a_step {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8}
    (h : StartReturns machine s call code input) (some_code : code ≠ []) :
    (machine.observe s).programCounter ≠ call.returnAddress := by
  intro e
  have apart := h.returnOutsideCode
  have : code.length ≠ 0 := fun c => some_code (List.length_eq_zero_iff.1 c)
  unfold Apart at apart; rw [e] at apart; simp only at apart; omega

/-- 16. CANNOT happen: two different "first returns" from one state. -/
theorem returns_once {machine : Machine} {a : UInt64} {s f g : machine.State} (x : RunsTo machine a s f)
    (y : RunsTo machine a s g) : f = g := by
  induction x with
  | stop h => cases y with
    | stop => rfl
    | step ne => exact absurd h ne
  | step ne st _ ih => cases y with
    | stop h => exact absurd h ne
    | step _ st' r => rw [st] at st'; cases st'; exact ih r

#print axioms odd_caller
#print axioms only_the_named
#print axioms junk_elsewhere
#print axioms serves_with_no_code
#print axioms output_on_the_caller
#print axioms return_takes_a_step
#print axioms returns_once
end Weird

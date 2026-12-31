/- Nano/Main/ReturnTo: a proposal for Spec (owner's review, WEIRD.md A5): **the run reaches the return address, and that is the first time**.  Memory may exist there, as on a real computer.
Beside the present statements; nothing in Spec is changed.  `correct_of_to`, `runs_of_to`: the present statements follow from the new ones.  `to_of_masked`, `runsTo_of_masked`: the new ones
follow from the present ones on the masked machine (`masked`), which cannot run at the return address and shows no byte there. -/
import Spec.Alloc
import Nano.Main.HaltFrame

namespace Proven.Top
/-! ## the proposed lines -/

/-- the machine runs until its program counter is `address` for the first time -/
inductive RunsTo (machine : Machine) (address : UInt64) : machine.State → machine.State → Prop
  | stop {state} : (machine.observe state).programCounter = address → RunsTo machine address state state
  | step {state next finish} : (machine.observe state).programCounter ≠ address → machine.step state = some next →
      RunsTo machine address next finish → RunsTo machine address state finish

/-- `StartCorrect` with `returnOutside` instead of `returnAbsent` -/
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
  /-- the caller goes on at the return address: its byte lies outside the call's blocks; memory may exist there -/
  returnOutside : ∀ block ∈ call.blocks (machine.observe state).programCounter code.length, Outside call.returnAddress block
  inRam : ∀ block ∈ call.blocks (machine.observe state).programCounter code.length,
    machine.ramStart ≤ block.1.toNat ∧ block.1.toNat + block.2 ≤ machine.ramEnd
  disjoint : (call.blocks (machine.observe state).programCounter code.length).Pairwise Apart
  outputPresent : Present (machine.observe state) call.outputAddress call.outputLength
  workPresent : Present (machine.observe state) call.workAddress call.workLength

namespace Alloc
/-- `CompileRuns` with `RunsTo` instead of `Runs`, the program counter and `Halted` -/
def CompileRunsTo {P : Type} [Program P] (machine : Machine) (compile : P → Option CompiledA) : Prop :=
  ∀ {α β : Type} (program : P) (compiled : CompiledA) (f : α → β) (encodeInput : α → List UInt8)
    (encodeOutput : β → List UInt8) (argument : α) (startState : machine.State) (call : Call),
    compile program = some compiled →
    Computes program f encodeInput encodeOutput →
    StartReturns machine startState call compiled.code (encodeInput argument) →
    (encodeOutput (f argument)).length ≤ call.outputLength →
    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
      (∀ address, Outside address (call.outputAddress, (encodeOutput (f argument)).length) →
        Outside address (call.workAddress, call.workLength) →
        (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
      ((machine.observe finishState).register machine.mapping.status = oomFlag ↔
        OutOfMemory compiled (encodeInput argument) call.workLength) ∧
      KeptRegisters machine startState finishState ∧ machine.configured finishState

/-- `CompileCorrect` with `RunsTo` instead of `Runs`, the program counter and `Halted` -/
def CompileCorrectTo {P : Type} [Program P] (machine : Machine) (compile : P → Option CompiledA) : Prop :=
  ∀ {α β : Type} (program : P) (compiled : CompiledA) (f : α → β) (encodeInput : α → List UInt8)
    (encodeOutput : β → List UInt8) (argument : α) (startState : machine.State) (call : Call),
    compile program = some compiled →
    Computes program f encodeInput encodeOutput →
    StartReturns machine startState call compiled.code (encodeInput argument) →
    (encodeOutput (f argument)).length ≤ call.outputLength →
    memoryNeeded compiled (encodeInput argument) ≤ call.workLength →
    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
      (machine.observe finishState).register machine.mapping.status ≠ oomFlag ∧
      readMemory (machine.observe finishState) call.outputAddress (encodeOutput (f argument)).length
        = some (encodeOutput (f argument)) ∧
      (machine.observe finishState).register machine.mapping.outputLength =
        (encodeOutput (f argument)).length.toUInt64 ∧
      (∀ address, Outside address (call.outputAddress, (encodeOutput (f argument)).length) →
        Outside address (call.workAddress, call.workLength) →
        (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
      KeptRegisters machine startState finishState ∧ machine.configured finishState
end Alloc

/-! ## the present statements follow -/
theorem RunsTo.runs {machine : Machine} {a : UInt64} {s f : machine.State} (h : RunsTo machine a s f) : (Runs machine s f) ∧ (machine.observe f).programCounter = a := by
  induction h with
  | stop h => exact ⟨.stop, h⟩
  | step _ h _ ih => exact ⟨.step h ih.1, ih.2⟩

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, (f x).isSome
  | [], _, _, _, h => by simp at h
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, z, h2, -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h1]; rfl
    · exact mapM_some h2 x hx
theorem mapM_same {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by simp only [List.mapM_cons]; rw [h a List.mem_cons_self, mapM_same fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem outside_loaded {m : MachineState} {a b : UInt64} {l : List UInt8} (h : readMemory m b l.length = some l) (ha : m.memory a = none) : Outside a (b, l.length) := by
  refine outside_of_absent (Nat.le_refl _) (fun i hi => ?_) ha
  exact mapM_some h i (List.mem_range.2 hi)

/-- today's start is one of the new ones -/
theorem StartCorrect.returns {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8} (h : StartCorrect machine s call code input) :
    StartReturns machine s call code input := by
  refine { h with returnOutside := fun b hb => ?_ }
  simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have := outside_loaded h.inputLoaded h.returnAbsent; rwa [← h.inputLength] at this
  · exact outside_of_absent (Nat.le_refl _) h.outputPresent h.returnAbsent
  · exact outside_of_absent (Nat.le_refl _) h.workPresent h.returnAbsent
  · exact outside_loaded h.codeLoaded h.returnAbsent

namespace Alloc
theorem correct_of_to {P : Type} [Program P] {machine : Machine} {compile : P → Option CompiledA} (hH : HaltsAbsent machine) (h : CompileCorrectTo machine compile) :
    CompileCorrect machine compile := by
  intro α β program compiled f ei eo arg s call h1 h2 sc h4 h5
  obtain ⟨t, r, a1, a2, a3, a4, a5, a6⟩ := h program compiled f ei eo arg s call h1 h2 sc.returns h4 h5
  exact ⟨t, r.runs.1, r.runs.2, a1, a2, a3, a4, a5, a6, halted_of hH sc h4 r.runs.2 a4 a6⟩

theorem runs_of_to {P : Type} [Program P] {machine : Machine} {compile : P → Option CompiledA} (hH : HaltsAbsent machine) (h : CompileRunsTo machine compile) :
    CompileRuns machine compile := by
  intro α β program compiled f ei eo arg s call h1 h2 sc h4
  obtain ⟨t, r, a4, a1, a5, a6⟩ := h program compiled f ei eo arg s call h1 h2 sc.returns h4
  exact ⟨t, r.runs.1, r.runs.2, a4, a1, a5, a6, halted_of hH sc h4 r.runs.2 a4 a6⟩
end Alloc

/-! ## the masked machine -/
/-- `machine`, but it stops at `ret` and shows no byte there; `b`: the byte that is really there, which `configured` keeps -/
def masked (machine : Machine) (ret : UInt64) (b : Option UInt8) : Machine where
  State := machine.State
  step s := if (machine.observe s).programCounter = ret then none else machine.step s
  observe s := { machine.observe s with memory := fun a => if a = ret then none else (machine.observe s).memory a }
  configured s := machine.configured s ∧ (machine.observe s).memory ret = b
  mapping := machine.mapping
  ramStart := machine.ramStart
  ramEnd := machine.ramEnd

theorem runsTo_of_masked {machine : Machine} {ret : UInt64} {b : Option UInt8} : ∀ {s f : (masked machine ret b).State}, Runs (masked machine ret b) s f →
    (machine.observe f).programCounter = ret → RunsTo machine ret s f
  | _, _, .stop, hf => .stop hf
  | s, _, .step h1 h2, hf => by
    by_cases e : (machine.observe s).programCounter = ret
    · cases (ite_eq_left e).symm.trans h1
    · exact .step e ((ite_eq_right e).symm.trans h1) (runsTo_of_masked h2 hf)

theorem masked_mem {machine : Machine} {ret : UInt64} {b : Option UInt8} (s : machine.State) {a : UInt64} (h : a ≠ ret) :
    ((masked machine ret b).observe s).memory a = (machine.observe s).memory a := ite_eq_right h

theorem ne_of_outside {ret x : UInt64} {n i : Nat} (h : Outside ret (x, n)) (hi : i < n) (hx : x.toNat + n ≤ 2 ^ 64) : x + i.toUInt64 ≠ ret := by
  intro e; subst e; unfold Outside at h
  have : (x + i.toUInt64).toNat = x.toNat + i := by
    rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  simp only [this] at h; omega

theorem masked_read {machine : Machine} {ret : UInt64} {b : Option UInt8} (s : machine.State) {x : UInt64} {n : Nat} (h : Outside ret (x, n)) (hx : x.toNat + n ≤ 2 ^ 64) :
    readMemory ((masked machine ret b).observe s) x n = readMemory (machine.observe s) x n := by
  unfold readMemory
  exact mapM_same fun i hi => masked_mem s (ne_of_outside h (List.mem_range.1 hi) hx)

theorem read_unmasked {machine : Machine} {ret : UInt64} {b : Option UInt8} (s : machine.State) {x : UInt64} {n : Nat} {l : List UInt8}
    (h : readMemory ((masked machine ret b).observe s) x n = some l) : readMemory (machine.observe s) x n = some l := by
  rw [← h]; unfold readMemory at h ⊢
  refine mapM_same fun i hi => (masked_mem s fun e => ?_).symm
  have := mapM_some h i hi
  rw [e] at this; simp [masked] at this

/-- a new start on `machine` is one of today's on the masked machine -/
theorem StartReturns.masked {machine : Machine} (hr : machine.ramEnd ≤ 2 ^ 64) {s : machine.State} {call : Call} {code input : List UInt8} (h : StartReturns machine s call code input) :
    StartCorrect (masked machine call.returnAddress ((machine.observe s).memory call.returnAddress)) s call code input := by
  have out : ∀ x n, (x, n) ∈ call.blocks (machine.observe s).programCounter code.length → Outside call.returnAddress (x, n) ∧ x.toNat + n ≤ 2 ^ 64 := fun x n hm =>
    ⟨h.returnOutside _ hm, Nat.le_trans (h.inRam _ hm).2 hr⟩
  obtain ⟨i1, i2⟩ := out call.inputAddress call.inputLength (by simp [Call.blocks])
  obtain ⟨o1, o2⟩ := out call.outputAddress call.outputLength (by simp [Call.blocks])
  obtain ⟨w1, w2⟩ := out call.workAddress call.workLength (by simp [Call.blocks])
  obtain ⟨c1, c2⟩ := out (machine.observe s).programCounter code.length (by simp [Call.blocks])
  rw [h.inputLength] at i1 i2
  exact { h with
    configured := ⟨h.configured, rfl⟩
    codeLoaded := (masked_read s c1 c2).trans h.codeLoaded
    inputLoaded := (masked_read s i1 i2).trans h.inputLoaded
    returnAbsent := ite_eq_left rfl
    outputPresent := fun i hi => by rw [masked_mem s (ne_of_outside o1 hi o2)]; exact h.outputPresent i hi
    workPresent := fun i hi => by rw [masked_mem s (ne_of_outside w1 hi w2)]; exact h.workPresent i hi }

/-- the frame, with the byte at the return address -/
theorem frame_unmasked {machine : Machine} {ret : UInt64} {b : Option UInt8} {s f : machine.State} (hs : (machine.observe s).memory ret = b)
    (hf : (machine.observe f).memory ret = b) {a : UInt64} (h : ((masked machine ret b).observe f).memory a = ((masked machine ret b).observe s).memory a) :
    (machine.observe f).memory a = (machine.observe s).memory a := by
  by_cases e : a = ret
  · rw [e, hs, hf]
  · rwa [masked_mem f e, masked_mem s e] at h

namespace Alloc
/-- **the new statement follows from today's on the masked machines** -/
theorem to_of_masked {P : Type} [Program P] {machine : Machine} {compile : P → Option CompiledA} (hr : machine.ramEnd ≤ 2 ^ 64)
    (h : ∀ ret b, CompileCorrect (masked machine ret b) compile) : CompileCorrectTo machine compile := by
  intro α β program compiled f ei eo arg s call h1 h2 sc h4 h5
  obtain ⟨t, r, a0, a1, a2, a3, a4, a5, a6, -⟩ := h call.returnAddress _ program compiled f ei eo arg s call h1 h2 (sc.masked hr) h4 h5
  exact ⟨t, runsTo_of_masked r a0, a1, read_unmasked (machine := machine) t a2, a3, fun a o1 o2 => frame_unmasked rfl a6.2 (a4 a o1 o2), a5, a6.1⟩

theorem runs_to_of_masked {P : Type} [Program P] {machine : Machine} {compile : P → Option CompiledA} (hr : machine.ramEnd ≤ 2 ^ 64)
    (h : ∀ ret b, CompileRuns (masked machine ret b) compile) : CompileRunsTo machine compile := by
  intro α β program compiled f ei eo arg s call h1 h2 sc h4
  obtain ⟨t, r, a0, a4, a1, a5, a6, -⟩ := h call.returnAddress _ program compiled f ei eo arg s call h1 h2 (sc.masked hr) h4
  exact ⟨t, runsTo_of_masked r a0, fun a o1 o2 => frame_unmasked rfl a6.2 (a4 a o1 o2), a1, a5, a6.1⟩
end Alloc
end Proven.Top

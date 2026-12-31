/- Testing/membound/End: for the four texts, on a RISC-V machine with 1 GiB of work memory, the program nano compiles
ends with the right answer, for EVERY input up to `maxInput`.  `StartWitness` (Testing/startwitness) builds the start
state; `memoryNeeded` is bounded by Testing/membound/Space; the meaning is Testing/membound/Mean.
One hypothesis is left per text, `hy`: the run of nano's parser on that text, which the kernel does not finish
(Nano/Tests/MainWitness.lean).  `hy` is TESTED by `Parser.lean` in this directory, NOT PROVED. -/
import Mean
import Riscv
import Nano.Main.RvTop
import Nano.Tests.MainWitness

set_option autoImplicit false
namespace MemBound
open Templates CallProbe NanoMain ParSpec Proven.Top Proven.Top.Alloc

/-- the 1 GiB of work memory -/
def gib : Nat := 2 ^ 30

/-- what is proved of one text: nano compiles it, its `memoryNeeded` is at most `bound (input length)`, and from a
correct start with exactly 1 GiB of work memory the code returns with `answer input` in the output block -/
def Runs1G (text : List UInt8) (answer : List UInt8 → List UInt8) (bound : Nat → Nat) : Prop :=
  ∃ compiled, compileC ⟨text⟩ = some compiled ∧ ∀ input : List UInt8, input.length ≤ maxInput →
    memoryNeeded compiled input ≤ bound input.length ∧
    ∃ (s finish : riscv.State) (call : Call), StartCorrect riscv s call compiled.code input ∧
      call.workLength = gib ∧ call.outputLength = (answer input).length ∧ Proven.Top.Runs riscv s finish ∧
      (riscv.observe finish).programCounter = call.returnAddress ∧
      (riscv.observe finish).register riscv.mapping.status ≠ oomFlag ∧
      readMemory (riscv.observe finish) call.outputAddress (answer input).length = some (answer input)

theorem runs1G_of (text : List UInt8) (answer : List UInt8 → List UInt8) (bound : Nat → Nat)
    (nonempty : mC text ≠ []) (small : (mC text).length ≤ 2 ^ 20) (textSmall : text.length ≤ 2 ^ 20)
    (mean : ∀ inp, inp.length ≤ maxInput → srcRun ⟨text⟩ inp = some (answer inp))
    (space : ∀ inp, inp.length ≤ maxInput → spaceC text inp ≤ bound inp.length)
    (fits : ∀ n, n ≤ maxInput → bound n ≤ gib)
    (outSmall : ∀ inp : List UInt8, inp.length ≤ maxInput → (answer inp).length ≤ maxInput) :
    Runs1G text answer bound := by
  have compiles : compileC ⟨text⟩ = some ⟨mC text, 1, fun inp => [.alloc (spaceC text inp)]⟩ := by
    unfold compileC; rw [ite_eq_left ⟨nonempty, textSmall⟩]
  refine ⟨_, compiles, fun input h => ?_⟩
  have need : memoryNeeded ⟨mC text, 1, fun inp => [.alloc (spaceC text inp)]⟩ input = spaceC text input := by
    simp [memoryNeeded, peak, inUse]
  have sp := space input h
  have fb := fits _ h
  have ol := outSmall input h
  refine ⟨by rw [need]; exact sp, ?_⟩
  have m : maxInput = 2 ^ 20 := rfl
  have g : gib = 2 ^ 30 := rfl
  have fit : StartWitness.Fits (2 ^ 31) (mC text) input (answer input).length gib := by
    unfold StartWitness.Fits; omega
  obtain ⟨s, call, hs, ho, hw⟩ := StartWitness.riscv_start_exists (mC text) input (answer input).length gib h fit
  obtain ⟨finish, run, pc, ok, out, -⟩ := C_correctLO (α := { l : List UInt8 // l.length ≤ maxInput }) (β := List UInt8)
    ⟨text⟩ _ (fun a => answer a.val) Subtype.val id ⟨input, h⟩ s call compiles (fun a => mean a.val a.property) hs
    (Nat.le_of_eq ho.symm) (by show memoryNeeded _ input ≤ _; rw [need, hw]; omega)
  exact ⟨s, finish, call, hs, hw, ho, run, pc, ok, out⟩

/-- the code of a text is Gen's output on the parsed words, if the parser writes them -/
theorem code_of {x : List UInt8} {a : List UInt64} (hy : C.y16 (C.s10 x) = a) (hl : C.l10 x = 1)
    (ht : C.t10 (C.s10 x) = C.s10 x) (hu : C.u10 a = a) (ho : C.o41 a = a) : mC x = C.g41 x a := by
  have front : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) = a :=
    ((congrArg (fun w => C.o41 (C.u10 (C.y16 w))) ht).trans (congrArg (fun w => C.o41 (C.u10 w)) hy)).trans
      ((congrArg C.o41 hu).trans ho)
  unfold mC
  rw [ite_eq_left (show (C.l10 x == 1) = true by rw [hl]; rfl), front]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem copy_runs1G (hy : C.y16 (C.s10 copyText) = serialize (pushProg copyVal)) :
    Runs1G copyText (fun inp => inp) (fun n => 631 + 40 * n) := by
  have code : mC copyText = C.g41 copyText (serialize (pushProg copyVal)) :=
    code_of hy (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have len : (C.g41 copyText (serialize (pushProg copyVal))).length ≠ 0 ∧
      (C.g41 copyText (serialize (pushProg copyVal))).length ≤ 2 ^ 20 := by decide +kernel
  refine runs1G_of _ _ _ (by rw [code]; exact fun e => len.1 (by rw [e]; rfl)) (by rw [code]; exact len.2)
    (by decide +kernel) copy_mean copy_space (fun n h => ?_) (fun _ h => h)
  have h' : n ≤ 2 ^ 20 := h
  unfold gib; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem upper_runs1G (hy : C.y16 (C.s10 upperText) = serialize (pushProg upperVal)) :
    Runs1G upperText (fun inp => inp.map up) (fun n => 631 + 40 * n) := by
  have code : mC upperText = C.g41 upperText (serialize (pushProg upperVal)) :=
    code_of hy (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have len : (C.g41 upperText (serialize (pushProg upperVal))).length ≠ 0 ∧
      (C.g41 upperText (serialize (pushProg upperVal))).length ≤ 2 ^ 20 := by decide +kernel
  refine runs1G_of _ _ _ (by rw [code]; exact fun e => len.1 (by rw [e]; rfl)) (by rw [code]; exact len.2)
    (by decide +kernel) upper_mean upper_space (fun n h => ?_) (fun _ h => by rw [List.length_map]; exact h)
  have h' : n ≤ 2 ^ 20 := h
  unfold gib; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum_runs1G (hy : C.y16 (C.s10 sumText) = serialize sumProg) :
    Runs1G sumText (fun inp => [(total inp).toUInt8]) (fun _ => 631) := by
  have code : mC sumText = C.g41 sumText (serialize sumProg) :=
    code_of hy (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have len : (C.g41 sumText (serialize sumProg)).length ≠ 0 ∧
      (C.g41 sumText (serialize sumProg)).length ≤ 2 ^ 20 := by decide +kernel
  exact runs1G_of _ _ _ (by rw [code]; exact fun e => len.1 (by rw [e]; rfl)) (by rw [code]; exact len.2)
    (by decide +kernel) sum_mean sum_space (fun _ _ => by unfold gib; omega)
    (fun _ _ => by unfold maxInput; simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ex1_runs1G (hy : C.y16 (C.s10 Witness.x2) = Witness.a2) :
    Runs1G Witness.x2 NanoMain.Ex1.m (fun _ => 631) := by
  have code : mC Witness.x2 = C.g41 Witness.x2 Witness.a2 :=
    code_of hy (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have len : (C.g41 Witness.x2 Witness.a2).length ≠ 0 ∧ (C.g41 Witness.x2 Witness.a2).length ≤ 2 ^ 20 := by
    decide +kernel
  exact runs1G_of _ _ _ (by rw [code]; exact fun e => len.1 (by rw [e]; rfl)) (by rw [code]; exact len.2)
    (by decide +kernel) (fun inp _ => NanoMain.Ex1.cert inp) (fun inp _ => ex1_space inp)
    (fun _ _ => by unfold gib; omega) (fun _ _ => by unfold maxInput; simp [NanoMain.Ex1.m, _root_.put])

#print axioms runs1G_of
#print axioms copy_runs1G
#print axioms upper_runs1G
#print axioms sum_runs1G
#print axioms ex1_runs1G
end MemBound

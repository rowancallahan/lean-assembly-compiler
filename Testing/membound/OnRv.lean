/- Testing/membound/OnRv: nano's RISC-V compiler `compileC` satisfies the clause, and the four programs end with their
answer on the RISC-V model with `memoryRoom` of work memory.  No hypothesis. -/
import Serve
import Riscv
import Nano.Main.RvTop

set_option autoImplicit false
namespace MemBound
open Proven.Top Proven.Top.Alloc NanoMain

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rv_bytes : ∀ q ∈ fronts, (C.g41 q.1 q.2).length ≠ 0 ∧ (C.g41 q.1 q.2).length ≤ 2 ^ 20 := by
  intro q hq
  simp only [fronts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

theorem rv_gives : Gives mC := gives_of C.g41 rv_bytes

theorem compileC_eq : compileC = compileGen mC := rfl

theorem compileC_serves : CompileServes compileC SrcC.mk := by rw [compileC_eq]; exact serves_gen rv_gives

theorem compileC_ends : Ends riscv (fun _ _ => True) (fun _ _ => True) compileC := by
  rw [compileC_eq]
  refine ends_gen ?_ (fun code input ol wl small fit => ?_) rv_gives
  · intro α β program compiled f eI eO a s call h1 h2 h3 _ h4 h5
    exact C_correctLO program compiled f eI eO a s call h1 h2 h3 h4 h5
  · have m : StartWitness.Fits (2 ^ 31) code input ol wl := by unfold StartWitness.Fits at fit ⊢; omega
    obtain ⟨s, call, h, ho, hw⟩ := StartWitness.riscv_start_exists code input ol wl small m
    exact ⟨s, call, h, ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩, ho, hw⟩

/-- PLANTED: the right output with an error number (-34, -12) or with the 1 of before 2027 is refused -/
theorem compileC_right_must_say_0 : ¬ RightButSays riscv (fun _ _ => True) (fun _ _ => True) compileC outputFlag ∧ ¬ RightButSays riscv (fun _ _ => True) (fun _ _ => True) compileC oomFlag ∧ ¬ RightButSays riscv (fun _ _ => True) (fun _ _ => True) compileC 1 :=
  ⟨right_must_say_0 compileC_ends (by decide), right_must_say_0 compileC_ends (by decide), right_must_say_0 compileC_ends (by decide)⟩

/-- **the two statements stand together**: correct, and it serves the listed programs -/
theorem compileC_correct_serves : (CompileCorrect riscv compileC) ∧ (CompileServes compileC SrcC.mk) := ⟨C_correctLO, compileC_serves⟩

theorem compileC_long : EndsLong riscv (fun _ _ => True) (fun _ _ => True) compileC := by
  rw [compileC_eq]
  refine ends_long_gen (fun program compiled f eI eO a s call h1 h2 h3 _ h4 => C_reportsO program compiled f eI eO a s call h1 h2 h3 h4) (fun code input ol wl small fit => ?_) rv_gives
  have m : StartWitness.Fits (2 ^ 31) code input ol wl := by unfold StartWitness.Fits at fit ⊢; omega
  obtain ⟨s, call, h, ho, hw⟩ := StartWitness.riscv_start_exists code input ol wl small m
  exact ⟨s, call, h, ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩, ho, hw⟩

/-- PLANTED: another number is refused, the one before 2027 too -/
theorem compileC_other_refused : ¬ SaysOther riscv (fun _ _ => True) (fun _ _ => True) compileC 0 ∧
    ¬ SaysOther riscv (fun _ _ => True) (fun _ _ => True) compileC oomFlag ∧ ¬ SaysOther riscv (fun _ _ => True) (fun _ _ => True) compileC 0xFFFFFFFFFFFFFFFD :=
  ⟨says_other_refused compileC_long (by decide), says_other_refused compileC_long (by decide), says_other_refused compileC_long (by decide)⟩

theorem compileC_small : EndsSmall riscv (fun _ _ => True) (fun _ _ => True) compileC := by
  rw [compileC_eq]
  refine ends_small_gen (fun program compiled f eI eO a s call h1 h2 h3 _ h4 => C_reportsO program compiled f eI eO a s call h1 h2 h3 h4) (fun code input ol wl small fit => ?_) rv_gives
  have m : StartWitness.Fits (2 ^ 31) code input ol wl := by unfold StartWitness.Fits at fit ⊢; omega
  obtain ⟨s, call, h, ho, hw⟩ := StartWitness.riscv_start_exists code input ol wl small m
  exact ⟨s, call, h, ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩, ho, hw⟩

/-- PLANTED: another number is refused, the one before 2027 too -/
theorem compileC_small_other_refused : ¬ SmallSaysOther riscv (fun _ _ => True) (fun _ _ => True) compileC 0 ∧
    ¬ SmallSaysOther riscv (fun _ _ => True) (fun _ _ => True) compileC outputFlag ∧ ¬ SmallSaysOther riscv (fun _ _ => True) (fun _ _ => True) compileC 0xFFFFFFFFFFFFFFFF :=
  ⟨small_other_refused compileC_small (by decide), small_other_refused compileC_small (by decide), small_other_refused compileC_small (by decide)⟩

/-- **the copy program runs for a caller with compressed instructions**: on every input, from a correct start whose return address is 2 mod 4, it arrives there with its answer -/
theorem compileC_returns_two (input : List UInt8) (h : input.length ≤ maxInput) :
    ∃ compiled, compileC ⟨copyProgram.text.toUTF8.toList⟩ = some compiled ∧
    ∃ (s finish : riscv.State) (call : Call), StartCorrect riscv s call compiled.code input ∧ call.returnAddress.toNat % 4 = 2 ∧
      readMemory (riscv.observe s) call.returnAddress 4 = some [1, 0, 1, 0] ∧ RunsTo riscv call.returnAddress s finish ∧
      (riscv.observe finish).register riscv.mapping.status = 0 ∧ readMemory (riscv.observe finish) call.outputAddress input.length = some input := by
  have hp : copyProgram ∈ named := List.mem_cons_self ..
  have g := rv_gives _ hp
  have compiles := compiled_of rv_gives _ hp
  refine ⟨_, compiles, ?_⟩
  have m : maxInput = 2 ^ 20 := rfl
  obtain ⟨s, call, hs, here, two, ho, hw⟩ := StartWitness.riscv_return_two (mC copyProgram.text.toUTF8.toList) input input.length (memoryRoom input.length) h
    (by have := g.2; unfold StartWitness.Fits memoryRoom; omega)
  obtain ⟨finish, run, ok, out, -⟩ := C_correctLO (α := { l : List UInt8 // l.length ≤ maxInput }) (β := List UInt8)
    ⟨copyProgram.text.toUTF8.toList⟩ _ (fun a => copyProgram.meaning a.val) Subtype.val id ⟨input, h⟩ s call compiles
    (fun a => named_mean _ hp a.val a.property) hs (Nat.le_of_eq ho.symm)
    (by rw [hw]; simpa [memoryNeeded, peak, inUse] using named_space _ hp input h)
  exact ⟨s, finish, call, hs, two, here, run, ok, out⟩

theorem compileC_wrong_refused : Refused compileC := wrong_refused _

#print axioms compileC_serves
#print axioms compileC_ends
#print axioms compileC_right_must_say_0
#print axioms compileC_wrong_refused
#print axioms compileC_returns_two
#print axioms compileC_correct_serves
#print axioms compileC_long
#print axioms compileC_other_refused
#print axioms compileC_small
#print axioms compileC_small_other_refused
end MemBound

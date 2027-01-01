/- The RISC-V instance of the generic top theorems (Main/TopOn.lean): Gen's bytes ARE the RISC-V code bytes of its J
program (`rv_enc`), so C's driver `mC` is a generator for `rvTarget` (`rv_gen`) and `compileGen mC = compileC`, so `CompileCorrect riscv compileC` and `CompileRuns riscv compileC`
follow from `rvLaws`. -/
import Nano.Main.NeverFull
import Nano.Run.MaskedRv
namespace NanoMain
open Proven.Top Proven.Top.Alloc JT

theorem le4_wbyte (v : UInt64) :
    SimW.le4 v = [wbyte (BitVec.ofNat 32 v.toNat) 0, wbyte (BitVec.ofNat 32 v.toNat) 1,
      wbyte (BitVec.ofNat 32 v.toNat) 2, wbyte (BitVec.ofNat 32 v.toNat) 3] := by
  simp only [SimW.le4, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;>
    simp [wbyte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt64.toNat_shiftRight] <;> omega

theorem flat_rv : ∀ (Cj : List CallProbe.J), (Cj.map CallProbe.encG).map UInt64.toNat = Cj.map SimW.encJX →
    (Cj.map CallProbe.encG).flatMap SimW.le4 = tbytes rvTarget Cj
  | [], _ => rfl
  | j :: Cj, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := flat_rv Cj h.2
    unfold tbytes at ih ⊢
    simp only [List.map_cons, List.flatMap_cons, ih, le4_wbyte, h.1]
    rfl

/-- Gen's bytes are the RISC-V code bytes of its J program -/
theorem rv_enc : EncOK rvTarget id := by
  refine ⟨rfl, fun c Cj hc hw _ => ⟨?_, trivial⟩⟩
  have e0 : (0 : UInt64) = UInt64.ofNat 0 := rfl
  rw [id, e0, SimW.g40_bytes c _ (by rw [List.length_map]; omega) 16777216 0 [] (by rw [List.length_map]; omega)
    (by omega)]
  simpa using flat_rv Cj (Templates.words_encJX (fun j hj => (hw j hj).1))

theorem rv_gen : GenOK rvTarget mC := by
  have h := genOK_of_enc rv_enc
  rwa [Function.id_comp] at h

theorem compileGen_mC : compileGen mC = compileC := rfl

/-- **C is correct** (RISC-V): the generic `C_correct_on` for `rvTarget` -/
theorem C_correctLO : CompileCorrect riscv compileC := by
  rw [← compileGen_mC]; exact correct_of_masked (by decide) fun ret b => C_correct_on (rvMaskedLaws ret b) mC rv_gen (Nat.le_refl (2 ^ 31))

/-- **C runs correctly with any work block** (owner's `CompileRuns`, RISC-V: the generic `C_runs_on` for `rvTarget`):
return to the caller, memory changed only in the work block and the result prefix of the output block, callee-saved
registers kept, configured, and out of memory reported (a0 = −12) exactly when the work block is smaller than
`memoryNeeded`. -/
theorem C_runsO : CompileRuns riscv compileC := by
  rw [← compileGen_mC]; exact runs_of_masked (by decide) fun ret b => C_runs_on (rvMaskedLaws ret b) mC rv_gen (Nat.le_refl (2 ^ 31))

/-- **every run of C's code** (RISC-V: the generic `C_outcome_g` for `rvTarget`): a clean stop with status −12 or −105, or
the output -/
theorem C_outcomeO : CompileOutcome riscv (fun _ _ _ _ => True) compileC :=
  outcome_of_masked (ldM := fun _ _ _ _ _ _ => True) (by decide) (fun _ _ _ => trivial) fun ret b =>
    C_outcome_g (laws_toG (rvMaskedLaws ret b)) masked_stops mC (genOK_toG (T := rvMasked ret b) rv_gen) (Nat.le_refl (2 ^ 31))

/-- **too little work memory, or output that does not fit its block: reported, and the block is left alone** (Spec's `CompileReports`) -/
theorem C_reportsO : CompileReports riscv compileC := reports_of_outcome C_outcomeO

/-- **with enough work memory no list is ever full** (RISC-V: the generic `never_full_g`) -/
theorem never_full_rv : NeverFull riscv (fun _ _ _ _ => True) compileC :=
  never_full_g (laws_toG rvLaws) mC (genOK_toG rv_gen) (by decide)

/-- `C_runsO` under the former premise `ShiftInv` (D's `shiftInv` proves it; kept as a REVIEW root) -/
theorem C_runs (_HS : ∀ p, GenP p → LinearK p → ShiftInv (fun _ => none) p) : CompileRuns riscv compileC := C_runsO

end NanoMain

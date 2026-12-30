/- Nano/Main/Frees: **the frees, end to end** (RISC-V).  Of the ownership stage only its checks are trusted by the proof: `StageOut p p'` is what they give for the program p'
that goes to the generator, and it says that p' has the value of p, the program of the text, which knows no `free`.  So the machine code that is made of p' leaves the
value of p.  No assumption about what the stage wrote.  An example, a program that really frees: `NanoMain.Audit.free_applies` (Nano/Tests/AuditWitness). -/
import Nano.Main.RvTop
namespace NanoMain
open Proven Proven.Top Proven.Top.Alloc ParSpec

theorem code_with_frees_has_value_without {x : List UInt8} (hne : mC x ≠ []) (hx : x.length ≤ 2 ^ 20) :
    ∃ p p', pOf x = some p ∧ StageOut p p' ∧ mC x = C.g41 x (serialize p') ∧
      ∀ (inp y : List UInt8) (startState : riscv.State) (call : Call), Sem κC p inp = .ok y → StartCorrect riscv startState call (mC x) inp →
        y.length ≤ call.outputLength → max 16 (Msp p' inp) ≤ call.workLength →
        ∃ finishState, Runs riscv startState finishState ∧ (riscv.observe finishState).programCounter = call.returnAddress ∧
          (riscv.observe finishState).register riscv.mapping.status ≠ oomFlag ∧
          readMemory (riscv.observe finishState) call.outputAddress y.length = some y := by
  obtain ⟨ts, p, p', -, -, -, hpo, hS, hg, -, hm⟩ := compiler_correctG (fun _ _ => Templates.parsed_bnd) x hx hne
  refine ⟨p, p', hpo, hS, hm, fun inp y startState call hy hs ho hw => ?_⟩
  have hc : compileC ⟨x⟩ = some ⟨mC x, 1, fun inp => [.alloc (spaceC x inp)]⟩ := by unfold compileC; rw [ite_eq_left ⟨hne, hx⟩]
  have hv : Computes (⟨x⟩ : SrcC) (fun _ : Unit => y) (fun _ => inp) id := fun _ => by
    change srcRun ⟨x⟩ inp = _
    simp [srcRun, hpo, hy, Except.toOption]
  have hsp : spaceC x inp = max 16 (Msp p' inp) := by unfold spaceC; rw [hg]
  obtain ⟨fin, h1, h2, h3, h4, -⟩ := C_correctLO ⟨x⟩ _ (fun _ : Unit => y) (fun _ => inp) id () startState call hc hv hs ho
    (by simpa [memoryNeeded, peak, inUse, hsp] using hw)
  exact ⟨fin, h1, h2, h3, h4⟩
end NanoMain

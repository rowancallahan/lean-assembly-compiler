/- Nano/Tests/ByHand/AppliesRv: the theorem about the compiler with routines, used for the program of Applies on the RISC-V model. -/
import Nano.Tests.ByHand.Applies
import Nano.Main.RvTop
namespace NanoMain.ByHandApplies
open Proven Proven.Top Proven.Top.Alloc ParSpec Templates

/-- **the theorem about the compiler with routines, used for this program on the RISC-V model**: the code with `swap01` in it returns and has written `[7]`.  Open: the
parser's run `hy`, checked by running it (Testing/nano/memory/byhand/test.py), the start state, and that the blocks are large enough. -/
theorem applies (hy : C.y16 (C.t10 (C.s10 text)) = serialize p) : ∃ y, codeWith id B text = .ok y ∧
    ∀ (inp : List UInt8) (startState : riscv.State) (call : Call), StartCorrect riscv startState call y inp → 1 ≤ call.outputLength →
      max 16 (MspV (ovOf B p) p' inp) ≤ call.workLength →
      ∃ finishState, Runs riscv startState finishState ∧ (riscv.observe finishState).programCounter = call.returnAddress ∧
        (riscv.observe finishState).register riscv.mapping.status ≠ oomFlag ∧
        readMemory (riscv.observe finishState) call.outputAddress 1 = some [7] := by
  obtain ⟨y, h⟩ := compiles hy
  refine ⟨y, h, fun inp s call hs ho hm => ?_⟩
  have hsp : spaceWith B text inp = max 16 (MspV (ovOf B p) p' inp) := by
    have h := hand hy
    simp only [B] at h ⊢; simp only [spaceWith, h]
  have hc : compileWith id B ⟨text⟩ = some ⟨y, 1, fun inp => [.alloc (spaceWith B text inp)]⟩ := by simp only [compileWith, h]
  obtain ⟨fin, h1, h2, h3, h4, -⟩ := cc_of_P riscv_halts (with_correct rvLaws id rv_enc (by decide) B) ⟨text⟩ _ (fun _ : List UInt8 => ([7] : List UInt8)) id id inp s call hc computes
    hs ho (by simpa [memoryNeeded, peak, inUse, hsp] using hm)
  exact ⟨fin, h1, h2, h3, h4⟩
end NanoMain.ByHandApplies

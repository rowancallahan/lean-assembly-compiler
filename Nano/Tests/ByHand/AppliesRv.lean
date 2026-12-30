/- Nano/Tests/ByHand/AppliesRv: the theorem about the compiler with routines, used for the program of Applies on the RISC-V model. -/
import Nano.Tests.ByHand.Applies
import Nano.Main.RvTop
namespace NanoMain.ByHandApplies
open Proven Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- the theorem for any table and any program that writes the same `out` for every input; stated in general, so that Lean never unfolds the program -/
theorem on_riscv {b : ByHand} {B : List ByHand} {x y out : List UInt8} {p p' : List DefA} {c : List CallProbe.J} (h1 : handProg (b :: B) x = .ok (p, p', c))
    (h : codeWith id (b :: B) x = .ok y) (hv : Computes (⟨x⟩ : SrcC) (fun _ : List UInt8 => out) id id) (inp : List UInt8) (startState : riscv.State) (call : Call)
    (hs : StartCorrect riscv startState call y inp) (ho : out.length ≤ call.outputLength) (hm : max 16 (MspV (ovOf (b :: B) p) p' inp) ≤ call.workLength) :
    ∃ finishState, Runs riscv startState finishState ∧ (riscv.observe finishState).programCounter = call.returnAddress ∧
      (riscv.observe finishState).register riscv.mapping.status ≠ oomFlag ∧ readMemory (riscv.observe finishState) call.outputAddress out.length = some out := by
  have hsp : spaceWith (b :: B) x inp = max 16 (MspV (ovOf (b :: B) p) p' inp) := by simp only [spaceWith, h1]
  have hc : compileWith id (b :: B) ⟨x⟩ = some ⟨y, 1, fun inp => [.alloc (spaceWith (b :: B) x inp)]⟩ := by simp only [compileWith, h]
  obtain ⟨fin, a1, a2, a3, a4, -⟩ := cc_of_P riscv_halts (with_correct rvLaws id rv_enc (by decide) (b :: B)) ⟨x⟩ _ (fun _ : List UInt8 => out) id id inp startState call hc hv
    hs ho (by simpa [memoryNeeded, peak, inUse, hsp] using hm)
  exact ⟨fin, a1, a2, a3, a4⟩

/-- **the theorem about the compiler with routines, used for this program on the RISC-V model**: the code with `swap01` in it returns and has written `[7]`.  Open: the
parser's run `hy`, checked by running it (Testing/nano/memory/byhand/test.py), the start state, and that the blocks are large enough. -/
theorem applies (hy : C.y16 (C.t10 (C.s10 text)) = serialize p) : ∃ y, codeWith id B text = .ok y ∧
    ∀ (inp : List UInt8) (startState : riscv.State) (call : Call), StartCorrect riscv startState call y inp → 1 ≤ call.outputLength →
      max 16 (MspV (ovOf B p) p' inp) ≤ call.workLength →
      ∃ finishState, Runs riscv startState finishState ∧ (riscv.observe finishState).programCounter = call.returnAddress ∧
        (riscv.observe finishState).register riscv.mapping.status ≠ oomFlag ∧
        readMemory (riscv.observe finishState) call.outputAddress 1 = some [7] := by
  obtain ⟨y, h⟩ := compiles hy
  exact ⟨y, h, fun inp s call hs ho hm => on_riscv (hand hy) h computes inp s call hs ho hm⟩
end NanoMain.ByHandApplies

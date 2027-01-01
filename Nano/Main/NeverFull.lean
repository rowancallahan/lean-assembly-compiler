/- Nano/Main/NeverFull: **with enough work memory no list is ever full.**  The longest list has 2^28 numbers, 2 GiB; the heap lies between 2^31 and 2^32, so a block of that size does not
fit (`semAtF_lo`, Nano/SelfHost/Bridge/TopOk.lean).  So a run that has the memory it needs never stops with status −105, and `NoCap` need not be assumed for it. -/
import Nano.Main.CleanStop
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- a correctly started run of a compiled program with enough work memory: the program does not reach the capacity on this input, if it does not reach a Nat of 2^64 or more -/
def NeverFull (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
    ((compile (SrcC.mk src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) →
      ∀ p, (pOf src = some p) → (¬ BigNat p input) → Sem κC p input ≠ .error .cap

/-- **with enough work memory no list is ever full, on any general target** -/
theorem never_full_g {T : GTarget} (L : T.Laws) (gen : List UInt8 → List UInt8) (hE : GenOKG T gen) (hwin : 2 ^ 31 ≤ T.M.ramStart) : NeverFull T.M T.loader (compileGen gen) := by
  intro x compiled input s call ⟨compiles, sc, hld, hmem⟩ p' hp' hn hS
  unfold compileGen at compiles
  split at compiles
  · rename_i hc
    cases Option.some.inj compiles
    obtain ⟨p0, p, hG, hsp, hpo, hS0⟩ := src_prog (hE x hc.1).1 hc.2
    have hMN : memoryNeeded ⟨gen x, 1, fun inp => [.alloc (spaceC x inp)]⟩ input = max 16 (Msp p input) := by
      simp [memoryNeeded, peak, inUse, hsp]
    rw [hMN] at hmem
    obtain rfl : p0 = p' := Option.some.inj (hpo.symm.trans hp')
    have c1 := (blocks_of L sc).workLo; have c2 := (blocks_of L sc).workHi; have r32 := L.ram.2
    exact not_full hG.gen hG.lin sc.inputSmall sc.workAligned (by omega) (by omega) hmem (hS0.full hpo hS hn)
  · cases compiles
end NanoMain

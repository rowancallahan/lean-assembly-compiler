/- Nano/Main/NeverFull: **with enough work memory no list is ever full.**  The longest list has 2^28 numbers, 2 GiB; the heap lies between 2^31 and 2^32, so a block of that size does not
fit (`semAtF_lo`, Nano/SelfHost/Bridge/TopOk.lean).  So a run that has the memory it needs never stops with status −105, and `NoCap` need not be assumed for it. -/
import Nano.Main.CleanStop
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec Templates JT

/-- a correctly started run of a compiled program with enough work memory: the program does not reach the capacity on this input (the conclusion is `ExprSpec.NoCap src input`, written out) -/
def NeverFull (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (src : List UInt8) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
    ((compile (SrcC.mk src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
      (memoryNeeded compiled input ≤ call.workLength)) → ∀ p, (pOf src = some p) → Sem κC p input ≠ .error .cap

/-- a full list needs more than there is between 2^31 and 2^32 -/
theorem not_full {p : List DefA} (hP : GenP p) (hL : LinearK p) {x : List UInt8} (hx : x.length ≤ 2 ^ 20) {wb wl : Nat} (h8 : wb % 8 = 0) (h31 : 2 ^ 31 ≤ wb)
    (h32 : wb + wl ≤ 2 ^ 32) (hmem : max 16 (Msp p x) ≤ wl) : SemF κC p x ≠ .error .cap := by
  intro hSem
  have hl16 := Nat.le_max_left 16 (Msp p x)
  have hlM := Nat.le_max_right 16 (Msp p x)
  have h24 : 248 ≤ Msp p x := Msp_ge (ov := fun _ => none) p x
  have e : (wb + wl) / 8 * 8 - 8 = wb + 16 + (wl / 8 * 8 - 24) := by omega
  obtain ⟨a, l, H', -, -, hS⟩ | hr | ⟨hr, -⟩ := gen_all hP (OvOK.none hP hL) x hx [] (wb + 16) ((wb + wl) / 8 * 8 - 8)
    (startH (wb + 16)) (.start (by omega) (by unfold nSizes; omega) (by omega))
  · rw [hSem] at hS; cases hS
  · have hr' : RSV (fun _ => none) p x [] (wb + 16) (wl / 8 * 8 - 24) = .error .room := by unfold RSV; rw [← e]; exact hr
    have := room_lt (by omega) (by omega) (by omega) hr'
    have hle : Msp p x ≤ wl := Nat.le_trans hlM hmem
    unfold Msp MspV at hle; omega
  · have T := semAtF_lo (pcOf κC (wb + 16) (UInt64.ofNat x.length) (inpW x) [] (fun _ => none)) p ((wb + wl) / 8 * 8 - 8) (fun _ _ q => by cases q) (p.length - 1) []
      ((wb + wl) / 8 * 8 - 8) (startH (wb + 16)) (Nat.le_refl _) (by show wb + 16 + 8 * nSizes + 8 ≤ _; unfold nSizes; omega)
    rw [hr] at T
    have T : wb + 16 + 16 + 8 * maxRoom ≤ (wb + wl) / 8 * 8 - 8 := T rfl
    have : maxRoom = 268435456 := by decide
    omega

/-- **with enough work memory no list is ever full, on any general target** -/
theorem never_full_g {T : GTarget} (L : T.Laws) (gen : List UInt8 → List UInt8) (hE : GenOKG T gen) (hwin : 2 ^ 31 ≤ T.M.ramStart) : NeverFull T.M T.loader (compileGen gen) := by
  intro x compiled input s call ⟨compiles, sc, hld, hmem⟩ p' hp' hS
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
    exact not_full hG.gen hG.lin sc.inputSmall sc.workAligned (by omega) (by omega) hmem (hS0.cap hS)
  · cases compiles
end NanoMain

/- rv2arm meets the generic `EncOK` for the ARM adapter: Gen's bytes are its words' little-endian bytes (`g40_le4`, GenWords.lean),
rv2arm turns them into the blocks' bytes (`ArmRA.rv2arm_ok`), which are `tbytes (armTarget M X W)` (`bytes_tbytes`). -/
import Nano.Main.TopOn
import Nano.Run.ArmTarget
import Nano.Run.ArmRA3
import Nano.Run.GenWords
namespace NanoMain
open Proven.Top JT CallProbe ArmEnc

theorem le4_wb (W : Nat) :
    JBits.le4 W.toUInt64 = [wbyte (BitVec.ofNat 32 W) 0, wbyte (BitVec.ofNat 32 W) 1, wbyte (BitVec.ofNat 32 W) 2,
      wbyte (BitVec.ofNat 32 W) 3] := by
  simp only [JBits.le4, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;>
    simp [wbyte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt64.toNat_shiftRight, Nat.toUInt64_eq] <;> omega

theorem bytes_tbytes {M : Machine} {X W : M.State → Nat → Prop} :
    ∀ Cj : List J, Cj.flatMap ArmRA.bytesJ = tbytes (armTarget M X W) Cj
  | [] => rfl
  | j :: Cj => by
    unfold tbytes at *
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, bytes_tbytes Cj]
    congr 1
    show (blockJ j).flatMap (fun W => JBits.le4 W.toUInt64) = ((blockJ j).map (BitVec.ofNat 32)).flatMap _
    rw [List.flatMap_map]; congr 1; funext W; exact le4_wb W

/-- **rv2arm is a correct ARM encoder** for the generic top theorems -/
theorem rv2arm_enc {M : Machine} {X W : M.State → Nat → Prop} : EncOK (armTarget M X W) ArmRA.rv2arm := by
  refine ⟨rfl, fun c Cj hc hJ hne => ?_⟩
  have e : C.g40 16777216 c (Cj.map encG) 0 [] = (Cj.map encG).flatMap JBits.le4 := by
    have := g40_le4 c (Cj.map encG) (by simp; omega) 16777216 0 [] (by simp; omega) (by omega)
    simpa using this
  rw [e] at hne ⊢
  obtain ⟨h1, h2⟩ := ArmRA.rv2arm_ok Cj hc hJ hne
  exact ⟨by rw [h1]; exact bytes_tbytes Cj, h2⟩

end NanoMain

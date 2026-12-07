/- Kraken-bound: Kraken's data memory (`Mem.loadInt` / `Mem.storeInt`, 8 and 1 bytes) against J's little-endian
cell bytes `cbyte`. -/
import X86K.KBase
set_option autoImplicit false
namespace X86K
open Proven.Top JT

theorem toBytes8 (v : UInt64) : Int.toBytes 8 v.toBitVec.toInt =
    [cbyte v 0, cbyte v 1, cbyte v 2, cbyte v 3, cbyte v 4, cbyte v 5, cbyte v 6, cbyte v 7] := by
  have hx := BitVec.toInt_eq_toNat_cond v.toBitVec
  have hv := v.toNat_lt
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.1
    simp only [cbyte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat]
    simp only [UInt64.toNat_toBitVec] at hx
    split at hx <;> rw [hx] <;> simp <;> omega

theorem ofBytes8 (v : UInt64) :
    Int.ofBytes [cbyte v 0, cbyte v 1, cbyte v 2, cbyte v 3, cbyte v 4, cbyte v 5, cbyte v 6, cbyte v 7] = v.toNat := by
  have hv := v.toNat_lt
  simp only [Int.ofBytes, List.foldr, cbyte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]; omega

theorem load8 (m : DataMem) (a : BitVec 64) (v : UInt64)
    (h : ∀ k < 8, m[a + BitVec.ofNat 64 k]? = some (cbyte v k)) : Mem.loadInt m a 8 = some (v.toNat : Int) := by
  unfold Mem.loadInt Mem.loadBytes
  have e : ((List.range 8).map (fun i => m.get? (a + BitVec.ofNat 64 i))) =
      [some (cbyte v 0), some (cbyte v 1), some (cbyte v 2), some (cbyte v 3), some (cbyte v 4), some (cbyte v 5),
        some (cbyte v 6), some (cbyte v 7)] := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
      h 6 (by decide), h 7 (by decide)]
  rw [e]
  have := ofBytes8 v
  simp [List.mapM_cons] at this ⊢
  exact this

theorem store8_get (m : DataMem) (a p : BitVec 64) (v : UInt64) :
    (Mem.storeInt m a 8 v.toBitVec.toInt)[p]? = if (p - a).toNat < 8 then some (cbyte v (p - a).toNat) else m[p]? := by
  unfold Mem.storeInt Mem.storeBytes
  show (m ∪ (Int.toBytes 8 v.toBitVec.toInt).At a)[p]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length]), toBytes8]
  split
  · rename_i h
    have : (p - a).toNat = 0 ∨ (p - a).toNat = 1 ∨ (p - a).toNat = 2 ∨ (p - a).toNat = 3 ∨ (p - a).toNat = 4 ∨
      (p - a).toNat = 5 ∨ (p - a).toNat = 6 ∨ (p - a).toNat = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> simp [e]
  · rename_i h
    rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; simp

end X86K

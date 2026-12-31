/- Kraken-bound: Kraken's data memory (`Mem.loadInt` / `Mem.storeInt`, 8 and 1 bytes) against J's little-endian
cell bytes `cbyte`. -/
import X86K.KBase
set_option autoImplicit false
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

theorem toBytes8 (vl : UInt64) : Int.toBytes 8 vl.toBitVec.toInt =
    [cbyte vl 0, cbyte vl 1, cbyte vl 2, cbyte vl 3, cbyte vl 4, cbyte vl 5, cbyte vl 6, cbyte vl 7] := by
  have hx := BitVec.toInt_eq_toNat_cond vl.toBitVec
  have hv := vl.toNat_lt
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.1
    simp only [cbyte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat]
    simp only [UInt64.toNat_toBitVec] at hx
    split at hx <;> rw [hx] <;> simp <;> omega

theorem ofBytes8 (vl : UInt64) :
    Int.ofBytes [cbyte vl 0, cbyte vl 1, cbyte vl 2, cbyte vl 3, cbyte vl 4, cbyte vl 5, cbyte vl 6, cbyte vl 7] = vl.toNat := by
  have hv := vl.toNat_lt
  simp only [Int.ofBytes, List.foldr, cbyte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]; omega

theorem load8 (m : DataMem) (a : BitVec 64) (vl : UInt64)
    (h : ∀ k < 8, m[a + BitVec.ofNat 64 k]? = some (cbyte vl k)) : Mem.loadInt m a 8 = some (vl.toNat : Int) := by
  unfold Mem.loadInt Mem.loadBytes
  have e : ((List.range 8).map (fun i => m.get? (a + BitVec.ofNat 64 i))) =
      [some (cbyte vl 0), some (cbyte vl 1), some (cbyte vl 2), some (cbyte vl 3), some (cbyte vl 4), some (cbyte vl 5),
        some (cbyte vl 6), some (cbyte vl 7)] := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
      h 6 (by decide), h 7 (by decide)]
  rw [e]
  have := ofBytes8 vl
  simp [List.mapM_cons] at this ⊢
  exact this

theorem store8_get (m : DataMem) (a p : BitVec 64) (vl : UInt64) :
    (Mem.storeInt m a 8 vl.toBitVec.toInt)[p]? = if (p - a).toNat < 8 then some (cbyte vl (p - a).toNat) else m[p]? := by
  unfold Mem.storeInt Mem.storeBytes
  show (m ∪ (Int.toBytes 8 vl.toBitVec.toInt).At a)[p]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length]), toBytes8]
  split
  · rename_i h
    have : (p - a).toNat = 0 ∨ (p - a).toNat = 1 ∨ (p - a).toNat = 2 ∨ (p - a).toNat = 3 ∨ (p - a).toNat = 4 ∨
      (p - a).toNat = 5 ∨ (p - a).toNat = 6 ∨ (p - a).toNat = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> simp [e]
  · rename_i h
    rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; simp

theorem load_some8 (m : DataMem) (a : BitVec 64) (h : ∀ k < 8, (m[a + BitVec.ofNat 64 k]?).isSome) :
    ∃ i, Mem.loadInt m a 8 = some i := by
  have g : ∀ k < 8, ∃ y, m[a + BitVec.ofNat 64 k]? = some y := fun k hk => Option.isSome_iff_exists.1 (h k hk)
  obtain ⟨y0, h0⟩ := g 0 (by decide); obtain ⟨y1, h1⟩ := g 1 (by decide); obtain ⟨y2, h2⟩ := g 2 (by decide)
  obtain ⟨y3, h3⟩ := g 3 (by decide); obtain ⟨y4, h4⟩ := g 4 (by decide); obtain ⟨y5, h5⟩ := g 5 (by decide)
  obtain ⟨y6, h6⟩ := g 6 (by decide); obtain ⟨y7, h7⟩ := g 7 (by decide)
  unfold Mem.loadInt Mem.loadBytes
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, Std.ExtHashMap.get?_eq_getElem?]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact ⟨Int.ofBytes [y0, y1, y2, y3, y4, y5, y6, y7], by simp [List.mapM_cons]⟩

theorem load_some1 (m : DataMem) (a : BitVec 64) (y : UInt8) (h : m[a]? = some y) :
    Mem.loadInt m a 1 = some (y.toNat : Int) := by
  unfold Mem.loadInt Mem.loadBytes
  have e : a + BitVec.ofNat 64 0 = a := by simp
  simp [Std.ExtHashMap.get?_eq_getElem?, e, h, Int.ofBytes]

theorem toBytes1 (vl : UInt64) : Int.toBytes 1 (vl.toBitVec.extractLsb' 0 8).toInt = [cbyte vl 0] := by
  have hx := BitVec.toInt_eq_toNat_cond (vl.toBitVec.extractLsb' 0 8)
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  apply UInt8.toNat_inj.1
  simp only [cbyte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec] at hx
  split at hx <;> rw [hx] <;> simp <;> omega

theorem store1_get (m : DataMem) (a p : BitVec 64) (vl : UInt64) :
    (Mem.storeInt m a 1 (vl.toBitVec.extractLsb' 0 8).toInt)[p]? =
      if (p - a).toNat < 1 then some (cbyte vl (p - a).toNat) else m[p]? := by
  unfold Mem.storeInt Mem.storeBytes
  show (m ∪ (Int.toBytes 1 (vl.toBitVec.extractLsb' 0 8).toInt).At a)[p]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length]), toBytes1]
  split
  · rename_i h
    have e : (p - a).toNat = 0 := by omega
    simp [e]
  · rename_i h
    rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; simp

end X86K

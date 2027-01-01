/- Byte-level facts about Kraken's data memory and registers used by the M1 proof. -/
import X86K.M1
namespace X86K
open Proven.Top
open Kraken (Labels)
open Kraken.X64 hiding MachineState

theorem get_storeInt1 (m : DataMem) (a k : BitVec 64) (v : Int) :
    (Mem.storeInt m a 1 v)[k]? = if k = a then some ((v % 2 ^ 8).toNat.toUInt8) else m[k]? := by
  unfold Mem.storeInt Mem.storeBytes
  show (m ∪ (Int.toBytes 1 v).At a)[k]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length])]
  by_cases h : k = a
  · subst h; simp [Int.toBytes, Int.take]
  · have hk : k.toNat ≠ a.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    have : (18446744073709551616 - a.toNat + k.toNat) % 18446744073709551616 ≠ 0 := by
      have := k.isLt; have := a.isLt; omega
    simp [h, Int.toBytes, List.getElem?_cons, this]

theorem low_byte (b : UInt8) :
    ((BitVec.extractLsb' 0 8 (BitVec.extractLsb' 0 (64 - 0) (BitVec.setWidth 64 b.toBitVec))).toInt
      % 2 ^ 8).toNat.toUInt8 = b := by
  apply UInt8.toNat_inj.mp
  have hb := b.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  split <;> simp <;> omega

theorem stB_get (m : DataMem) (a k : BitVec 64) (regs : Reg64s) (b : UInt8)
    (hr : regs.r9 = UInt64.ofBitVec (BitVec.setWidth 64 b.toBitVec)) :
    (stB m a regs)[k]? = if k = a then some b else m[k]? := by
  rw [stB, get_storeInt1]
  simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.drop, BitVec.take, hr, Width.bits]
  rw [low_byte]

end X86K

/- Nano/Base/U64: facts about `UInt64` and about naturals held in a word (`n.toUInt64`), shared by the stage proofs.
Lean core only: every stage folder may import this file. One statement lives here once; the per-proof copies
(`tU`, `tN`, `tn24`, `toU_toNat`, `uadd`, `tn_add`, `andm`, ...) were removed (Testing/notes/DUP_NANO.md).
Words that are written `u n` (`UInt64.ofNat n`) have their own lemmas in Nano/Ownership/OwnPBase.lean (`OwnP.u_*`). -/
namespace U64

/-! ## `Nat.toUInt64` and `UInt64.toNat` -/
theorem toU_toNat (n : Nat) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by simp [Nat.toUInt64]; omega

theorem toNat_toU (x : UInt64) : x.toNat.toUInt64 = x := by simp [Nat.toUInt64]

theorem toU_inj (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a.toUInt64 = b.toUInt64) : a = b := by
  have e := congrArg UInt64.toNat h
  rwa [toU_toNat a ha, toU_toNat b hb] at e

theorem toU_lt (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (a.toUInt64 < b.toUInt64) ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, toU_toNat a ha, toU_toNat b hb]

/-! ## addition without wrap-around -/
theorem toNat_add (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; omega

theorem toU_add (a b : Nat) (h : a + b < 2 ^ 64) : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_add _ _ (by rw [toU_toNat a (by omega), toU_toNat b (by omega)]; exact h),
    toU_toNat a (by omega), toU_toNat b (by omega), toU_toNat _ h]

theorem toU_succ (a : Nat) (h : a + 1 < 2 ^ 64) : a.toUInt64 + 1 = (a + 1).toUInt64 := toU_add a 1 h

/-! ## products, masks, bits -/
theorem mul_ne (a b : UInt64) (h : a * b ≠ 0) : (a ≠ 0) ∧ (b ≠ 0) := by
  constructor <;> (intro e; subst e; simp at h)

/-- the low byte of a natural -/
theorem land255 (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

theorem getLsbD_255 (j : Nat) : (255#64).getLsbD j = decide (j < 8) := by
  rw [BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : j < 8 <;> simp [h] <;> omega

theorem ofInt_bv (x : Int) : (UInt64.ofInt x).toBitVec = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
  unfold UInt64.ofInt; rw [UInt64.toNat_ofNat']
  have h1 : (0 : Int) ≤ x % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  omega

end U64

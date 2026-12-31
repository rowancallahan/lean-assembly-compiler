/- facts.lean: what the operators of `UInt32` mean on the `UInt64` that holds the value, for all values: the right-hand sides are what the rules write (`ParSpec.wordOp`, `mark`).
Run: `lean Testing/nano/arrays/uint32/facts.lean`; the last lines print the axioms. -/
namespace U32
theorem cut (x : UInt64) : (x &&& 4294967295).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
theorem amt (x : UInt64) : (x &&& 31).toNat = x.toNat % 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5
theorem amt32 (x : UInt32) : (x.toUInt64 &&& 31).toNat = x.toNat % 32 := by rw [amt]; simp
theorem add (a b : UInt32) : (a + b).toUInt64 = (a.toUInt64 + b.toUInt64) &&& 4294967295 := by
  apply UInt64.toNat.inj; rw [cut]; simp [UInt64.toNat_add]
theorem sub (a b : UInt32) : (a - b).toUInt64 = (a.toUInt64 - b.toUInt64) &&& 4294967295 := by
  apply UInt64.toNat.inj; rw [cut]; simp [UInt64.toNat_sub]
theorem mul (a b : UInt32) : (a * b).toUInt64 = (a.toUInt64 * b.toUInt64) &&& 4294967295 := by
  apply UInt64.toNat.inj; rw [cut]; simp [UInt64.toNat_mul]
theorem div (a b : UInt32) : (a / b).toUInt64 = a.toUInt64 / b.toUInt64 := by apply UInt64.toNat.inj; simp
theorem mod (a b : UInt32) : (a % b).toUInt64 = a.toUInt64 % b.toUInt64 := by apply UInt64.toNat.inj; simp
theorem and (a b : UInt32) : (a &&& b).toUInt64 = a.toUInt64 &&& b.toUInt64 := by apply UInt64.toNat.inj; simp
theorem or (a b : UInt32) : (a ||| b).toUInt64 = a.toUInt64 ||| b.toUInt64 := by apply UInt64.toNat.inj; simp
theorem xor (a b : UInt32) : (a ^^^ b).toUInt64 = a.toUInt64 ^^^ b.toUInt64 := by apply UInt64.toNat.inj; simp
theorem shr (a b : UInt32) : (a >>> b).toUInt64 = a.toUInt64 >>> (b.toUInt64 &&& 31) := by
  apply UInt64.toNat.inj; rw [UInt64.toNat_shiftRight, amt32]; simp
theorem shl (a b : UInt32) : (a <<< b).toUInt64 = (a.toUInt64 <<< (b.toUInt64 &&& 31)) &&& 4294967295 := by
  apply UInt64.toNat.inj; rw [cut, UInt64.toNat_shiftLeft, amt32]; simp
theorem lt (a b : UInt32) : a < b ↔ a.toUInt64 < b.toUInt64 := by simp [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]
theorem le (a b : UInt32) : a ≤ b ↔ a.toUInt64 ≤ b.toUInt64 := by simp [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le]
theorem eq (a b : UInt32) : a = b ↔ a.toUInt64 = b.toUInt64 := ⟨fun h => h ▸ rfl, fun h => by apply UInt32.toNat.inj; have := congrArg UInt64.toNat h; simpa using this⟩
/-- `(w).toUInt32`, `(b).toUInt32`, `(a).toUInt8` -/
theorem of64 (w : UInt64) : w.toUInt32.toUInt64 = w &&& 4294967295 := by apply UInt64.toNat.inj; rw [cut]; simp
theorem of8 (b : UInt8) : b.toUInt32.toUInt64 = b.toUInt64 := by apply UInt64.toNat.inj; simp
theorem to8 (a : UInt32) : a.toUInt8.toUInt64 = a.toUInt64 &&& 255 := by
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]; simp; exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 8).symm
/-- a number below 2^32 is itself; from 2^32 on it is cut, and nano refuses it -/
theorem num (n : Nat) (h : n < 2 ^ 32) : (UInt32.ofNat n).toUInt64 = UInt64.ofNat n := by apply UInt64.toNat.inj; simp; omega
end U32
open U32 in
#print axioms shl
open U32 in
#print axioms sub
#eval (List.map Lean.Name.toString [``U32.add, ``U32.sub, ``U32.mul, ``U32.div, ``U32.mod, ``U32.and, ``U32.or, ``U32.xor, ``U32.shr, ``U32.shl, ``U32.lt, ``U32.le, ``U32.eq, ``U32.of64, ``U32.of8, ``U32.to8, ``U32.num]).length

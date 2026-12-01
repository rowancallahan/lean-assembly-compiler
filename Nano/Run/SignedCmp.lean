/- Nano/Run/SignedCmp: the biased compare `a + 2^63 < b + 2^63` (UInt64, unsigned) is the signed compare of a and b.
This is what lets the code generator (A2', Testing/notes/BACKEND_GROWTH.md §4) emit one signed branch (RV `blt`)
for the source idiom `if b + 9223372036854775808 < a + 9223372036854775808 then …`.
Proof note: keep the 2^64-sized numerals out of `split`/`decide` (an earlier `split <;> omega` ran out of memory). -/
namespace SignedCmp

theorem nat_core (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    (x + 9223372036854775808) % 18446744073709551616 < (y + 9223372036854775808) % 18446744073709551616 ↔
    (if 2 * x < 18446744073709551616 then (x : Int) else (x : Int) - 18446744073709551616) <
    (if 2 * y < 18446744073709551616 then (y : Int) else (y : Int) - 18446744073709551616) := by
  by_cases h1 : 2 * x < 18446744073709551616 <;> by_cases h2 : 2 * y < 18446744073709551616 <;>
    simp only [h1, h2, ite_true, ite_false] <;> omega

theorem bias_lt_iff_bv (a b : BitVec 64) :
    (a + 0x8000000000000000#64).toNat < (b + 0x8000000000000000#64).toNat ↔ a.toInt < b.toInt := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  generalize a.toNat = x at *; generalize b.toNat = y at *
  exact nat_core x y ha hb

theorem bias_lt_iff (a b : UInt64) :
    a + 9223372036854775808 < b + 9223372036854775808 ↔ a.toBitVec.toInt < b.toBitVec.toInt := by
  rw [UInt64.lt_iff_toNat_lt]
  exact bias_lt_iff_bv a.toBitVec b.toBitVec

/-- the same as RISC-V's `blt` test (`BitVec.slt`) -/
theorem bias_lt_iff_slt (a b : UInt64) :
    a + 9223372036854775808 < b + 9223372036854775808 ↔ a.toBitVec.slt b.toBitVec = true := by
  rw [bias_lt_iff, BitVec.slt_iff_toInt_lt]

end SignedCmp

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

/-- the overflow case split behind ARM's LT (N ≠ V after `subs`), on the integer values -/
theorem lt_core (a b : Int) (ha : -9223372036854775808 ≤ a) (ha' : a < 9223372036854775808)
    (hb : -9223372036854775808 ≤ b) (hb' : b < 9223372036854775808) :
    (((a - b).bmod 18446744073709551616 < 0 ↔ (a - b).bmod 18446744073709551616 = a - b) ↔ a < b) := by
  rw [Int.bmod_def]
  split <;> omega

/-- ARM's LT after `subs x, y` (N = msb of x − y, V = signed overflow): N ≠ V is the signed compare -/
theorem lt_flags (x y : BitVec 64) :
    ((x - y).msb != decide ((x - y).toInt ≠ x.toInt - y.toInt)) = decide (x.toInt < y.toInt) := by
  rw [BitVec.toInt_sub, BitVec.msb_eq_toInt, BitVec.toInt_sub]
  have hx := BitVec.toInt_lt (x := x); have hx' := BitVec.le_toInt (x := x)
  have hy := BitVec.toInt_lt (x := y); have hy' := BitVec.le_toInt (x := y)
  generalize x.toInt = a at *; generalize y.toInt = b at *
  have := lt_core a b (by simpa using hx') (by simpa using hx) (by simpa using hy') (by simpa using hy)
  by_cases h1 : (a - b).bmod 18446744073709551616 < 0 <;> by_cases h2 : (a - b).bmod 18446744073709551616 = a - b <;>
    by_cases h3 : a < b <;> simp_all <;> omega

end SignedCmp

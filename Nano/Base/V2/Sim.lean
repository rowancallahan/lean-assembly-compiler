import Nano.Base.V2.Enc
import Nano.Base.V2.Expr
/- nano v2 small backend, Sail-side helper lemmas (bit-vector forms of the ALU ops and immediates, 8-byte stores, pc
arithmetic) used by Nano/Run/SimW, SimX and RvStep.  The older per-instruction relation `Rel` (`Lay`, `rel_reg`,
`rel_mem`, `rel_jump`, `sim_ld`/`sim_sd`/`sim_jal`) had no user and was removed (STRUCTURE_SURVEY_1 S3; git history keeps
it). -/
namespace Nano.V2B
open Proven

theorem ofNat_pc4 (b pc : Nat) : BitVec.ofNat 64 (b + 4 * pc) + 4 = BitVec.ofNat 64 (b + 4 * (pc + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem shl_bv (a b : UInt64) : (a <<< (b % 64)).toBitVec = a.toBitVec <<< (b.toBitVec.toNat % 64) := by
  rw [UInt64.toBitVec_shiftLeft]; simp [BitVec.shiftLeft_eq', UInt64.toBitVec_mod]
theorem shr_bv (a b : UInt64) : (a >>> (b % 64)).toBitVec = a.toBitVec >>> (b.toBitVec.toNat % 64) := by
  rw [UInt64.toBitVec_shiftRight]; simp [BitVec.ushiftRight_eq', UInt64.toBitVec_mod]
theorem sltu_bv (a b : UInt64) :
    (if a < b then (1 : UInt64) else 0).toBitVec = if a.toBitVec < b.toBitVec then 1 else 0 := by
  by_cases h : a < b
  · rw [ite_eq_left h, ite_eq_left (UInt64.lt_iff_toBitVec_lt.1 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (UInt64.lt_iff_toBitVec_lt.2 h'))]; rfl

theorem divu_bv (a b : UInt64) :
    (if b = 0 then 0 - 1 else a / b).toBitVec = G.divu a.toBitVec b.toBitVec := by
  unfold G.divu
  by_cases h : b = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; rfl)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (UInt64.toBitVec_inj.1 (by rw [h']; rfl)))]; rfl

theorem ofInt_bv (x : Int) : (UInt64.ofInt x).toBitVec = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
  unfold UInt64.ofInt; rw [UInt64.toNat_ofNat']
  have h1 : (0 : Int) ≤ x % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem sext_bits (imm : Int) (h1 : -2048 ≤ imm) (h2 : imm < 2048) :
    (BitVec.ofNat 12 (bits imm 12)).signExtend 64 = (UInt64.ofInt imm).toBitVec := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [ofInt_bv, BitVec.toInt_ofInt, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
  unfold bits
  have hb : (imm % 2 ^ 12).toNat < 2 ^ 12 := by omega
  rw [Nat.mod_eq_of_lt hb]
  simp only [Int.bmod]
  split <;> split <;> omega

theorem shlK_bv (a : UInt64) (n : Nat) (h : n < 64) : (a <<< UInt64.ofNat n).toBitVec = a.toBitVec <<< n := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; congr 1
  simp [UInt64.toBitVec_ofNat, BitVec.toNat_umod]; omega
theorem shrK_bv (a : UInt64) (n : Nat) (h : n < 64) : (a >>> UInt64.ofNat n).toBitVec = a.toBitVec >>> n := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']; congr 1
  simp [UInt64.toBitVec_ofNat, BitVec.toNat_umod]; omega

theorem imm12_toNat (imm : Int) : (BitVec.ofNat 12 (bits imm 12)).toNat = bits imm 12 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits_lt imm 12)]

/-! ## memory -/

theorem storeBytes_get : ∀ (m : Mem) (a : Nat) (l : List (BitVec 8)) (x : Nat),
    (storeBytes m a l)[x]? = if a ≤ x ∧ x < a + l.length then some (l.getD (x - a) 0) else m[x]?
  | m, a, [], x => by simp [storeBytes, writeCells]; omega
  | m, a, v :: l, x => by
    show (writeCells (m.insert a v) (List.range' (a + 1) l.length) l)[x]? = _
    have := storeBytes_get (m.insert a v) (a + 1) l x
    unfold storeBytes at this; rw [this, Std.ExtHashMap.getElem?_insert]
    by_cases hx : x = a
    · subst hx; simp; omega
    · by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + l.length
      · rw [ite_eq_left h1, ite_eq_left (by simp; omega)]
        simp only [List.getD_eq_getElem?_getD]
        rw [show x - a = (x - (a + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right h1, ite_eq_right (by simp; omega)]
        simp; intro h3 h4; omega

theorem le8_getD (v : BitVec 64) (k : Nat) (hk : k < 8) : (le8 v).getD k 0 = v.extractLsb' (8 * k) 8 := by
  simp [le8, List.getD_eq_getElem?_getD, hk]

theorem toNat_lt64 {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem store8_out (m : Mem) (A : Nat) (v : BitVec 64) (x : Nat) (h : x < A ∨ A + 8 ≤ x) :
    (storeBytes m A (le8 v))[x]? = m[x]? := by
  rw [storeBytes_get, ite_eq_right (by simp [le8]; omega)]
theorem store8_in (m : Mem) (A : Nat) (v : BitVec 64) (k : Nat) (hk : k < 8) :
    (storeBytes m A (le8 v))[A + k]? = some (v.extractLsb' (8 * k) 8) := by
  rw [storeBytes_get, ite_eq_left (by simp [le8]; omega), show A + k - A = k by omega, le8_getD v k hk]

theorem encSt_bits (f3 b a : Nat) (off : Int) : encSt f3 b a off = encSt f3 b a ((bits off 12 : Nat) : Int) := by
  unfold encSt; rw [bits_nat _ 12 (bits_lt off 12)]

theorem app0_toNat' {w} (x : BitVec w) : (x +++ (0#1 : BitVec 1)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_append]; simp [Nat.shiftLeft_eq]; omega

theorem boff8 : boff (4#12) = 8#64 := by decide

theorem pc_plus8 (b pc : Nat) : BitVec.ofNat 64 (b + 4 * pc) + 8#64 = BitVec.ofNat 64 (b + 4 * (pc + 2)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem joff_int (v : Nat) (hv : v < 2 ^ 20) (off : Int) (h1 : -2 ^ 20 ≤ off) (h2 : off < 2 ^ 20)
    (he : bits off 21 = 2 * v) : joff (BitVec.ofNat 20 v) = BitVec.ofInt 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp [joff, BitVec.toNat_signExtend, BitVec.msb_eq_decide, app0_toNat', BitVec.toNat_ofInt]
  unfold bits at he
  have hv' : v % 2 ^ 20 = v := Nat.mod_eq_of_lt hv
  rw [hv']
  split <;> omega

/-- the Sail model is deterministic: a state retires into at most one state -/
theorem Retires.det {t a b : Proven.St} (ha : Retires t a) (hb : Retires t b) : a = b := by
  have := ha.2.symm.trans hb.2
  cases this; rfl

end Nano.V2B

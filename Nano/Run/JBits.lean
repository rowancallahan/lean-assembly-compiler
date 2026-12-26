/- Bit-level facts about the RISC-V WORD of a J instruction, shared by every translator that reads Gen's word buffer
(rv2arm, the native AArch64 translator, the x86-64 translator).  No target instruction set is mentioned here.
* toolkit: `u64`, `orA` / `orB`, the masks, the tactics `wnorm` (`toNat` normal form), `orsum` / `rsum` (an OR of
  disjoint bit ranges is a sum);
* Gen's encoders as sums of fields (`g1_sum` … `g5_sum`, `addi_V`, `I_V`, `S_V`, `sh_V`, `B_V`, `jal_V`), the fields
  read back from such a sum (`B_fields`, `J_fields`), `encG_lt` (a J word is below 2^32);
* the shared accessor layer `C.e1` … `C.e13` of Nano/Codegen/JArm.lean on a word (`x1` … `x13`, `xC`, `x8_br`); the
  ALU op read back from funct3 / funct7 (`alu_bits`);
* a word and its four little-endian bytes (`le4`, `word_back`, `flat_len`).
The J VIEW built on these is Nano/Run/JView.lean. -/
import Nano.Codegen.JArm
import Nano.Run.SimXB
set_option linter.unusedSimpArgs false
namespace JBits
open CallProbe

/-! ## toolkit -/

theorem orA {a b : Nat} (k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have e : a = 2 ^ k * (a / 2 ^ k) := by have := Nat.div_add_mod a (2 ^ k); omega
  rw [e, Nat.two_pow_add_eq_or_of_lt hb]
theorem u64 {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.1 h
def le4 (v : UInt64) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
theorem and3 (n : Nat) : n &&& 3 = n % 4 := Bridge.mask n 2
theorem and7 (n : Nat) : n &&& 7 = n % 8 := Bridge.mask n 3
theorem and31 (n : Nat) : n &&& 31 = n % 32 := Bridge.mask n 5
theorem and127 (n : Nat) : n &&& 127 = n % 128 := Bridge.mask n 7
theorem and524287 (n : Nat) : n &&& 524287 = n % 524288 := Bridge.mask n 19
theorem and67108863 (n : Nat) : n &&& 67108863 = n % 67108864 := Bridge.mask n 26
/-- `toNat` normal form of a word built with `|||`, `<<<`, `>>>`, `&&&` and constants -/
macro "wnorm" : tactic => `(tactic| simp only [UInt64.toNat_or, UInt64.toNat_mul, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
  UInt64.toNat_and, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, UInt64.reduceToNat, Nat.reduceMod,
  Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Bridge.and4095, Bridge.mask, Bridge.land1, Bridge.land15,
  Bridge.land63, U64.land255, Bridge.land1023, and3, and7, and31, and127, and524287, and67108863])
/-- an OR of disjoint bit ranges is a sum (simp lemmas, side goals by omega) -/
macro "orsum" : tactic => `(tactic| simp (disch := omega) only [orA 2, orA 3, orA 4, orA 5, orA 6, orA 7, orA 8, orA 9, orA 10, orA 11, orA 12, orA 13, orA 14, orA 15, orA 16, orA 17, orA 18, orA 19, orA 20, orA 21, orA 22, orA 23, orA 24, orA 25, orA 26, orA 27, orA 28, orA 29, orA 30, orA 31, orA 32])

theorem beq_u {r : Nat} (c : Nat) (h : r < 2 ^ 64) (hc : c < 2 ^ 64) : (r.toUInt64 == c.toUInt64) = decide (r = c) := by
  by_cases e : r = c
  · subst e; simp
  · simp only [e, decide_false]; apply beq_false_of_ne; intro h'
    have := congrArg UInt64.toNat h'; rw [U64.toU_toNat _ h, U64.toU_toNat _ hc] at this; exact e this
theorem beq0 {r : Nat} (h : r < 2 ^ 64) : (r.toUInt64 == 0) = decide (r = 0) := beq_u 0 h (by omega)
theorem iu_nn {z : Int} (h0 : 0 ≤ z) (h : z < 2 ^ 63) : iu z = z.toNat.toUInt64 :=
  u64 (by rw [CallProbe.iu_toNat, U64.toU_toNat _ (by omega)]; omega)
theorem m64 {a : Nat} (h : a < 2 ^ 64) : a % 18446744073709551616 = a := Nat.mod_eq_of_lt h

/-! ## the accessor layer of the translators (Nano/Codegen/JArm.lean) on a word `w` -/

theorem x1 {w : UInt64} {r : Nat} (h : w.toNat % 128 = r) : C.e1 w = r.toUInt64 :=
  u64 (by show (w &&& 127).toNat = _; wnorm; omega)
theorem x2 {w : UInt64} {r : Nat} (h : w.toNat / 128 % 32 = r) : C.e2 w = r.toUInt64 :=
  u64 (by show ((w >>> 7) &&& 31).toNat = _; wnorm; omega)
theorem x3 {w : UInt64} {r : Nat} (h : w.toNat / 4096 % 8 = r) : C.e3 w = r.toUInt64 :=
  u64 (by show ((w >>> 12) &&& 7).toNat = _; wnorm; omega)
theorem x4 {w : UInt64} {r : Nat} (h : w.toNat / 32768 % 32 = r) : C.e4 w = r.toUInt64 :=
  u64 (by show ((w >>> 15) &&& 31).toNat = _; wnorm; omega)
theorem x5 {w : UInt64} {r : Nat} (h : w.toNat / 1048576 % 32 = r) : C.e5 w = r.toUInt64 :=
  u64 (by show ((w >>> 20) &&& 31).toNat = _; wnorm; omega)
theorem xC {w : UInt64} {sh : Nat} (h : w.toNat / 2 ^ 20 % 64 = sh) : (w >>> 20) &&& C.e_4 = sh.toUInt64 := by
  apply u64; show ((w >>> 20) &&& 63).toNat = _; wnorm; omega
theorem shr_eq {v : UInt64} {k r : Nat} (hk : k < 64) (h : v.toNat / 2 ^ k = r) : v >>> k.toUInt64 = r.toUInt64 :=
  u64 (by
    subst h; have := v.toNat_lt; wnorm; rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this)).symm)

/-- sign extension of a 12 bit field (`C.e10`), of a 13 bit field (`e11`), of a 21 bit field (`e12`) -/
theorem x10 {y : UInt64} {z : Int} (h1 : -2048 ≤ z) (h2 : z < 2048) (h : y.toNat = (z % 4096).toNat) :
    C.e10 y = CallProbe.iu z := by
  apply u64; rw [CallProbe.iu_toNat]; unfold C.e10
  split
  · rename_i hl; rw [UInt64.lt_iff_toNat_lt] at hl; simp at hl; omega
  · rename_i hl; rw [UInt64.lt_iff_toNat_lt] at hl; simp at hl
    rw [UInt64.toNat_sub]; simp; omega
theorem x11 {y : UInt64} {z : Int} (h1 : -4096 ≤ z) (h2 : z < 4096) (h : y.toNat = (z % 8192).toNat) :
    C.e11 y = iu z := by
  apply u64; rw [CallProbe.iu_toNat]; unfold C.e11
  split
  · rename_i hl; rw [UInt64.lt_iff_toNat_lt] at hl; simp at hl; omega
  · rename_i hl; rw [UInt64.lt_iff_toNat_lt] at hl; simp at hl; rw [UInt64.toNat_sub]; simp; omega
theorem x12 {y : UInt64} {z : Int} (h1 : -1048576 ≤ z) (h2 : z < 1048576) (h : y.toNat = (z % 2097152).toNat) :
    C.e12 y = iu z := by
  apply u64; rw [CallProbe.iu_toNat]; unfold C.e12
  split
  · rename_i hl; rw [UInt64.lt_iff_toNat_lt] at hl; simp at hl; omega
  · rename_i hl; rw [UInt64.lt_iff_toNat_lt] at hl; simp at hl; rw [UInt64.toNat_sub]; simp; omega

/-- the I immediate (`e6`), the S immediate (`e7`), the B offset in bytes (`e8`), the J offset in bytes (`e9`) -/
theorem x6 {w : UInt64} {z : Int} (h1 : -2048 ≤ z) (h2 : z < 2048)
    (h : w.toNat / 2 ^ 20 = (z % 4096).toNat) : C.e6 w = CallProbe.iu z := by
  unfold C.e6; exact x10 h1 h2 (by wnorm; omega)
theorem x7 {w : UInt64} {z : Int} (h1 : -2048 ≤ z) (h2 : z < 2048) (hv : w.toNat < 2 ^ 32)
    (h : w.toNat / 2 ^ 25 * 32 + w.toNat / 128 % 32 = (z % 4096).toNat) : C.e7 w = iu z := by
  show C.e10 (((w >>> 25) <<< 5) ||| ((w >>> 7) &&& 31)) = _; refine x10 h1 h2 ?_; wnorm
  simp (disch := omega) only [Nat.mod_eq_of_lt]; orsum; omega
theorem x8 {w : UInt64} {z : Int} (h1 : -4096 ≤ z) (h2 : z < 4096) (hv : w.toNat < 2 ^ 32)
    (h : w.toNat / 2 ^ 31 % 2 * 4096 + w.toNat / 128 % 2 * 2048 + w.toNat / 2 ^ 25 % 64 * 32 + w.toNat / 256 % 16 * 2
      = (z % 8192).toNat) : C.e8 w = iu z := by
  show C.e11 ((((w >>> 31) &&& 1) <<< 12) ||| (((w >>> 7) &&& 1) <<< 11) ||| (((w >>> 25) &&& 63) <<< 5) |||
    (((w >>> 8) &&& 15) <<< 1)) = _
  refine x11 h1 h2 ?_; wnorm
  simp (disch := omega) only [m64]; orsum; rw [← h]
theorem x9 {w : UInt64} {z : Int} (h1 : -1048576 ≤ z) (h2 : z < 1048576)
    (h : w.toNat / 2 ^ 31 % 2 * 2 ^ 20 + w.toNat / 4096 % 256 * 4096 + w.toNat / 2 ^ 20 % 2 * 2048 +
      w.toNat / 2 ^ 21 % 1024 * 2 = (z % 2097152).toNat) : C.e9 w = iu z := by
  show C.e12 ((((w >>> 31) &&& 1) <<< 20) ||| (((w >>> 12) &&& 255) <<< 12) ||| (((w >>> 20) &&& 1) <<< 11) |||
    (((w >>> 21) &&& 1023) <<< 1)) = _
  refine x12 h1 h2 ?_; wnorm
  simp (disch := omega) only [m64]; orsum; rw [← h]

/-- a byte offset `4 * o` in instructions -/
theorem x13 {o : Int} (h1 : -2 ^ 18 ≤ o) (h2 : o < 2 ^ 18) : C.e13 (iu (4 * o)) = iu o := by
  have hn := iu_toNat (4 * o)
  apply u64
  rw [iu_toNat]
  unfold C.e13 C.e14
  by_cases ho : o < 0
  · have hl : (9223372036854775807 : UInt64) < iu (4 * o) := by
      rw [UInt64.lt_iff_toNat_lt, hn]; simp; omega
    simp (config := { decide := true }) only [hl, reduceIte]
    simp only [C.e_0, UInt64.toNat_sub, UInt64.toNat_shiftRight, hn, Nat.shiftRight_eq_div_pow]
    simp
    omega
  · have hl : ¬ (9223372036854775807 : UInt64) < iu (4 * o) := by
      rw [UInt64.lt_iff_toNat_lt, hn]; simp; omega
    simp (config := { decide := true }) only [hl, reduceIte]
    simp only [UInt64.toNat_shiftRight, hn, Nat.shiftRight_eq_div_pow]
    simp
    omega

theorem and3_iu (o : Int) : (iu (4 * o) &&& 3 == 0) = true := by
  apply beq_iff_eq.2; apply u64; wnorm; rw [CallProbe.iu_toNat]; simp; omega
theorem and3_e (o : Int) : (iu (4 * o) &&& C.e_5 == 0) = true := and3_iu o

/-- J's ALU op is read back from the funct3 / funct7 of its RISC-V word (`aluF`) -/
theorem alu_bits (op : Nat) (h1 : 1 ≤ op) (h2 : op ≤ 10) :
    C.e15 (aluF op).2 (aluF op).1 = op.toUInt64 ∧ (aluF op).1.toNat < 128 ∧ (aluF op).2.toNat < 8 := by
  op_cases (show OpTab.OpOk op from ⟨h1, h2⟩) <;> decide

/-! ## Gen's words as sums of fields -/

theorem g2_sum (p f3 d a v : UInt64) (hp : p.toNat < 128) (hf : f3.toNat < 8) (hd : d.toNat < 32) (ha : a.toNat < 32) :
    (C.g2 p f3 d a v).toNat = v.toNat % 4096 * 2 ^ 20 + a.toNat * 2 ^ 15 + f3.toNat * 2 ^ 12 + d.toNat * 2 ^ 7 + p.toNat := by
  unfold C.g2; wnorm
  simp only [show C.g_4095.toNat = 4095 from rfl, Bridge.and4095]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  orsum
theorem g1_sum (f7 f3 d a b : UInt64) (h7 : f7.toNat < 128) (hf : f3.toNat < 8) (hd : d.toNat < 32) (ha : a.toNat < 32)
    (hb : b.toNat < 32) : (C.g1 f7 f3 d a b).toNat =
      f7.toNat * 2 ^ 25 + b.toNat * 2 ^ 20 + a.toNat * 2 ^ 15 + f3.toNat * 2 ^ 12 + d.toNat * 2 ^ 7 + 51 := by
  unfold C.g1; wnorm; simp only [show C.g_51.toNat = 51 from rfl]
  simp (disch := omega) only [Nat.mod_eq_of_lt]; orsum
theorem g3_sum (f3 b a v : UInt64) (hf : f3.toNat < 8) (hb : b.toNat < 32) (ha : a.toNat < 32) :
    (C.g3 f3 b a v).toNat = v.toNat / 32 % 128 * 2 ^ 25 + b.toNat * 2 ^ 20 + a.toNat * 2 ^ 15 + f3.toNat * 2 ^ 12 +
      v.toNat % 32 * 2 ^ 7 + 35 := by
  unfold C.g3; wnorm
  simp only [show C.g_127.toNat = 127 from rfl, show C.g_31.toNat = 31 from rfl, show C.g_35.toNat = 35 from rfl,
    and127, and31]
  simp (disch := omega) only [Nat.mod_eq_of_lt]; orsum
theorem g4_sum (f3 a b v : UInt64) (hf : f3.toNat < 8) (ha : a.toNat < 32) (hb : b.toNat < 32) :
    (C.g4 f3 a b v).toNat = v.toNat / 4096 % 2 * 2 ^ 31 + v.toNat / 32 % 64 * 2 ^ 25 + b.toNat * 2 ^ 20 +
      a.toNat * 2 ^ 15 + f3.toNat * 2 ^ 12 + v.toNat / 2 % 16 * 2 ^ 8 + v.toNat / 2048 % 2 * 2 ^ 7 + 99 := by
  unfold C.g4; wnorm
  simp only [show C.g_1.toNat = 1 from rfl, show C.g_63.toNat = 63 from rfl, show C.g_15.toNat = 15 from rfl,
    show C.g_99.toNat = 99 from rfl, Bridge.land1, Bridge.land15, Bridge.land63]
  simp (disch := omega) only [Nat.mod_eq_of_lt]; orsum
theorem g5_sum (d v : UInt64) (hd : d.toNat < 32) :
    (C.g5 d v).toNat = v.toNat / 2 ^ 20 % 2 * 2 ^ 31 + v.toNat / 2 % 1024 * 2 ^ 21 + v.toNat / 2048 % 2 * 2 ^ 20 +
      v.toNat / 4096 % 256 * 2 ^ 12 + d.toNat * 2 ^ 7 + 111 := by
  unfold C.g5; wnorm
  simp only [show C.g_1.toNat = 1 from rfl, show C.g_1023.toNat = 1023 from rfl, show C.g_255.toNat = 255 from rfl,
    show C.g_111.toNat = 111 from rfl, Bridge.land1, Bridge.land1023, U64.land255]
  simp (disch := omega) only [Nat.mod_eq_of_lt]; orsum
theorem addi_V (rd rs : Nat) (imm : Int) (hd : rd < 32) (hs : rs < 32) (h1 : -2048 ≤ imm) (h2 : imm < 2048) :
    (encG (.addi rd rs imm)).toNat = (imm % 4096).toNat * 2 ^ 20 + rs * 2 ^ 15 + rd * 2 ^ 7 + 19 := by
  simp only [encG, C.g10]
  rw [g2_sum _ _ _ _ _ (by decide) (by decide) (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega),
    CallProbe.iu_toNat, U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega)]
  rw [show C.g_19.toNat = 19 from rfl, show UInt64.toNat 0 = 0 from rfl]; omega
theorem I_V (p f3 rd rs : Nat) (imm : Int) (hp : p < 128) (hf : f3 < 8) (hd : rd < 32) (hs : rs < 32) :
    (C.g2 p.toUInt64 f3.toUInt64 rd.toUInt64 rs.toUInt64 (iu imm)).toNat =
      (imm % 4096).toNat * 2 ^ 20 + rs * 2 ^ 15 + f3 * 2 ^ 12 + rd * 2 ^ 7 + p := by
  rw [g2_sum _ _ _ _ _ (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega)
    (by rw [U64.toU_toNat _ (by omega)]; omega), CallProbe.iu_toNat, U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega)]
  omega
theorem S_V (f3 r2 r1 : Nat) (imm : Int) (hf : f3 < 8) (h2 : r2 < 32) (h1 : r1 < 32) :
    (C.g3 f3.toUInt64 r2.toUInt64 r1.toUInt64 (iu imm)).toNat =
      (imm % 4096).toNat / 32 * 2 ^ 25 + r2 * 2 ^ 20 + r1 * 2 ^ 15 + f3 * 2 ^ 12 + (imm % 4096).toNat % 32 * 2 ^ 7 + 35 := by
  rw [g3_sum _ _ _ _ (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega),
    CallProbe.iu_toNat, U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega)]
  omega
theorem sh_V (f3 rd rs sh : Nat) (hf : f3 < 8) (hd : rd < 32) (hs : rs < 32) (hh : sh < 64) :
    (C.g2 C.g_19 f3.toUInt64 rd.toUInt64 rs.toUInt64 sh.toUInt64).toNat =
      sh * 2 ^ 20 + rs * 2 ^ 15 + f3 * 2 ^ 12 + rd * 2 ^ 7 + 19 := by
  rw [g2_sum _ _ _ _ _ (by decide) (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega)
    (by rw [U64.toU_toNat _ (by omega)]; omega), U64.toU_toNat _ (show sh < 2 ^ 64 by omega), U64.toU_toNat _ (show rs < 2 ^ 64 by omega),
    U64.toU_toNat _ (show f3 < 2 ^ 64 by omega), U64.toU_toNat _ (show rd < 2 ^ 64 by omega)]
  rw [show C.g_19.toNat = 19 from rfl]; omega
theorem B_V (f3 a b : Nat) (o : Int) (hf : f3 < 8) (ha : a < 32) (hb : b < 32) :
    (C.g4 f3.toUInt64 a.toUInt64 b.toUInt64 (iu (4 * o))).toNat =
      ((4 * o) % 8192).toNat / 4096 % 2 * 2 ^ 31 + ((4 * o) % 8192).toNat / 32 % 64 * 2 ^ 25 + b * 2 ^ 20 +
      a * 2 ^ 15 + f3 * 2 ^ 12 + ((4 * o) % 8192).toNat / 2 % 16 * 2 ^ 8 + ((4 * o) % 8192).toNat / 2048 % 2 * 2 ^ 7 + 99 := by
  rw [g4_sum _ _ _ _ (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega),
    CallProbe.iu_toNat, U64.toU_toNat _ (show f3 < 2 ^ 64 by omega), U64.toU_toNat _ (show a < 2 ^ 64 by omega), U64.toU_toNat _ (show b < 2 ^ 64 by omega)]
  omega
theorem jal_V (rd : Nat) (off : Int) (hd : rd < 32) :
    (C.g5 rd.toUInt64 (iu (4 * off))).toNat = ((4 * off) % 2097152).toNat / 2 ^ 20 % 2 * 2 ^ 31 +
      ((4 * off) % 2097152).toNat / 2 % 1024 * 2 ^ 21 + ((4 * off) % 2097152).toNat / 2048 % 2 * 2 ^ 20 +
      ((4 * off) % 2097152).toNat / 4096 % 256 * 2 ^ 12 + rd * 2 ^ 7 + 111 := by
  rw [g5_sum _ _ (by rw [U64.toU_toNat _ (by omega)]; omega), CallProbe.iu_toNat, U64.toU_toNat _ (show rd < 2 ^ 64 by omega)]
  omega

/-! ## the fields of a branch word and of a jal word -/

theorem extractB (p1 p2 p3 p4 a b f3 V : Nat) (h1 : p1 < 2) (h2 : p2 < 64) (h3 : p3 < 16) (h4 : p4 < 2) (ha : a < 32)
    (hb : b < 32) (hf : f3 < 8)
    (hV : V = p1 * 2 ^ 31 + p2 * 2 ^ 25 + b * 2 ^ 20 + a * 2 ^ 15 + f3 * 2 ^ 12 + p3 * 2 ^ 8 + p4 * 2 ^ 7 + 99) :
    V / 2 ^ 31 % 2 * 4096 + V / 128 % 2 * 2048 + V / 2 ^ 25 % 64 * 32 + V / 256 % 16 * 2 =
      p1 * 4096 + p4 * 2048 + p2 * 32 + p3 * 2 := by
  subst hV
  have e1 : (p1 * 2 ^ 31 + p2 * 2 ^ 25 + b * 2 ^ 20 + a * 2 ^ 15 + f3 * 2 ^ 12 + p3 * 2 ^ 8 + p4 * 2 ^ 7 + 99) / 2 ^ 31 % 2 = p1 := by omega
  have e2 : (p1 * 2 ^ 31 + p2 * 2 ^ 25 + b * 2 ^ 20 + a * 2 ^ 15 + f3 * 2 ^ 12 + p3 * 2 ^ 8 + p4 * 2 ^ 7 + 99) / 128 % 2 = p4 := by omega
  have e3 : (p1 * 2 ^ 31 + p2 * 2 ^ 25 + b * 2 ^ 20 + a * 2 ^ 15 + f3 * 2 ^ 12 + p3 * 2 ^ 8 + p4 * 2 ^ 7 + 99) / 2 ^ 25 % 64 = p2 := by omega
  have e4 : (p1 * 2 ^ 31 + p2 * 2 ^ 25 + b * 2 ^ 20 + a * 2 ^ 15 + f3 * 2 ^ 12 + p3 * 2 ^ 8 + p4 * 2 ^ 7 + 99) / 256 % 16 = p3 := by omega
  rw [e1, e2, e3, e4]
theorem B_fields {V a b f3 : Nat} {o : Int} (ha : a < 32) (hb : b < 32) (hf : f3 < 8)
    (hV : V = ((4 * o) % 8192).toNat / 4096 % 2 * 2 ^ 31 + ((4 * o) % 8192).toNat / 32 % 64 * 2 ^ 25 + b * 2 ^ 20 +
      a * 2 ^ 15 + f3 * 2 ^ 12 + ((4 * o) % 8192).toNat / 2 % 16 * 2 ^ 8 + ((4 * o) % 8192).toNat / 2048 % 2 * 2 ^ 7 + 99) :
    V % 128 = 99 ∧ V / 4096 % 8 = f3 ∧ V / 32768 % 32 = a ∧ V / 1048576 % 32 = b := by
  have b1 : ((4 * o) % 8192).toNat / 4096 % 2 < 2 := Nat.mod_lt _ (by decide)
  have b2 : ((4 * o) % 8192).toNat / 32 % 64 < 64 := Nat.mod_lt _ (by decide)
  have b3 : ((4 * o) % 8192).toNat / 2 % 16 < 16 := Nat.mod_lt _ (by decide)
  have b4 : ((4 * o) % 8192).toNat / 2048 % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize ((4 * o) % 8192).toNat / 4096 % 2 = p1 at hV b1
  generalize ((4 * o) % 8192).toNat / 32 % 64 = p2 at hV b2
  generalize ((4 * o) % 8192).toNat / 2 % 16 = p3 at hV b3
  generalize ((4 * o) % 8192).toNat / 2048 % 2 = p4 at hV b4
  subst hV; omega
theorem u_split (u : Nat) (hu : u < 2097152) (hu2 : u % 2 = 0) :
    u = u / 2 ^ 20 % 2 * 2 ^ 20 + u / 4096 % 256 * 4096 + u / 2048 % 2 * 2048 + u / 2 % 1024 * 2 := by omega
theorem J_fields {V rd : Nat} {z : Int} (hd : rd < 32) (he : z % 2 = 0)
    (hV : V = (z % 2097152).toNat / 2 ^ 20 % 2 * 2 ^ 31 + (z % 2097152).toNat / 2 % 1024 * 2 ^ 21 +
      (z % 2097152).toNat / 2048 % 2 * 2 ^ 20 + (z % 2097152).toNat / 4096 % 256 * 2 ^ 12 + rd * 2 ^ 7 + 111) :
    V % 128 = 111 ∧ V / 128 % 32 = rd ∧ V < 2 ^ 32 ∧
    V / 2 ^ 31 % 2 * 2 ^ 20 + V / 4096 % 256 * 4096 + V / 2 ^ 20 % 2 * 2048 + V / 2 ^ 21 % 1024 * 2 =
      (z % 2097152).toNat := by
  have hu : (z % 2097152).toNat < 2097152 := by omega
  have hu2 : (z % 2097152).toNat % 2 = 0 := by omega
  have b1 : (z % 2097152).toNat / 2 ^ 20 % 2 < 2 := Nat.mod_lt _ (by decide)
  have b2 : (z % 2097152).toNat / 2 % 1024 < 1024 := Nat.mod_lt _ (by decide)
  have b3 : (z % 2097152).toNat / 2048 % 2 < 2 := Nat.mod_lt _ (by decide)
  have b4 : (z % 2097152).toNat / 4096 % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize (z % 2097152).toNat = u at hu hu2 b1 b2 b3 b4 hV ⊢
  have hr := u_split u hu hu2
  rw [hr]
  generalize u / 2 ^ 20 % 2 = p1 at hV b1 ⊢
  generalize u / 2 % 1024 = p2 at hV b2 ⊢
  generalize u / 2048 % 2 = p3 at hV b3 ⊢
  generalize u / 4096 % 256 = p4 at hV b4 ⊢
  subst hV; omega

theorem x8_br {v : UInt64} {o : Int} (h1 : -1000 ≤ o) (h2 : o ≤ 1000) {a b f3 : Nat} (hf : f3 < 8) (ha : a < 32) (hb : b < 32)
    (hV : v.toNat = ((4 * o) % 8192).toNat / 4096 % 2 * 2 ^ 31 + ((4 * o) % 8192).toNat / 32 % 64 * 2 ^ 25 + b * 2 ^ 20 +
      a * 2 ^ 15 + f3 * 2 ^ 12 + ((4 * o) % 8192).toNat / 2 % 16 * 2 ^ 8 + ((4 * o) % 8192).toNat / 2048 % 2 * 2 ^ 7 + 99) :
    C.e8 v = iu (4 * o) := by
  have hu2 : ((4 * o) % 8192).toNat % 2 = 0 := by omega
  have hu3 : ((4 * o) % 8192).toNat < 8192 := by omega
  refine x8 (by omega) (by omega) (by omega) ?_
  rw [extractB _ _ _ _ a b f3 _ (by omega) (by omega) (by omega) (by omega) ha hb hf hV]
  generalize ((4 * o) % 8192).toNat = u at hu2 hu3 ⊢
  omega

/-! ## a J word is below 2^32; a word and its four bytes -/

theorem encG_lt (j : J) (hj : GoodX j) : (encG j).toNat < 2 ^ 32 := by
  cases j with
  | addi rd rs imm => obtain ⟨h1, h2, h3, h4⟩ := hj; rw [addi_V rd rs imm h1 h2 h3 h4]; omega
  | ld rd rs f =>
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := I_V 3 3 rd rs f (by omega) (by omega) h1 h2
    simp only [encG, C.g11, show C.g_3 = (3 : Nat).toUInt64 from rfl, show (3 : UInt64) = (3 : Nat).toUInt64 from rfl]
    omega
  | lbu rd rs f =>
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := I_V 3 4 rd rs f (by omega) (by omega) h1 h2
    simp only [encG, show C.g_3 = (3 : Nat).toUInt64 from rfl, show (4 : UInt64) = (4 : Nat).toUInt64 from rfl]
    omega
  | sd r2 r1 f =>
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := S_V 3 r2 r1 f (by omega) h1 h2
    simp only [encG, C.g12, show (3 : UInt64) = (3 : Nat).toUInt64 from rfl]
    omega
  | sb r2 r1 f =>
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := S_V 0 r2 r1 f (by omega) h1 h2
    simp only [encG, show (0 : UInt64) = (0 : Nat).toUInt64 from rfl]
    omega
  | alu op rd a b =>
    obtain ⟨hd, ha, hb, ho1, ho2⟩ := hj
    obtain ⟨-, f5, f6⟩ := alu_bits op ho1 ho2
    have := g1_sum (aluF op).1 (aluF op).2 rd.toUInt64 a.toUInt64 b.toUInt64 f5 f6 (by rw [U64.toU_toNat _ (by omega)]; omega)
      (by rw [U64.toU_toNat _ (by omega)]; omega) (by rw [U64.toU_toNat _ (by omega)]; omega)
    rw [U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega)] at this
    simp only [encG]; omega
  | slli rd rs sh =>
    obtain ⟨h1, h2, h3⟩ := hj
    have := sh_V 1 rd rs sh (by omega) h1 h2 h3
    simp only [encG, show (1 : UInt64) = (1 : Nat).toUInt64 from rfl]; omega
  | srli rd rs sh =>
    obtain ⟨h1, h2, h3⟩ := hj
    have := sh_V 5 rd rs sh (by omega) h1 h2 h3
    simp only [encG, show (5 : UInt64) = (5 : Nat).toUInt64 from rfl]; omega
  | beq a b o =>
    obtain ⟨h1, h2, -⟩ := hj
    have := B_V 0 a b o (by omega) h1 h2
    simp only [encG, show (0 : UInt64) = (0 : Nat).toUInt64 from rfl]; omega
  | bne a b o =>
    obtain ⟨h1, h2, -⟩ := hj
    have := B_V 1 a b o (by omega) h1 h2
    simp only [encG, show (1 : UInt64) = (1 : Nat).toUInt64 from rfl]; omega
  | bltu a b o =>
    obtain ⟨h1, h2, -⟩ := hj
    have := B_V 6 a b o (by omega) h1 h2
    simp only [encG, show (6 : UInt64) = (6 : Nat).toUInt64 from rfl]; omega
  | blt a b o =>
    obtain ⟨h1, h2, -⟩ := hj
    have := B_V 4 a b o (by omega) h1 h2
    simp only [encG, show (4 : UInt64) = (4 : Nat).toUInt64 from rfl]; omega
  | bgeu a b o =>
    obtain ⟨h1, h2, -⟩ := hj
    have := B_V 7 a b o (by omega) h1 h2
    simp only [encG, show (7 : UInt64) = (7 : Nat).toUInt64 from rfl]; omega
  | jal rd o =>
    have hd : rd < 32 := hj
    have := jal_V rd o hd
    simp only [encG]; omega
  | jalr rd rs =>
    obtain ⟨h1, h2⟩ := hj
    have := g2_sum C.g_103 0 rd.toUInt64 rs.toUInt64 0 (by decide) (by decide) (by rw [U64.toU_toNat _ (by omega)]; omega)
      (by rw [U64.toU_toNat _ (by omega)]; omega)
    rw [U64.toU_toNat _ (by omega), U64.toU_toNat _ (by omega), show C.g_103.toNat = 103 from rfl, show (0 : UInt64).toNat = 0 from rfl] at this
    simp only [encG]; omega

theorem orB {a b : Nat} (k : Nat) (ha : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ||| b = a + b := by
  rw [Nat.or_comm, orA k hb ha, Nat.add_comm]
/-- `orsum` for sums built from the low end -/
macro "rsum" : tactic => `(tactic| simp (disch := omega) only [orB 8, orB 16, orB 24])
theorem le4_len (v : UInt64) : (le4 v).length = 4 := rfl
/-- the word `v < 2^32` read back from its 4 bytes -/
theorem word_back (v : UInt64) (hv : v.toNat < 2 ^ 32) :
    ((le4 v).getD 0 0).toUInt64 ||| (((le4 v).getD 1 0).toUInt64 <<< 8) ||| (((le4 v).getD 2 0).toUInt64 <<< 16) |||
      (((le4 v).getD 3 0).toUInt64 <<< 24) = v := by
  apply u64; simp only [le4, List.getD_cons_zero, List.getD_cons_succ]
  wnorm
  simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.reduceMod, Nat.reducePow]
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  simp only [show UInt64.toNat 8 = 8 from rfl, show UInt64.toNat 16 = 16 from rfl, show UInt64.toNat 24 = 24 from rfl,
    Nat.reduceMod, Nat.reducePow]
  rsum; omega
theorem flat_len (ws : List UInt64) : (ws.flatMap le4).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons, List.length_append, ih, le4_len, List.length_cons]; omega

end JBits

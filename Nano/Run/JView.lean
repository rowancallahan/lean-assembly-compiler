/- THE J VIEW: what the accessor layer `C.e20` … `C.e25` of the translators (Nano/Codegen/JArm.lean; used by the
J → AArch64 translator and by the J → x86-64 translator of Testing/x86/X86K/JX86.lean) computes on Gen's RISC-V word
`encG j` of a J instruction.  Target-neutral: no target instruction set is mentioned.
* `jk` (kind code), `jA` / `jB` / `jC` (fields), `jop` (ALU op), as UInt64;
* `JViewBits`: the accessor layer reads the view on `encG j`, for `JOK j` (statement), and its proof `jViewBits`
  (per constructor `core0`, from the word sums `CjU.V_*` and the field lemmas of Nano/Run/JBits.lean).
ADDING A J CONSTRUCTOR: one arm in each of `jk` … `jop`, one case of `core0` (and `CjU.V_*`, `GoodX`). -/
import Nano.Run.CjUnique
namespace JT
open SimW CallProbe C JBits

deriving instance DecidableEq for CallProbe.J

/-- the kind code of a J instruction (`e20` / `e25`); `blt` (funct3 4, A2') is 15 -/
def jk : J → UInt64
  | .addi _ _ _ => 1
  | .slli _ _ _ => 2
  | .srli _ _ _ => 3
  | .ld _ _ _ => 4
  | .sd _ _ _ => 5
  | .sb _ _ _ => 6
  | .lbu _ _ _ => 7
  | .alu _ _ _ _ => 8
  | .beq _ _ _ => 9
  | .bne _ _ _ => 10
  | .bltu _ _ _ => 11
  | .bgeu _ _ _ => 12
  | .jal _ _ => 13
  | .jalr _ _ => 14
  | .blt _ _ _ => 15

/-- field A (`e21`): the destination; the source register of `sd` / `sb`; the first operand of a branch -/
def jA : J → UInt64
  | .addi d _ _ => d.toUInt64
  | .slli d _ _ => d.toUInt64
  | .srli d _ _ => d.toUInt64
  | .ld d _ _ => d.toUInt64
  | .sd s _ _ => s.toUInt64
  | .sb s _ _ => s.toUInt64
  | .lbu d _ _ => d.toUInt64
  | .alu _ d _ _ => d.toUInt64
  | .beq x _ _ => x.toUInt64
  | .bne x _ _ => x.toUInt64
  | .bltu x _ _ => x.toUInt64
  | .bgeu x _ _ => x.toUInt64
  | .jal rd _ => rd.toUInt64
  | .jalr rd _ => rd.toUInt64
  | .blt x _ _ => x.toUInt64

/-- field B (`e22`): the base / first source; the second operand of a branch (0 for `jal`) -/
def jB : J → UInt64
  | .addi _ n _ => n.toUInt64
  | .slli _ n _ => n.toUInt64
  | .srli _ n _ => n.toUInt64
  | .ld _ n _ => n.toUInt64
  | .sd _ n _ => n.toUInt64
  | .sb _ n _ => n.toUInt64
  | .lbu _ n _ => n.toUInt64
  | .alu _ _ x _ => x.toUInt64
  | .beq _ y _ => y.toUInt64
  | .bne _ y _ => y.toUInt64
  | .bltu _ y _ => y.toUInt64
  | .bgeu _ y _ => y.toUInt64
  | .jal _ _ => 0
  | .jalr _ rs => rs.toUInt64
  | .blt _ y _ => y.toUInt64

/-- field C (`e23`): immediate / shift / offset (two's complement, branch offsets in J instructions); the second
source of `alu` -/
def jC : J → UInt64
  | .addi _ _ imm => iu imm
  | .slli _ _ sh => sh.toUInt64
  | .srli _ _ sh => sh.toUInt64
  | .ld _ _ off => iu off
  | .sd _ _ off => iu off
  | .sb _ _ off => iu off
  | .lbu _ _ off => iu off
  | .alu _ _ _ y => y.toUInt64
  | .beq _ _ off => iu off
  | .bne _ _ off => iu off
  | .bltu _ _ off => iu off
  | .bgeu _ _ off => iu off
  | .jal _ off => iu off
  | .jalr _ _ => 0
  | .blt _ _ off => iu off

/-- the ALU op (`e24`), 0 for other instructions -/
def jop : J → UInt64
  | .alu op _ _ _ => op.toUInt64
  | _ => 0

/-- **the accessor layer reads the J view** (the instance is `jViewBits` below) -/
structure JViewBits : Prop where
  /-- a J word is below 2^32 -/
  l2_lt : ∀ j : J, JOK j → (encG j).toNat < 2 ^ 32
  /-- a word of 2^32 or more is no J instruction -/
  l2_big : ∀ w : UInt64, 4294967295 < w → e25 w = 0
  l2_kind : ∀ j : J, JOK j → e25 (encG j) = jk j
  l2_A : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e21 c i = jA j
  /-- (needs `e22` to return 0 for `jal`, kind 13) -/
  l2_B : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e22 c i = jB j
  l2_C : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e23 c i = jC j
  /-- (needs `e24` to return 0 unless the kind is 8) -/
  l2_op : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e24 c i = jop j
  /-- the accessors on the word 0 (past the end of the buffer) -/
  l2_zero : ∀ (c : Buf) (i : UInt64), bget c i = 0 →
    e21 c i = 0 ∧ e22 c i = 0 ∧ e23 c i = 0 ∧ e24 c i = 0

/-- evaluation of the closed tests of the accessor layer -/
macro "jred" : tactic => `(tactic| simp (config := { decide := true }) only [reduceIte])

/-! ## the bodies of `e21` / `e22` / `e23` as functions of the word and its kind -/
def gA (v k : UInt64) : UInt64 :=
  if k == 5 then e5 v else if k == 6 then e5 v
  else if 8 < k then (if k < 13 then e4 v else if k == 15 then e4 v else e2 v) else e2 v
def gB (v k : UInt64) : UInt64 :=
  if k == 13 then 0 else if 8 < k then (if k < 13 then e5 v else if k == 15 then e5 v else e4 v) else e4 v
def gC (v k : UInt64) : UInt64 :=
  if k == 1 then e6 v else if k == 4 then e6 v else if k == 7 then e6 v
  else if k == 2 then (v >>> 20) &&& e_4 else if k == 3 then (v >>> 20) &&& e_4
  else if k == 5 then e7 v else if k == 6 then e7 v
  else if k == 8 then e5 v
  else if k == 13 then e13 (e9 v)
  else if 8 < k then (if k < 13 then e13 (e8 v) else if k == 15 then e13 (e8 v) else 0) else 0

theorem e21_f (c : Buf) (i : UInt64) : e21 c i = gA (bget c i) (e25 (bget c i)) := rfl
theorem e22_f (c : Buf) (i : UInt64) : e22 c i = gB (bget c i) (e25 (bget c i)) := rfl
theorem e23_f (c : Buf) (i : UInt64) : e23 c i = gC (bget c i) (e25 (bget c i)) := rfl

/-- `e25` without its range test -/
def e25o (v : UInt64) : UInt64 :=
  let p := e1 v;
  let f := e3 v;
  if p == 19 then
    (if f == 0 then 1 else if f == 1 then (if (v >>> 26) == 0 then 2 else 0)
     else if f == 5 then (if (v >>> 26) == 0 then 3 else 0) else 0)
  else if p == 3 then (if f == 3 then 4 else if f == 4 then 7 else 0)
  else if p == 35 then (if f == 3 then 5 else if f == 0 then 6 else 0)
  else if p == 51 then (if e15 f (v >>> 25) == 0 then 0 else 8)
  else if p == 99 then
    (if (e8 v &&& e_5) == 0 then
      (if f == 0 then 9 else if f == 1 then 10 else if f == 6 then 11 else if f == 7 then 12 else if f == 4 then 15 else 0)
     else 0)
  else if p == 111 then (if (e9 v &&& e_5) == 0 then 13 else 0)
  else if p == 103 then (if f == 0 then (if (v >>> 20) == 0 then (if e2 v == 0 then 14 else 0) else 0) else 0)
  else 0

theorem e25_o {v : UInt64} (h : v.toNat < 2 ^ 32) : e25 v = e25o v := by
  have hl : ¬ (4294967295 : UInt64) < v := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  show (if 4294967295 < v then 0 else e25o v) = _
  rw [ite_eq_right hl]

/-! ## the accessor layer, per constructor -/
theorem core0 (j : J) (hj : JOK j) :
    e25o (encG j) = jk j ∧ gA (encG j) (jk j) = jA j ∧ gB (encG j) (jk j) = jB j ∧
      gC (encG j) (jk j) = jC j := by
  obtain ⟨g, hjal⟩ := hj
  cases j with
  | addi rd rs imm =>
    have hV := CjU.V_addi _ _ _ g
    obtain ⟨h1, h2, h3, h4⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 19 := x1 (r := 19) (by omega)
    have a3 : e3 v = 0 := x3 (r := 0) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact x6 h3 h4 (by omega)
  | ld rd rs imm =>
    have hV := CjU.V_ld _ _ _ g
    obtain ⟨h1, h2, h3, h4⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 3 := x1 (r := 3) (by omega)
    have a3 : e3 v = 3 := x3 (r := 3) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact x6 h3 h4 (by omega)
  | lbu rd rs imm =>
    have hV := CjU.V_lbu _ _ _ g
    obtain ⟨h1, h2, h3, h4⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 3 := x1 (r := 3) (by omega)
    have a3 : e3 v = 4 := x3 (r := 4) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact x6 h3 h4 (by omega)
  | sd r2 r1 imm =>
    have hV := CjU.V_sd _ _ _ g
    obtain ⟨h1, h2, h3, h4⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 35 := x1 (r := 35) (by omega)
    have a3 : e3 v = 3 := x3 (r := 3) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x5 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact x7 h3 h4 (by omega) (by omega)
  | sb r2 r1 imm =>
    have hV := CjU.V_sb _ _ _ g
    obtain ⟨h1, h2, h3, h4⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 35 := x1 (r := 35) (by omega)
    have a3 : e3 v = 0 := x3 (r := 0) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x5 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact x7 h3 h4 (by omega) (by omega)
  | slli rd rs sh =>
    have hV := CjU.V_slli _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 19 := x1 (r := 19) (by omega)
    have a3 : e3 v = 1 := x3 (r := 1) (by omega)
    have a4 : v >>> 26 = 0 := shr_eq (k := 26) (r := 0) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a4, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact xC (by omega)
  | srli rd rs sh =>
    have hV := CjU.V_srli _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 19 := x1 (r := 19) (by omega)
    have a3 : e3 v = 5 := x3 (r := 5) (by omega)
    have a4 : v >>> 26 = 0 := shr_eq (k := 26) (r := 0) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a4, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact xC (by omega)
  | jalr rd rs =>
    have hV := CjU.V_jalr _ _ g
    obtain ⟨h1, h2⟩ := g
    subst h1
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 103 := x1 (r := 103) (by omega)
    have a3 : e3 v = 0 := x3 (r := 0) (by omega)
    have a4 : v >>> 20 = 0 := shr_eq (k := 20) (r := 0) (by omega) (by omega)
    have a2 : e2 v = 0 := x2 (r := 0) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a4, a2, jk]; jred
    · simp only [gA, jk, jA]; jred; exact a2
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred
  | alu op rd a b =>
    have hV := CjU.V_alu _ _ _ _ g
    obtain ⟨h1, h2, h3, h4, h5⟩ := g
    obtain ⟨f1, f5, f6⟩ := alu_bits op h4 h5
    generalize encG _ = v at hV ⊢
    have a1 : e1 v = 51 := x1 (r := 51) (by omega)
    have a3 : e3 v = (aluF op).2 := by
      rw [x3 (r := (aluF op).2.toNat) (by omega)]; exact u64 (U64.toU_toNat _ (by omega))
    have a4 : v >>> 25 = (aluF op).1 := by
      have := shr_eq (v := v) (k := 25) (r := (aluF op).1.toNat) (by omega) (by omega)
      exact this.trans (u64 (U64.toU_toNat _ (by omega)))
    have a5 : e15 (aluF op).2 (aluF op).1 = op.toUInt64 := f1
    have a6 : (op.toUInt64 == 0) = false := by rw [beq0 (by omega)]; simp; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a4, a5, a6, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 (by omega)
    · simp only [gB, jk, jB]; jred; exact x4 (by omega)
    · simp only [gC, jk, jC]; jred; exact x5 (by omega)
  | beq a b o =>
    have hV := CjU.V_beq _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    unfold CjU.VB at hV
    generalize encG _ = v at hV ⊢
    obtain ⟨q0, q2, q3, q4⟩ := B_fields h1 h2 (by omega) hV
    have a1 : e1 v = 99 := x1 (r := 99) q0
    have a3 : e3 v = 0 := x3 (r := 0) q2
    have a8 : e8 v = iu (4 * o) := x8_br (by omega) (by omega) (by omega) h1 h2 hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a8, and3_e, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x4 q3
    · simp only [gB, jk, jB]; jred; exact x5 q4
    · simp only [gC, jk, jC]; jred; rw [a8]; exact x13 (by omega) (by omega)
  | bne a b o =>
    have hV := CjU.V_bne _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    unfold CjU.VB at hV
    generalize encG _ = v at hV ⊢
    obtain ⟨q0, q2, q3, q4⟩ := B_fields h1 h2 (by omega) hV
    have a1 : e1 v = 99 := x1 (r := 99) q0
    have a3 : e3 v = 1 := x3 (r := 1) q2
    have a8 : e8 v = iu (4 * o) := x8_br (by omega) (by omega) (by omega) h1 h2 hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a8, and3_e, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x4 q3
    · simp only [gB, jk, jB]; jred; exact x5 q4
    · simp only [gC, jk, jC]; jred; rw [a8]; exact x13 (by omega) (by omega)
  | bltu a b o =>
    have hV := CjU.V_bltu _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    unfold CjU.VB at hV
    generalize encG _ = v at hV ⊢
    obtain ⟨q0, q2, q3, q4⟩ := B_fields h1 h2 (by omega) hV
    have a1 : e1 v = 99 := x1 (r := 99) q0
    have a3 : e3 v = 6 := x3 (r := 6) q2
    have a8 : e8 v = iu (4 * o) := x8_br (by omega) (by omega) (by omega) h1 h2 hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a8, and3_e, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x4 q3
    · simp only [gB, jk, jB]; jred; exact x5 q4
    · simp only [gC, jk, jC]; jred; rw [a8]; exact x13 (by omega) (by omega)
  | blt a b o =>
    have hV := CjU.V_blt _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    unfold CjU.VB at hV
    generalize encG _ = v at hV ⊢
    obtain ⟨q0, q2, q3, q4⟩ := B_fields h1 h2 (by omega) hV
    have a1 : e1 v = 99 := x1 (r := 99) q0
    have a3 : e3 v = 4 := x3 (r := 4) q2
    have a8 : e8 v = iu (4 * o) := x8_br (by omega) (by omega) (by omega) h1 h2 hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a8, and3_e, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x4 q3
    · simp only [gB, jk, jB]; jred; exact x5 q4
    · simp only [gC, jk, jC]; jred; rw [a8]; exact x13 (by omega) (by omega)
  | bgeu a b o =>
    have hV := CjU.V_bgeu _ _ _ g
    obtain ⟨h1, h2, h3⟩ := g
    unfold CjU.VB at hV
    generalize encG _ = v at hV ⊢
    obtain ⟨q0, q2, q3, q4⟩ := B_fields h1 h2 (by omega) hV
    have a1 : e1 v = 99 := x1 (r := 99) q0
    have a3 : e3 v = 7 := x3 (r := 7) q2
    have a8 : e8 v = iu (4 * o) := x8_br (by omega) (by omega) (by omega) h1 h2 hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a3, a8, and3_e, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x4 q3
    · simp only [gB, jk, jB]; jred; exact x5 q4
    · simp only [gC, jk, jC]; jred; rw [a8]; exact x13 (by omega) (by omega)
  | jal rd o =>
    have hV := CjU.V_jal _ _ g
    have h1 : rd < 32 := g
    obtain ⟨b1, b2⟩ := hjal rd o rfl
    obtain ⟨q0, q1, q2, q3⟩ := J_fields h1 (by omega) hV
    generalize encG _ = v at hV q0 q1 q2 q3 ⊢
    have a1 : e1 v = 111 := x1 (r := 111) q0
    have a9 : e9 v = iu (4 * o) := x9 (by omega) (by omega) q3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [e25o, a1, a9, and3_e, jk]; jred
    · simp only [gA, jk, jA]; jred; exact x2 q1
    · simp only [gB, jk, jB]; jred
    · simp only [gC, jk, jC]; jred; rw [a9]; exact x13 b1 b2

/-! ## the fields of `JViewBits` -/

theorem jv_lt : ∀ j : J, JOK j → (encG j).toNat < 2 ^ 32 := fun j hj => encG_lt j hj.1

theorem core (j : J) (hj : JOK j) :
    e25 (encG j) = jk j ∧ gA (encG j) (jk j) = jA j ∧ gB (encG j) (jk j) = jB j ∧
      gC (encG j) (jk j) = jC j := by
  rw [e25_o (jv_lt j hj)]; exact core0 j hj

theorem jv_big : ∀ v : UInt64, 4294967295 < v → e25 v = 0 := by
  intro v h
  show (if 4294967295 < v then 0 else e25o v) = _
  rw [ite_eq_left h]

theorem jv_kind : ∀ j : J, JOK j → e25 (encG j) = jk j := fun j hj => (core j hj).1

theorem jv_A : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e21 c i = jA j := by
  intro c i j h hj
  rw [e21_f, h, (core j hj).1]; exact (core j hj).2.1

theorem jv_B : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e22 c i = jB j := by
  intro c i j h hj
  rw [e22_f, h, (core j hj).1]; exact (core j hj).2.2.1

theorem jv_C : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e23 c i = jC j := by
  intro c i j h hj
  rw [e23_f, h, (core j hj).1]; exact (core j hj).2.2.2

theorem e24_f (c : Buf) (i : UInt64) :
    e24 c i = if e25 (bget c i) == 8 then e15 (e3 (bget c i)) (bget c i >>> 25) else 0 := rfl

theorem jv_op : ∀ (c : Buf) (i : UInt64) (j : J), bget c i = encG j → JOK j → e24 c i = jop j := by
  intro c i j h hj
  rw [e24_f, h, jv_kind j hj]
  cases j with
  | alu op rd a b =>
    obtain ⟨g, -⟩ := hj
    have hV := CjU.V_alu _ _ _ _ g
    obtain ⟨h1, h2, h3, h4, h5⟩ := g
    obtain ⟨f1, f5, f6⟩ := alu_bits op h4 h5
    simp only [jk, jop]; jred
    generalize encG _ = v at hV ⊢
    have a3 : e3 v = (aluF op).2 := by
      rw [x3 (r := (aluF op).2.toNat) (by omega)]; exact u64 (U64.toU_toNat _ (by omega))
    have a4 : v >>> 25 = (aluF op).1 := by
      have := shr_eq (v := v) (k := 25) (r := (aluF op).1.toNat) (by omega) (by omega)
      exact this.trans (u64 (U64.toU_toNat _ (by omega)))
    rw [a3, a4]; exact f1
  | _ => simp only [jk, jop]; jred

theorem jv_zero : ∀ (c : Buf) (i : UInt64), bget c i = 0 →
    e21 c i = 0 ∧ e22 c i = 0 ∧ e23 c i = 0 ∧ e24 c i = 0 := by
  intro c i h
  have hk : e25 0 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e21_f, h, hk]; decide
  · rw [e22_f, h, hk]; decide
  · rw [e23_f, h, hk]; decide
  · rw [e24_f, h, hk]; decide

/-- **the accessor layer reads the J view** -/
theorem jViewBits : JViewBits where
  l2_lt := jv_lt
  l2_big := jv_big
  l2_kind := jv_kind
  l2_A := jv_A
  l2_B := jv_B
  l2_C := jv_C
  l2_op := jv_op
  l2_zero := jv_zero

end JT

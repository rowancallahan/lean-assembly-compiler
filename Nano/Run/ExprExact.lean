/- Exactness: the instruction lists of Expr.lean ARE the words Gen emits.  `encG` maps a template instruction to
the word C's own encoders (g1–g5, g10–g12) produce; each lemma says: Gen's emitter appends exactly `template.map encG`.
Together with Bridge.lean (C's encoders = nano-v2 `I.enc`, which Enc/Sim tie to Sail) this closes the gap between
the abstract-machine statements of Expr.lean and the generated code. -/
import Nano.Run.Expr
import Nano.Codegen.Gen
import Nano.Base.U64
namespace C
/-- push register `d`: `g21` for any register, used by the proofs only -/
def g22 (o : Buf) (d : UInt64) : Buf :=
  let h := bsize o;
  g83 (g83 (g83 (g83 o (g10 31 31 g_908)) (g4 7 31 30 8)) (g13 0 (h + 2) 1)) (g12 d 31 0)
end C
namespace CallProbe
open C

/-- an Int offset as C's two's-complement UInt64 -/
def iu (z : Int) : UInt64 := UInt64.ofNat (z % 2 ^ 64).toNat

/-- (funct7, funct3) of g31's table: the table's `rv` column (Nano/Base/OpTab) -/
def aluF (op : Nat) : UInt64 × UInt64 := (OpTab.row op).rv

def encG : J → UInt64
  | .addi rd rs imm => g10 rd.toUInt64 rs.toUInt64 (iu imm)
  | .ld rd rs off => g11 rd.toUInt64 rs.toUInt64 (iu off)
  | .sd r2 r1 off => g12 r2.toUInt64 r1.toUInt64 (iu off)
  | .jal rd off => g5 rd.toUInt64 (iu (4 * off))
  | .bgeu a b off => g4 7 a.toUInt64 b.toUInt64 (iu (4 * off))
  | .beq a b off => g4 0 a.toUInt64 b.toUInt64 (iu (4 * off))
  | .bltu a b off => g4 6 a.toUInt64 b.toUInt64 (iu (4 * off))
  | .alu op rd a b => g1 (aluF op).1 (aluF op).2 rd.toUInt64 a.toUInt64 b.toUInt64
  | .slli rd rs sh => g2 g_19 1 rd.toUInt64 rs.toUInt64 sh.toUInt64
  | .lbu rd rs off => g2 g_3 4 rd.toUInt64 rs.toUInt64 (iu off)
  | .srli rd rs sh => g2 g_19 5 rd.toUInt64 rs.toUInt64 sh.toUInt64
  | .bne a b off => g4 1 a.toUInt64 b.toUInt64 (iu (4 * off))
  | .sb r2 r1 off => g3 0 r2.toUInt64 r1.toUInt64 (iu off)
  | .blt a b off => g4 4 a.toUInt64 b.toUInt64 (iu (4 * off))
  | .jalr rd rs => g2 g_103 0 rd.toUInt64 rs.toUInt64 0

theorem g31_exact (o : Buf) (p : Nat) (hp : 1 ≤ p) (hp8 : p ≤ 10) :
    g31 o p.toUInt64 = o ++ (binO p).map encG := by
  unfold g31
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [binO, binG, encG, g83, bpush, iu, aluF, g12, g1, g3, g_31, g_35, g_51, g_127]

theorem g30_exact (o : Buf) : g30 o 8 = o ++ (popT 8).map encG ∧ g30 o 16 = o ++ (popT 16).map encG := by
  constructor <;> simp [g30, popT, encG, g83, bpush, iu, g10, g11, g2]

theorem iu_toNat (z : Int) : (iu z).toNat = (z % 2 ^ 64).toNat := by
  unfold iu; simp only [UInt64.toNat_ofNat']; omega

/-- C's jump offset `(b − a) <<< 2` (words a = h + 2 → stub word 1) is the template's `jal x0 (tgt − (q+2))`, tgt = 1 -/
theorem jal_off (q : Nat) (hq : q < 2 ^ 32) :
    ((1 : UInt64) - (UInt64.ofNat q + 2)) <<< 2 = iu (4 * (((1 : Nat) : Int) - ((q : Int) + 2))) := by
  apply UInt64.toNat.inj
  rw [iu_toNat]
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_sub, UInt64.toNat_add, Nat.shiftLeft_eq]
  omega

theorem g22_exact (o : Buf) (d : Nat) (ho : o.length < 2 ^ 32) :
    g22 o d.toUInt64 = o ++ (pushA 1 o.length d).map encG := by
  unfold g22 g13
  have hh : bsize o = o.length.toUInt64 := rfl
  have := jal_off o.length ho
  have i0 : iu 0 = 0 := by decide
  have i8 : iu 8 = 8 := by decide
  have im8 : iu (-8) = g_0 - 8 := by decide
  have i16 : iu (4 * 2) = 8 := by decide
  simp [pushA, push, encG, g83, bpush, hh, g10, g12, g4, g2, g3, g5, i0, i8, im8, this, g_908, g_0, g_31, g_35, g_99, g_127, g_4095, g_1023, g_255, g_1, g_111]

section prims
local macro "gsimp" : tactic => `(tactic| simp [encG, g83, bpush, iu, g10, g11, g12, g1, g2, g3, g4, aluF, g_0, g_3, g_16, g_19, g_31, g_35, g_51, g_63, g_99, g_103, g_127, g_4095, g_15, g_1])

theorem g21_len29 (o : Buf) (ho : o.length + 1 < 2 ^ 32) : g21 (g83 o (g10 5 29 0)) = o ++ (lenT 1 o.length).map encG := by
  have h := g22_exact (g83 o (g10 5 29 0)) 5 (by simpa [g83, bpush] using ho)
  have e : g21 (g83 o (g10 5 29 0)) = g22 (g83 o (g10 5 29 0)) (5 : Nat).toUInt64 := rfl
  rw [e, h]; simp only [lenT, List.map_cons]
  have e2 : g10 5 29 0 = encG (.addi 5 29 0) := by decide
  rw [e2]; simp [g83, bpush]

theorem g32_len (o : Buf) (u : UInt64) (ho : o.length + 1 < 2 ^ 32) : g32 o 1 u = o ++ (lenT 1 o.length).map encG := by
  unfold g32; simpa using g21_len29 o ho

theorem g32_len3 (o : Buf) (u : UInt64) (ho : o.length + 1 < 2 ^ 32) : g32 o 3 u = o ++ (lenT 1 o.length).map encG := by
  unfold g32; simpa using g21_len29 o ho

theorem g32_rd (o : Buf) (u : UInt64) : g32 o 2 u = o ++ rdT.map encG := by
  unfold g32; simp [rdT]; gsimp

theorem g32_bsize (o : Buf) (u : UInt64) : g32 o 6 u = o ++ bsizeT.map encG := by
  unfold g32; simp [bsizeT]; gsimp

theorem g32_bget (o : Buf) (u : UInt64) : g32 o 7 u = o ++ bgetT.map encG := by
  unfold g32 g30; simp [bgetT]; gsimp
end prims

/-! ### li (g23) -/
theorem iu_nat (n : Nat) (h : n < 2 ^ 64) : iu (n : Int) = UInt64.ofNat n := by
  unfold iu; congr 1; omega

theorem sh11 (v b : UInt64) (k : Nat) (hb : b.toNat = 11 * k) (hk : k < 6) :
    v >>> b = UInt64.ofNat (v.toNat / 2 ^ (11 * k)) := by
  apply UInt64.toNat.inj
  have : v.toNat / 2 ^ (11 * k) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.toNat_lt
  rw [UInt64.toNat_shiftRight, hb, Nat.mod_eq_of_lt (show 11 * k < 64 by omega), Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat_of_lt' this]

theorem li_and (A : Nat) (h : A < 2 ^ 64) : UInt64.ofNat A &&& 2047 = UInt64.ofNat (A % 2048) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_ofNat_of_lt' h, UInt64.toNat_ofNat_of_lt' (show A % 2048 < 2 ^ 64 by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod A 11

/-- li's further pieces -/
theorem g73_exact (d : Nat) (v : UInt64) : ∀ (n k : Nat) (o : Buf) (b : UInt64), k ≤ n → k < 6 → b.toNat = 11 * k →
    g73 n o d.toUInt64 v b = o ++ (liQ d v.toNat k).map encG
  | 0, k, o, b, h, _, _ => by have : k = 0 := by omega
                              subst this; simp [g73, liQ]
  | n + 1, 0, o, b, _, _, hb => by
    have : b = 0 := UInt64.toNat.inj (by simpa using hb)
    subst this; simp [g73, liQ]
  | n + 1, k + 1, o, b, h, hk, hb => by
    have b0 : ¬ (b == 0) = true := by
      intro e; have := eq_of_beq e; subst this; simp at hb
    have b1 : (b - 11).toNat = 11 * k := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp only [hb, UInt64.reduceToNat]; omega
    simp only [g73, ite_eq_right b0]
    rw [g73_exact d v n k _ _ (by omega) (by omega) b1, sh11 v _ k b1 (by omega),
      li_and _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.toNat_lt)]
    simp only [liQ, List.map_cons, encG, g83, bpush, iu_nat _ (show v.toNat / 2 ^ (11 * k) % 2048 < 2 ^ 64 by omega)]
    simp

/-! ### CONST, LOCAL -/
theorem g21_eq (o : Buf) : g21 o = g22 o 5 := rfl

theorem g23_exact (o : Buf) (d : Nat) (v : UInt64) : g23 o d.toUInt64 v = o ++ (liT d v).map encG := by
  obtain ⟨b, hb, e⟩ : ∃ b : UInt64, b.toNat = 11 * liN v.toNat ∧ g23 o d.toUInt64 v = g73 5 (g83 o (g10 d.toUInt64 0 (v >>> b))) d.toUInt64 v b := by
    refine ⟨_, ?_, rfl⟩
    simp only [g79, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, liN]
    repeat' split
    all_goals rfl
  have hk := liN_le v.toNat
  rw [e, g73_exact d v 5 (liN v.toNat) _ b hk (by omega) hb, sh11 v b _ hb (by omega)]
  simp only [liT, List.map_cons, encG, g83, bpush,
    iu_nat _ (Nat.lt_of_le_of_lt (Nat.div_le_self v.toNat (2 ^ (11 * liN v.toNat))) v.toNat_lt)]
  simp

theorem const_exact (o : Buf) (v : UInt64) (ho : o.length + 17 + 4 < 2 ^ 32) :
    g21 (g23 o 5 v) = o ++ (constT 1 o.length v).map encG := by
  have h1 : g23 o (5 : Nat).toUInt64 v = o ++ (liT 5 v).map encG := g23_exact o 5 v
  have hl := liT_le 5 v
  rw [g21_eq]
  have e5 : (5 : UInt64) = (5 : Nat).toUInt64 := rfl
  rw [e5, h1, g22_exact _ 5 (by simp; omega)]
  simp [constT]

theorem g24_off (p s : Nat) (hp : p < 251) (hs : s < 251) : g24 p.toUInt64 s.toUInt64 = iu (offOf p s) := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  unfold g24 offOf
  apply UInt64.toNat.inj
  rw [iu_toNat]
  by_cases h : s < p
  · have h' : s.toUInt64 < p.toUInt64 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    simp [h, h', UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_sub, Nat.shiftLeft_eq, g_16]
    omega
  · have h' : ¬ s.toUInt64 < p.toUInt64 := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    simp [h, h', UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_sub, Nat.shiftLeft_eq, g_0, hsz]
    omega

theorem toU_add (a b : Nat) : (a + b).toUInt64 = a.toUInt64 + b.toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]

theorem g25_exact (p : Nat) (hp : p < 251) : ∀ (n w s : Nat) (o : Buf), w ≤ n → s + w < 251 → o.length + 5 * w + 4 < 2 ^ 32 →
    g25 n p.toUInt64 s.toUInt64 w.toUInt64 o = o ++ (localT 1 p s o.length w).map encG
  | 0, w, s, o, hw, _, _ => by
      have : w = 0 := by omega
      subst this; simp [g25, localT]
  | n + 1, w, s, o, hw, hs, ho => by
    rcases w with _ | w
    · simp [g25, localT]
    · have hne : ¬ ((w + 1).toUInt64 == 0) = true := by
        simp [Nat.toUInt64, UInt64.ofNat_add]
        intro h; have := congrArg UInt64.toNat h; simp at this; omega
      have e1 : (w + 1).toUInt64 - 1 = w.toUInt64 := by simp
      have e2 : s.toUInt64 + 1 = (s + 1).toUInt64 := by simp
      have hv : g11 5 8 (g24 p.toUInt64 s.toUInt64) = encG (.ld 5 8 (offOf p s)) := by
        rw [g24_off p s hp (by omega)]; simp [encG]
      have hL : (o ++ [encG (.ld 5 8 (offOf p s))]).length < 2 ^ 32 := by simp; omega
      have hpush := g22_exact (o ++ [encG (.ld 5 8 (offOf p s))]) 5 hL
      simp only [g25, hne, ite_false, Bool.false_eq_true]
      rw [e1, e2, g21_eq]
      simp only [g83, bpush, hv]
      have e5 : (5 : UInt64) = (5 : Nat).toUInt64 := rfl
      rw [e5, hpush]
      rw [g25_exact p hp n w (s + 1) _ (by omega) (by omega) (by simp [pushA_len]; omega)]
      simp [localT, pushA_len, List.append_assoc]

/-- the whole of LOCAL as emitted: g25 (fuel 256, as in g36) -/
theorem local_exact (p s w : Nat) (o : Buf) (hp : p < 251) (hw : w < 251) (hs : s + w < 251) (ho : o.length + 5 * w + 4 < 2 ^ 32) :
    g25 256 p.toUInt64 s.toUInt64 w.toUInt64 o = o ++ (localT 1 p s o.length w).map encG :=
  g25_exact p hp 256 w s o (by omega) hs ho

end CallProbe

import Nano.Lexer.Lex2
import Nano.Lexer.Lex2Spec
import Nano.Lexer.NlSpec
import Nano.Lexer.KwResSound
import Nano.Base.U64
namespace LexSpec
open C


theorem drop_cons {x : List UInt8} {n : Nat} (h : n < x.length) : x.drop n = x.getD n 0 :: x.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [List.getD_eq_getElem?_getD, h]

theorem s0_eq (b : UInt8) : s0 b.toUInt64 = if isW b then 1 else 0 := by
  have : ∀ v : BitVec 8, s0 (UInt8.ofBitVec v).toUInt64 = if isW (UInt8.ofBitVec v) then 1 else 0 := by decide
  exact this b.toBitVec

/-- facts about a digit byte -/
theorem isD_ne (c : UInt8) (h : isD c = true) :
    c ≠ 32 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 45 ∧ c ≠ 47 ∧ c ≠ 64 ∧ c ≠ 120 ∧ c ≠ 88 ∧ c ≠ 95 ∧ isW c = true ∧ isHex c = true ∧
      hexDig c = c.toNat - 48 ∧ hexDig c < 10 ∧ c ≠ 98 ∧ c ≠ 66 ∧ c ≠ 111 ∧ c ≠ 79 := by
  have : ∀ v : BitVec 8, isD (UInt8.ofBitVec v) = true → UInt8.ofBitVec v ≠ 32 ∧ UInt8.ofBitVec v ≠ 10 ∧
      UInt8.ofBitVec v ≠ 13 ∧ UInt8.ofBitVec v ≠ 45 ∧ UInt8.ofBitVec v ≠ 47 ∧ UInt8.ofBitVec v ≠ 64 ∧
      UInt8.ofBitVec v ≠ 120 ∧ UInt8.ofBitVec v ≠ 88 ∧ UInt8.ofBitVec v ≠ 95 ∧ isW (UInt8.ofBitVec v) = true ∧
      isHex (UInt8.ofBitVec v) = true ∧ hexDig (UInt8.ofBitVec v) = (UInt8.ofBitVec v).toNat - 48 ∧
      hexDig (UInt8.ofBitVec v) < 10 ∧ UInt8.ofBitVec v ≠ 98 ∧ UInt8.ofBitVec v ≠ 66 ∧ UInt8.ofBitVec v ≠ 111 ∧
      UInt8.ofBitVec v ≠ 79 := by decide
  exact this c.toBitVec h

/-- an all-digit word is a decimal for `radix` -/
theorem radix_allD (w : List UInt8) (h : w.all isD = true) : radix w = some (10, w) := by
  unfold radix
  split
  · rename_i c r
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, -, -, n120, n88, n95, -, -, -, -, n98, n66, n111, n79⟩ := isD_ne c h.2.1
    rw [ite_eq_right (fun e => e.elim n120 n88), ite_eq_right (fun e => e.elim n98 n66), ite_eq_right (fun e => e.elim n111 n79), ite_eq_right n95]
  · rfl

theorem sep_allD (w : List UInt8) (h : w.all isD = true) (a : Nat) :
    w.foldl (fun a c => if c = 95 then a else a * 10 + hexDig c) a = w.foldl (fun a b => a * 10 + (b.toNat - 48)) a := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, -, -, -, -, n95, -, -, hv, -⟩ := isD_ne c h.1
    simp only [List.foldl_cons, ite_eq_right n95, hv]
    exact ih h.2 _

/-- an all-digit word of 2^64 or more is no `numLit` either -/
theorem numLit_allD (w : List UInt8) (h : w.all isD = true) (hn : ¬ numN w < 2 ^ 64) : numLit w = false := by
  simp only [numLit, radix_allD w h, sepN, sep_allD w h]
  rw [Bool.and_eq_false_iff]; right
  simpa [numN] using hn

theorem len_toNat {x : List UInt8} (h : x.length < 2 ^ 32) : (len x).toNat = x.length := by
  simp [len]; omega

theorem lt_len {x : List UInt8} {p : UInt64} (h : x.length < 2 ^ 32) :
    (p < len x) ↔ p.toNat < x.length := by
  rw [UInt64.lt_iff_toNat_lt, len_toNat h]

theorem rd_eq (x : List UInt8) (p : UInt64) : rd x p = (x.getD p.toNat 0).toUInt64 := rfl

/-- s1 consumes the maximal word -/
theorem s1_eq : ∀ (n : Nat) (x : List UInt8) (p : UInt64), x.length < 2 ^ 32 → p.toNat ≤ x.length →
    x.length - p.toNat ≤ n →
    (s1 n x p).toNat = p.toNat + ((x.drop p.toNat).takeWhile isW).length
  | 0, x, p, hx, hp, hn => by
      have : p.toNat = x.length := by omega
      simp [s1, this]
  | n + 1, x, p, hx, hp, hn => by
      simp only [s1]
      by_cases hl : p.toNat < x.length
      · have hlt : p < len x := (lt_len hx).2 hl
        rw [drop_cons hl]
        have h0 : s0 (rd x p) = if isW (x.getD p.toNat 0) then 1 else 0 := by rw [rd_eq]; exact s0_eq _
        generalize x.getD p.toNat 0 = b at h0 ⊢
        by_cases hw : isW b
        · have key : (s0 (rd x p) == 1) = true := by simp [h0, hw]
          have hp1 : (p + 1).toNat = p.toNat + 1 := by
            rw [UInt64.toNat_add]; simp; omega
          have := s1_eq n x (p + 1) hx (by omega) (by omega)
          rw [hp1] at this
          rw [ite_eq_left hlt, ite_eq_left key]
          simp only [this, List.takeWhile_cons, hw]
          simp; omega
        · have key : ¬ (s0 (rd x p) == 1) = true := by simp [h0, hw]
          rw [ite_eq_left hlt, ite_eq_right key]
          simp only [List.takeWhile_cons, hw]
          simp
      · have : p.toNat = x.length := by omega
        have : ¬ p < len x := by rw [lt_len hx]; omega
        simp [*]

theorem isD_eq (b : UInt8) : (48 ≤ b.toUInt64 && b.toUInt64 ≤ 57) = isD b := by
  have : ∀ v : BitVec 8, (48 ≤ (UInt8.ofBitVec v).toUInt64 && (UInt8.ofBitVec v).toUInt64 ≤ 57) = isD (UInt8.ofBitVec v) := by decide
  exact this b.toBitVec

theorem isD_lt (b : UInt8) : isD b = true ↔ (¬ b.toUInt64 < 48 ∧ ¬ 57 < b.toUInt64) := by
  have : ∀ v : BitVec 8, isD (UInt8.ofBitVec v) = true ↔ (¬ (UInt8.ofBitVec v).toUInt64 < 48 ∧ ¬ 57 < (UInt8.ofBitVec v).toUInt64) := by decide
  exact this b.toBitVec

theorem isD_nat (b : UInt8) (h : isD b = true) : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  have : ∀ v : BitVec 8, isD (UInt8.ofBitVec v) = true → 48 ≤ v.toNat ∧ v.toNat ≤ 57 := by decide
  exact this b.toBitVec h

theorem sub48 (b : UInt8) (h : 48 ≤ b.toNat) : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
  have : ∀ v : BitVec 8, 48 ≤ v.toNat → ((UInt8.ofBitVec v).toUInt64 - 48).toNat = v.toNat - 48 := by decide
  exact this b.toBitVec h

theorem and255 (b : UInt8) : b.toUInt64 &&& 255 = b.toUInt64 := by
  have : ∀ v : BitVec 8, (UInt8.ofBitVec v).toUInt64 &&& 255 = (UInt8.ofBitVec v).toUInt64 := by decide
  exact this b.toBitVec

theorem inc_toNat {p : UInt64} {n : Nat} (h : p.toNat < n) (hn : n < 2 ^ 32) : (p + 1).toNat = p.toNat + 1 := by
  rw [UInt64.toNat_add]; simp; omega

theorem take_step {x : List UInt8} {i : Nat} {m : Nat} (hi : i < x.length) :
    (x.drop i).take (m + 1) = x.getD i 0 :: (x.drop (i + 1)).take m := by
  rw [drop_cons hi]; rfl

theorem s2_eq : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), x.length < 2 ^ 32 → e.toNat ≤ x.length → i.toNat ≤ e.toNat →
    e.toNat - i.toNat ≤ n →
    s2 n x i e = if ((x.drop i.toNat).take (e.toNat - i.toNat)).all isD then 1 else 0
  | 0, x, i, e, hx, he, hi, hn => by
      have : e.toNat - i.toNat = 0 := by omega
      simp [s2, this]
  | n + 1, x, i, e, hx, he, hi, hn => by
      simp only [s2]
      by_cases hlt : i < e
      · have hlt' : i.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
        have hl : i.toNat < x.length := by omega
        have e1 : e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 := by omega
        have hr : rd x i = (x.getD i.toNat 0).toUInt64 := rd_eq x i
        have ih := s2_eq n x (i + 1) e hx he (by rw [inc_toNat (by omega) hx]; omega)
          (by rw [inc_toNat (by omega) hx]; omega)
        rw [inc_toNat (by omega) hx] at ih
        rw [e1, take_step hl]
        rw [ite_eq_left hlt, hr]
        generalize x.getD i.toNat 0 = b
        by_cases hb : isD b
        · obtain ⟨h1, h2⟩ := (isD_lt b).1 hb
          simp [hb, ih, h1, h2]
        · have := mt (isD_lt b).2 hb
          by_cases h1 : b.toUInt64 < 48
          · simp [hb, h1]
          · have h2 : 57 < b.toUInt64 := by by_cases h2 : 57 < b.toUInt64 <;> simp_all
            simp [hb, h1, h2]
      · have : e.toNat - i.toNat = 0 := by
          have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
        simp [hlt, this]

/-- the value accumulated by s6 -/
theorem s6_eq : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), x.length < 2 ^ 32 → e.toNat ≤ x.length → i.toNat ≤ e.toNat →
    e.toNat - i.toNat ≤ n → ((x.drop i.toNat).take (e.toNat - i.toNat)).all isD = true →
    (s6 n x i e a).toNat = ((x.drop i.toNat).take (e.toNat - i.toNat)).foldl
      (fun a b => (a * 10 + (b.toNat - 48)) % 2 ^ 64) a.toNat
  | 0, x, i, e, a, hx, he, hi, hn, hd => by
      have : e.toNat - i.toNat = 0 := by omega
      simp [s6, this]
  | n + 1, x, i, e, a, hx, he, hi, hn, hd => by
      simp only [s6]
      by_cases hlt : i < e
      · have hlt' : i.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
        have hl : i.toNat < x.length := by omega
        have e1 : e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 := by omega
        rw [e1, take_step hl] at hd ⊢
        simp only [List.all_cons, Bool.and_eq_true] at hd
        have hge : 48 ≤ (x.getD i.toNat 0).toNat := by
          exact (isD_nat _ hd.1).1
        have hi1 := inc_toNat (p := i) (n := x.length) hl hx
        have hr : rd x i = (x.getD i.toNat 0).toUInt64 := rd_eq x i
        have ih := s6_eq n x (i + 1) e (a * 10 + (rd x i - 48)) hx he (by omega) (by omega)
          (by rw [hi1]; simpa using hd.2)
        rw [hi1] at ih
        simp only [hlt, ite_true, ih, List.foldl_cons]
        congr 1
        rw [hr]
        generalize x.getD i.toNat 0 = b at hge ⊢
        simp [UInt64.toNat_add, UInt64.toNat_mul, sub48 b hge]
      · have : e.toNat - i.toNat = 0 := by
          have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
        simp [hlt, this]

theorem sh (v : UInt64) (k : Nat) (m : UInt64) (hm : m.toNat = 8 * k) (hk : k < 8) : ((v >>> m) &&& 255) = ((v.toNat / 256 ^ k) % 256).toUInt64 := by
  apply UInt64.toNat.inj
  have h1 : 256 ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
  have h8 : 8 * k % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hm, h8, Nat.toUInt64_eq]
  simp only [UInt64.toNat_ofNat, UInt64.toNat_ofNat']
  have h255 : (255 : Nat) % 2 ^ 64 = 255 := by decide
  rw [h255, U64.land255, Nat.shiftRight_eq_div_pow, ← h1]
  omega

theorem q0_eq (o : Buf) (v : UInt64) : q0 o v = o ++ [v &&& 255] := by simp [q0, bpush, k255]

theorem s8_eq (v : UInt64) (o : Buf) : s8 v o = o ++ le8 v.toNat := by
  have h0 : v &&& 255 = ((v.toNat / 256 ^ 0) % 256).toUInt64 := by
    have := sh v 0 0 rfl (by omega); simpa using this
  simp only [s8, q0_eq, le8, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.append_assoc, List.cons_append]
  rw [h0, sh v 1 8 rfl (by omega), sh v 2 16 rfl (by omega), sh v 3 24 rfl (by omega), sh v 4 32 rfl (by omega),
    sh v 5 40 rfl (by omega), sh v 6 48 rfl (by omega), sh v 7 56 rfl (by omega)]

theorem dig_nat (b : UInt8) (h : isD b = true) : (b.toUInt64 - 48).toNat = b.toNat - 48 ∧ b.toNat - 48 ≤ 9 := by
  have := isD_nat b h; exact ⟨sub48 b this.1, by omega⟩

theorem dig53 (b : UInt8) (h : isD b = true) (h5 : ¬ 53 < b.toUInt64) : b.toNat - 48 ≤ 5 := by
  have : ∀ v : BitVec 8, isD (UInt8.ofBitVec v) = true → ¬ 53 < (UInt8.ofBitVec v).toUInt64 → v.toNat - 48 ≤ 5 := by decide
  exact this b.toBitVec h h5

/-- s28 (when it accepts): the digits from `a` on stay below 2^64 -/
theorem s28_sound : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), x.length < 2 ^ 32 → e.toNat ≤ x.length →
    i.toNat ≤ e.toNat → e.toNat - i.toNat ≤ n → ((x.drop i.toNat).take (e.toNat - i.toNat)).all isD = true →
    s28 n x i e a = 1 → ((x.drop i.toNat).take (e.toNat - i.toNat)).foldl (fun a b => a * 10 + (b.toNat - 48)) a.toNat < 2 ^ 64
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [s28] at h
  | n + 1, x, i, e, a, hx, he, hi, hn, hd, h => by
    simp only [s28] at h
    by_cases hlt : i < e
    · rw [ite_eq_left hlt] at h
      have hl : i.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hm : e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 := by omega
      rw [hm, take_step (by omega)] at hd ⊢
      simp only [List.all_cons, Bool.and_eq_true] at hd
      obtain ⟨hb, hd'⟩ := hd
      have hrd : rd x i = (x.getD i.toNat 0).toUInt64 := rd_eq x i
      generalize x.getD i.toNat 0 = bb at hrd hb ⊢
      obtain ⟨d1, d2⟩ := dig_nat _ hb
      simp only [List.foldl_cons]
      have step : ∀ a' : UInt64, a'.toNat = a.toNat * 10 + (bb.toNat - 48) →
          s28 n x (i + 1) e a' = 1 → _ := fun a' ha' h' => by
        have := s28_sound n x (i + 1) e a' hx he (by omega) (by omega) (by rw [hi1]; exact hd') h'
        rw [hi1, ha'] at this; exact this
      by_cases g1 : 1844674407370955161 < a
      · rw [ite_eq_left g1] at h; cases h
      rw [ite_eq_right g1] at h
      have ga : a.toNat ≤ 1844674407370955161 := by
        have := UInt64.not_lt.1 g1; rw [UInt64.le_iff_toNat_le] at this; simpa using this
      have hadd : a.toNat * 10 + (bb.toNat - 48) < 2 ^ 64 →
          (a * 10 + (rd x i - 48)).toNat = a.toNat * 10 + (bb.toNat - 48) := fun hb' => by
        rw [hrd, UInt64.toNat_add, UInt64.toNat_mul, d1, show (10 : UInt64).toNat = 10 from rfl,
          Nat.mod_eq_of_lt (show a.toNat * 10 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hb']
      by_cases g2 : a = 1844674407370955161
      · rw [ite_eq_left (by simpa using g2)] at h
        by_cases g3 : 53 < rd x i
        · rw [ite_eq_left g3] at h; cases h
        rw [ite_eq_right g3] at h
        rw [hrd] at g3
        have d5 := dig53 _ hb g3
        have ga' : a.toNat = 1844674407370955161 := by rw [g2]; rfl
        exact step _ (hadd (by omega)) h
      · rw [ite_eq_right (by simpa using g2)] at h
        have ga' : a.toNat < 1844674407370955161 := by
          have : a.toNat ≠ 1844674407370955161 := fun e => g2 (UInt64.toNat.inj (by simpa using e))
          omega
        exact step _ (hadd (by omega)) h
    · have : e.toNat - i.toNat = 0 := by have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
      rw [this]; simp; exact a.toNat_lt

theorem s7_eq : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : Buf), x.length < 2 ^ 32 → e.toNat ≤ x.length →
    i.toNat ≤ e.toNat → e.toNat - i.toNat ≤ n →
    s7 n x i e o = o ++ (((x.drop i.toNat).take (e.toNat - i.toNat)).flatMap fun b => [1, b.toUInt64]) ++ [0]
  | 0, x, i, e, o, hx, he, hi, hn => by
      have : e.toNat - i.toNat = 0 := by omega
      simp [s7, this, q0_eq]
  | n + 1, x, i, e, o, hx, he, hi, hn => by
      simp only [s7]
      by_cases hlt : i < e
      · have hlt' : i.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
        have hl : i.toNat < x.length := by omega
        have e1 : e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 := by omega
        have hi1 := inc_toNat (p := i) (n := x.length) hl hx
        have ih := s7_eq n x (i + 1) e (q0 (q0 o 1) (rd x i)) hx he (by omega) (by omega)
        rw [hi1] at ih
        have hr : rd x i = (x.getD i.toNat 0).toUInt64 := rd_eq x i
        simp only [hr, q0_eq] at ih
        simp only [hlt, ite_true, hr, q0_eq]
        rw [ih, e1, take_step hl]
        generalize x.getD i.toNat 0 = b
        have : (1 : UInt64) &&& 255 = 1 := by decide
        simp [this, and255]
      · have : e.toNat - i.toNat = 0 := by
          have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
        simp [hlt, this, q0_eq]

/-! ### keyword classification (s3) -/


theorem tu (a : UInt8) (n : Nat) (h : n < 256) : a.toUInt64 = UInt64.ofNat n ↔ a = UInt8.ofNat n := by
  constructor
  · intro e; have := congrArg UInt64.toNat e
    apply UInt8.toNat.inj; simp at this ⊢; omega
  · intro e; subst e; apply UInt64.toNat.inj; simp; omega
theorem tu2 (a : UInt8) (n : Nat) (h : n < 256) :
    a.toUInt64 = (no_index (OfNat.ofNat n : UInt64)) ↔ a = (no_index (OfNat.ofNat n : UInt8)) := tu a n h

/-- the keyword table s3 implements: `kwTable` plus end 97, open 0 (reject), section 98, namespace 92, private 93 -/
def kwX : List (List UInt8 × UInt64) :=
  kwTable ++ [([101, 110, 100], 97), ([111, 112, 101, 110], 0), ([115, 101, 99, 116, 105, 111, 110], 98),
    ([110, 97, 109, 101, 115, 112, 97, 99, 101], 92), ([112, 114, 105, 118, 97, 116, 101], 93)]

theorem nest {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p then (if q then x else y) else y) = (if p ∧ q then x else y) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem rd_seg (x : List UInt8) (p q : UInt64) (m j : Nat) (hj : j < m) (hq : q.toNat = p.toNat + j) :
    rd x q = (((x.drop p.toNat).take m).getD j 0).toUInt64 := by
  rw [rd_eq, hq]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hj, Nat.add_comm]

/-! ### words by their packed bytes (`KwRes.pk`) -/
section
open KwRes

theorem ext8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let v := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) |||
      (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧ (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 ∧ (v >>> 32).toUInt8 = b4 ∧
      (v >>> 40).toUInt8 = b5 ∧ (v >>> 48).toUInt8 = b6 ∧ (v >>> 56).toUInt8 = b7 := by
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [v]

/-- the packed bytes tell the bytes apart -/
theorem pk_inj {w u : List UInt8} {i : Nat} (h : pk w i = pk u i) (j : Nat) (h1 : i ≤ j) (h2 : j < i + 8) : w.getD j 0 = u.getD j 0 := by
  have a := ext8 (w.getD i 0) (w.getD (i + 1) 0) (w.getD (i + 2) 0) (w.getD (i + 3) 0) (w.getD (i + 4) 0) (w.getD (i + 5) 0) (w.getD (i + 6) 0) (w.getD (i + 7) 0)
  have b := ext8 (u.getD i 0) (u.getD (i + 1) 0) (u.getD (i + 2) 0) (u.getD (i + 3) 0) (u.getD (i + 4) 0) (u.getD (i + 5) 0) (u.getD (i + 6) 0) (u.getD (i + 7) 0)
  simp only at a b
  have e : ∀ w : List UInt8, pk w i = (w.getD i 0).toUInt64 ||| ((w.getD (i + 1) 0).toUInt64 <<< 8) ||| ((w.getD (i + 2) 0).toUInt64 <<< 16) |||
    ((w.getD (i + 3) 0).toUInt64 <<< 24) ||| ((w.getD (i + 4) 0).toUInt64 <<< 32) ||| ((w.getD (i + 5) 0).toUInt64 <<< 40) |||
    ((w.getD (i + 6) 0).toUInt64 <<< 48) ||| ((w.getD (i + 7) 0).toUInt64 <<< 56) := fun _ => rfl
  rw [← e] at a b; rw [h] at a
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  have : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 ∨ j = i + 6 ∨ j = i + 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a0.symm.trans b0
  · exact a1.symm.trans b1
  · exact a2.symm.trans b2
  · exact a3.symm.trans b3
  · exact a4.symm.trans b4
  · exact a5.symm.trans b5
  · exact a6.symm.trans b6
  · exact a7.symm.trans b7

/-- a word of at most 16 bytes is its length and its packed bytes -/
theorem pk_word {w u : List UInt8} (hl : w.length = u.length) (h16 : u.length ≤ 16) (h0 : pk w 0 = pk u 0) (h8 : 8 < u.length → pk w 8 = pk u 8) : w = u := by
  apply List.ext_getElem hl
  intro j h1 h2
  have : w.getD j 0 = u.getD j 0 := by
    by_cases c : j < 8
    · exact pk_inj h0 j (by omega) (by omega)
    · exact pk_inj (h8 (by omega)) j (by omega) (by omega)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- `s3` on a word's length and packed bytes: 14, or a row of `kwX` -/
theorem tab_row {T : List (List UInt8 × UInt64)} {f : UInt64 → UInt64 → UInt64 → UInt64} {z : UInt64}
    (hT : ∀ e ∈ T, f e.1.length.toUInt64 (pk e.1 0) (pk e.1 8) = (T.lookup e.1).getD z ∧ e.1.length ≤ 16)
    (hf : ∀ d a b, f d a b = z ∨ ∃ e ∈ T, d = e.1.length.toUInt64 ∧ a = pk e.1 0 ∧ (8 < e.1.length → b = pk e.1 8))
    (w : List UInt8) (hl : w.length < 2 ^ 32) : f w.length.toUInt64 (pk w 0) (pk w 8) = (T.lookup w).getD z := by
  rcases h : T.lookup w with _ | k
  · rcases hf w.length.toUInt64 (pk w 0) (pk w 8) with e | ⟨e, he, h1, h2, h3⟩
    · exact e
    · have hl2 : w.length = e.1.length := by
        have := congrArg UInt64.toNat h1; have := (hT e he).2; simp at *; omega
      have hw := pk_word hl2 (hT e he).2 h2 h3
      exfalso
      have : ∀ (T : List (List UInt8 × UInt64)), e ∈ T → T.lookup e.1 ≠ none := by
        intro T; induction T with
        | nil => simp
        | cons a T ih =>
          intro he hn; simp only [List.lookup] at hn
          split at hn
          · cases hn
          · rename_i hne; rcases List.mem_cons.1 he with rfl | he
            · simp at hne
            · exact ih he hn
      rw [hw] at h; exact this T he h
  · have : ∃ e ∈ T, e.1 = w := by
      have : ∀ T : List (List UInt8 × UInt64), T.lookup w = some k → ∃ e ∈ T, e.1 = w := by
        intro T; induction T with
        | nil => simp [List.lookup]
        | cons a T ih =>
          intro h; simp only [List.lookup] at h
          split at h
          · rename_i hw; exact ⟨a, by simp, (beq_iff_eq.1 hw).symm⟩
          · obtain ⟨e, he, h2⟩ := ih h; exact ⟨e, by simp [he], h2⟩
      exact this T h
    obtain ⟨e, he, rfl⟩ := this
    rw [(hT e he).1, h]
end

/-- the second packed word of a word of at most 8 bytes does not matter -/
theorem row_short {T : List (List UInt8 × UInt64)} {d a b : UInt64}
    (h : ∃ e ∈ T, d = e.1.length.toUInt64 ∧ a = KwRes.pk e.1 0 ∧ e.1.length ≤ 8) :
    ∃ e ∈ T, d = e.1.length.toUInt64 ∧ a = KwRes.pk e.1 0 ∧ (8 < e.1.length → b = KwRes.pk e.1 8) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  exact ⟨e, h1, h2, h3, fun q => absurd q (by omega)⟩

theorem ite_row {c P : Prop} [Decidable c] {x y z : UInt64} (h1 : c → x = z ∨ P) (h2 : y = z ∨ P) : (if c then x else y) = z ∨ P := by
  by_cases h : c
  · rw [if_pos h]; exact h1 h
  · rw [if_neg h]; exact h2

/-- s3 with its packed words made parameters (definitionally the same body) -/
def s3' (d a b : UInt64) : UInt64 :=
  if d == 2 then (if a == 26217 then 32 else if a == 25714 then 40 else 14)
  else if d == 3 then (if a == 6710628 then 1 else if a == 7628140 then 2 else if a == 7627086 then 35 else if a == 6714690 then 36 else if a == 7234924 then 41 else if a == 7632240 then 42 else if a == 7239014 then 72 else if a == 6581861 then 97 else if a == 7423298 then 118 else 14)
  else if d == 4 then (if a == 1852139636 then 33 else if a == 1702063205 then 34 else if a == 1953720652 then 37 else if a == 661546348 then 39 else if a == 2003136098 then 43 else if a == 1952802658 then 45 else if a == 1952805730 then 46 else if a == 1702257000 then 2 else if a == 1852141679 then 0 else if a == 1702195828 then 111 else if a == 1819242306 then 113 else if a == 1919968594 then 119 else if a == 1937012080 then 122 else 14)
  else if d == 5 then (if a == 242471553365 then 38 else if a == 495623371074 then 4 else if a == 435845428066 then 44 else if a == 448613675106 then 47 else if a == 435710945399 then 106 else if a == 435728179558 then 112 else 14)
  else if d == 6 then (if a == 57408486263125 then 3 else if a == 55196578105685 then 135 else if a == 113723913172051 then 89 else 14)
  else if d == 7 then (if a == 31084746153092467 then 98 else if a == 28556934595048048 then 93 else 14)
  else if d == 8 then (if a == 7453010390640911716 then 116 else 14)
  else if d == 9 then (if a == 8247626263119950963 then (if b == 101 then 105 else 14) else if a == 8532478939550215785 then (if b == 101 then 107 else 14) else if a == 7161128523421016430 then (if b == 101 then 92 else 14) else if a == 7310583966391103049 then (if b == 100 then 120 else 14) else 14)
  else if d == 11 then (if a == 7809911787706606916 then (if b == 7423333 then 117 else 14) else 14)
  else 14

/-- a chain of tests on one word -/
theorem s3'_row (d a b : UInt64) : s3' d a b = 14 ∨ ∃ e ∈ kwX, d = e.1.length.toUInt64 ∧ a = KwRes.pk e.1 0 ∧ (8 < e.1.length → b = KwRes.pk e.1 8) := by
  unfold s3'
  repeat' (first | exact .inl rfl | refine ite_row (fun _ => ?_) ?_)
  all_goals first
    | (right; simp only [beq_iff_eq] at *; subst_vars; decide)
    | (right; simp only [beq_iff_eq] at *; subst_vars; exact row_short (by decide))

theorem word_pk (x : List UInt8) (p e : UInt64) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length) (hp : p.toNat ≤ e.toNat) :
    let w := (x.drop p.toNat).take (e.toNat - p.toNat)
    e - p = w.length.toUInt64 ∧ s82 x p e = KwRes.pk w 0 ∧ s82 x (p + 8) e = KwRes.pk w 8 ∧ w.length < 2 ^ 32 := by
  intro w
  have hw : w.length = e.toNat - p.toNat := by simp [w]; omega
  refine ⟨?_, KwRes.s82_eq x p e p 0 hx he hp (by omega) (by omega),
    KwRes.s82_eq x p e (p + 8) 8 hx he hp (by rw [UInt64.toNat_add]; simp; omega) (by omega), by omega⟩
  apply UInt64.toNat.inj; rw [hw]; simp [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hp)]; omega

theorem s3_eq (x : List UInt8) (p e : UInt64) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length) (hp : p.toNat ≤ e.toNat) :
    s3 x p e = (kwX.lookup ((x.drop p.toNat).take (e.toNat - p.toNat))).getD 14 := by
  obtain ⟨h1, h2, h3, h4⟩ := word_pk x p e hx he hp
  have : s3 x p e = s3' (e - p) (s82 x p e) (s82 x (p + 8) e) := rfl
  rw [this, h1, h2, h3]
  exact tab_row (by decide) s3'_row _ h4

/-! ### attribute names (s16), the same technique as s3 -/

def s16' (d a b : UInt64) : UInt64 :=
  if d == 6 then (if a == 111524889521769 then 1 else 0)
  else if d == 8 then (if a == 7308895159698681710 then 1 else 0)
  else if d == 10 then (if a == 7596553776734236787 then (if b == 25978 then 1 else 0) else 0)
  else 0

def atX : List (List UInt8 × UInt64) := attrNames.map (·, 1)

theorem s16'_row (d a b : UInt64) : s16' d a b = 0 ∨ ∃ e ∈ atX, d = e.1.length.toUInt64 ∧ a = KwRes.pk e.1 0 ∧ (8 < e.1.length → b = KwRes.pk e.1 8) := by
  unfold s16'
  repeat' (first | exact .inl rfl | refine ite_row (fun _ => ?_) ?_)
  all_goals first
    | (right; simp only [beq_iff_eq] at *; subst_vars; decide)
    | (right; simp only [beq_iff_eq] at *; subst_vars; exact row_short (by decide))

theorem s16_eq (x : List UInt8) (p e : UInt64) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length) (hp : p.toNat ≤ e.toNat) :
    s16 x p e = if attrNames.contains ((x.drop p.toNat).take (e.toNat - p.toNat)) then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := word_pk x p e hx he hp
  have : s16 x p e = s16' (e - p) (s82 x p e) (s82 x (p + 8) e) := rfl
  rw [this, h1, h2, h3, tab_row (T := atX) (by decide) s16'_row _ h4]
  have : ∀ (l : List (List UInt8)) (w : List UInt8), ((l.map (·, (1 : UInt64))).lookup w).getD 0 = if l.contains w then 1 else 0 := by
    intro l w; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.lookup, List.contains_cons]
      cases h : w == a
      · simpa [h] using ih
      · simp
  exact this _ _


/-! ### the token kind (s4) -/

/-- s4 with its reads/inner calls made parameters (definitionally the same body) -/
def s4' (c d f A B : UInt64) : UInt64 :=
    if c == 32 then if d == 46 then 108 else 90
    else if c == 10 then 90
    else if c == 13 then if d == 10 then 90 else 0
    else if c == 40 then 6
    else if c == 41 then 7
    else if c == 43 then if d == 43 then 87 else 10
    else if c == 45 then if d == 45 then 94 else if d == 62 then 99 else 11
    else if c == 42 then 12
    else if c == 123 then 100
    else if c == 125 then 101
    else if c == 59 then 13
    else if c == 44 then 15
    else if c == 91 then 30
    else if c == 93 then 31
    else if c == 58 then if d == 61 then (if f == 126 then 85 else 9) else if d == 58 then 86 else 8
    else if c == 61 then if d == 61 then 23 else if d == 62 then 19 else if d == 126 then 84 else 83
    else if c == 38 then if d == 38 then if f == 38 then 26 else 64 else 0
    else if c == 124 then if d == 124 then if f == 124 then 27 else 65 else if d == 62 then 53 else 18
    else if c == 60 then if d == 60 then if f == 60 then 28 else 20 else if d == 124 then 52 else if d == 61 then 62 else if d == 45 then 84 else 20
    else if c == 36 then if d == 32 then 52 else 0
    else if c == 62 then if d == 62 then if f == 62 then 29 else 60 else if d == 61 then 61 else 60
    else if c == 33 then if d == 61 then 63 else 66
    else if c == 195 then if d == 151 then 16 else 0
    else if c == 226 then if d == 134 then if f == 146 then 17 else if f == 166 then 71 else 0
      else if d == 137 then if f == 164 then 78 else if f == 165 then 77 else if f == 160 then 79 else 0
      else if d == 136 then if f == 167 then 80 else if f == 168 then 81 else 0
      else if d == 159 then if f == 168 then 102 else if f == 169 then 103 else 0 else 0
    else if c == 194 then if d == 172 then 82 else 0
    else if c == 206 then if d == 187 then 73 else 0
    else if c == 47 then if d == 45 then 95 else 24
    else if c == 37 then 25
    else if c == 46 then 55
    else if c == 94 then if d == 94 then if f == 94 then 22 else 0 else 0
    else if c == 126 then if d == 126 then if f == 126 then 54 else 0 else 0
    else if c == 64 then if d == 91 then 96 else if d == 38 then 67 else 0
    else if c < 48 then (if c == 39 then 200 else if c == 34 then 88 else 0)
    else if c < 58 then (if A == 1 then 5 else 0)
    else if s0 c == 1 then B
    else 0

theorem bcomm (a b : UInt8) : (a == b) = (b == a) := by
  cases h : a == b <;> cases h2 : b == a <;> simp_all (config := {decide := true})

theorem isD_iff (c : UInt8) : (48 ≤ c.toUInt64 ∧ c.toUInt64 ≤ 57) ↔ isD c = true := by
  rw [← isD_eq]; simp


theorem tailc (c : UInt8) (A B : UInt64) (h39 : ¬ c = 39) :
    (if c.toUInt64 < 48 then 0
      else if c.toUInt64 < 58 then if A = 1 then 5 else 0
      else if s0 c.toUInt64 = 1 then B else 0) =
    (if isD c = true then (if A = 1 then 5 else 0) else if isW c = true then B else 0) := by
  have e1 : ∀ v : BitVec 8, ((UInt8.ofBitVec v).toUInt64 < 48 ↔ v.toNat < 48) := by decide
  have e2 : ∀ v : BitVec 8, ((UInt8.ofBitVec v).toUInt64 < 58 ↔ v.toNat < 58) := by decide
  have e3 : ∀ v : BitVec 8, (v.toNat < 48 → (isW (UInt8.ofBitVec v) = true ↔ v.toNat = 39)) ∧ isD (UInt8.ofBitVec v) = decide (48 ≤ v.toNat ∧ v.toNat < 58) := by decide
  have h1 := e1 c.toBitVec
  have h2 := e2 c.toBitVec
  have h3 := e3 c.toBitVec
  have hc : c = UInt8.ofBitVec c.toBitVec := rfl
  have hn : c.toBitVec.toNat = c.toNat := rfl
  rw [hn] at h1 h2 h3
  have hs := s0_eq c
  by_cases a1 : c.toUInt64 < 48
  · have a1' := h1.1 a1
    rw [ite_eq_left a1]
    have hd : isD c = false := by rw [hc]; rw [h3.2]; simp; omega
    rw [hd]
    have : isW c = true ↔ c = 39 := by
      rw [hc] at *; rw [h3.1 a1']; constructor
      · intro h; apply UInt8.toNat.inj; simpa using h
      · intro h; have := congrArg UInt8.toNat h; simpa using this
    have : ¬ isW c = true := fun h => h39 (this.1 h)
    simp [this]
  · have a1' : ¬ c.toBitVec.toNat < 48 := fun h => a1 (h1.2 h)
    rw [ite_eq_right a1]
    by_cases a2 : c.toUInt64 < 58
    · have a2' := h2.1 a2
      have hd : isD c = true := by rw [hc]; rw [h3.2]; simp; omega
      rw [ite_eq_left a2, hd]; simp
    · have a2' : ¬ c.toBitVec.toNat < 58 := fun h => a2 (h2.2 h)
      have hd : isD c = false := by rw [hc]; rw [h3.2]; simp; omega
      rw [ite_eq_right a2, hd, hs]; simp

theorem s4'_eq (c d f : UInt8) (A B : UInt64) :
    s4' c.toUInt64 d.toUInt64 f.toUInt64 A B =
      if (c = 32 ∧ d ≠ 46) ∨ c = 10 ∨ (c = 13 ∧ d = 10) then 90
      else if c = 45 ∧ d = 45 then 94
      else if c = 45 ∧ d = 62 then 99
      else if c = 47 ∧ d = 45 then 95
      else if c = 64 ∧ d = 91 then 96
      else if c = 34 then 88
      else if c = 39 then 200
      else match opTable.find? (fun e => e.1.isPrefixOf [c, d, f]) with
      | some (_, t) => t
      | none => if isD c then (if A == 1 then 5 else 0) else if isW c then B else 0 := by
  by_cases h34 : c = 34
  · subst h34; simp [s4']
  by_cases h39 : c = 39
  · subst h39; simp [s4']
  by_cases h32 : c = 32
  · subst h32
    by_cases d46 : d = 46
    · subst d46; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
    · have : (d.toUInt64 == 46) = false := by have := (tu2 d 46 (by decide)); simp at this ⊢; exact fun e => d46 (this.1 e)
      simp [s4', d46, this]
  by_cases h10 : c = 10
  · subst h10; simp [s4']
  by_cases h13 : c = 13
  · subst h13
    cases d10 : (d == 10) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm] <;> simp_all (config := {decide := true})
  by_cases h40 : c = 40
  · subst h40; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h41 : c = 41
  · subst h41; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h43 : c = 43
  · subst h43; cases d43 : (d == 43) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d43] <;> simp_all (config := {decide := true})
  by_cases h45 : c = 45
  · subst h45
    cases d45 : (d == 45) <;> cases d62 : (d == 62) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d62] <;> simp_all (config := {decide := true}) [isD, isW]
  by_cases h42 : c = 42
  · subst h42; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h123 : c = 123
  · subst h123; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h125 : c = 125
  · subst h125; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h59 : c = 59
  · subst h59; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h44 : c = 44
  · subst h44; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h91 : c = 91
  · subst h91; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h93 : c = 93
  · subst h93; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h58 : c = 58
  · subst h58
    cases d61 : (d == 61) <;> cases f126 : (f == 126) <;> cases d58 : (d == 58) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d61, f126, d58] <;> simp_all (config := {decide := true})
  by_cases h61 : c = 61
  · subst h61
    cases d61 : (d == 61) <;> cases d62 : (d == 62) <;> cases d126 : (d == 126) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d61, d62, d126] <;> simp_all (config := {decide := true})
  by_cases h38 : c = 38
  · subst h38
    cases d38 : (d == 38) <;> cases f38 : (f == 38) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d38, f38] <;> simp_all (config := {decide := true})
  by_cases h124 : c = 124
  · subst h124
    cases d124 : (d == 124) <;> cases f124 : (f == 124) <;> cases d62 : (d == 62) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d124, f124, d62] <;> simp_all (config := {decide := true})
  by_cases h60 : c = 60
  · subst h60
    cases d60 : (d == 60) <;> cases f60 : (f == 60) <;> cases d124 : (d == 124) <;> cases d61 : (d == 61) <;> cases d45 : (d == 45) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d60, f60, d124, d61, d45] <;> simp_all (config := {decide := true})
  by_cases h36 : c = 36
  · subst h36
    cases d32 : (d == 32) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d32] <;> simp_all (config := {decide := true})
  by_cases h62 : c = 62
  · subst h62
    cases d62 : (d == 62) <;> cases f62 : (f == 62) <;> cases d61 : (d == 61) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d62, f62, d61] <;> simp_all (config := {decide := true})
  by_cases h33 : c = 33
  · subst h33
    cases d61 : (d == 61) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d61] <;> simp_all (config := {decide := true})
  by_cases h195 : c = 195
  · subst h195
    cases d151 : (d == 151) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d151] <;> simp_all (config := {decide := true})
  by_cases h226 : c = 226
  · subst h226
    by_cases d134 : d = 134
    · subst d134
      cases f146 : (f == 146) <;> cases f166 : (f == 166) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, f146, f166] <;> simp_all (config := {decide := true})
    by_cases d137 : d = 137
    · subst d137
      cases f164 : (f == 164) <;> cases f165 : (f == 165) <;> cases f160 : (f == 160) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, f164, f165, f160] <;> simp_all (config := {decide := true})
    by_cases d136 : d = 136
    · subst d136
      cases f167 : (f == 167) <;> cases f168 : (f == 168) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, f167, f168] <;> simp_all (config := {decide := true})
    by_cases d159 : d = 159
    · subst d159
      cases f168 : (f == 168) <;> cases f169 : (f == 169) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, f168, f169] <;> simp_all (config := {decide := true})
    have b159 : (d == 159) = false := by simpa using d159
    have b134 : (d == 134) = false := by simpa using d134
    have b137 : (d == 137) = false := by simpa using d137
    have b136 : (d == 136) = false := by simpa using d136
    simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d134, d137, d136, d159, b134, b137, b136, b159] <;> simp_all (config := {decide := true})
  by_cases h194 : c = 194
  · subst h194
    cases d172 : (d == 172) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d172] <;> simp_all (config := {decide := true})
  by_cases h206 : c = 206
  · subst h206
    cases d187 : (d == 187) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d187] <;> simp_all (config := {decide := true})
  by_cases h47 : c = 47
  · subst h47
    cases d45 : (d == 45) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm] <;> simp_all (config := {decide := true}) [isD, isW]
  by_cases h94 : c = 94
  · subst h94
    cases d94 : (d == 94) <;> cases f94 : (f == 94) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d94, f94] <;> simp_all (config := {decide := true})
  by_cases h126 : c = 126
  · subst h126
    cases d126 : (d == 126) <;> cases f126 : (f == 126) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d126, f126] <;> simp_all (config := {decide := true})
  by_cases h37 : c = 37
  · subst h37; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h46 : c = 46
  · subst h46; simp [s4', opTable, List.find?, List.isPrefixOf, bcomm]
  by_cases h64 : c = 64
  · subst h64
    cases d91 : (d == 91) <;> cases d38 : (d == 38) <;> simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, d91, d38] <;> simp_all (config := {decide := true})
  have b32 : (c == 32) = false := by simpa using h32
  have b10 : (c == 10) = false := by simpa using h10
  have b13 : (c == 13) = false := by simpa using h13
  have b40 : (c == 40) = false := by simpa using h40
  have b41 : (c == 41) = false := by simpa using h41
  have b43 : (c == 43) = false := by simpa using h43
  have b45 : (c == 45) = false := by simpa using h45
  have b42 : (c == 42) = false := by simpa using h42
  have b59 : (c == 59) = false := by simpa using h59
  have b123 : (c == 123) = false := by simpa using h123
  have b125 : (c == 125) = false := by simpa using h125
  have b44 : (c == 44) = false := by simpa using h44
  have b91 : (c == 91) = false := by simpa using h91
  have b93 : (c == 93) = false := by simpa using h93
  have b58 : (c == 58) = false := by simpa using h58
  have b61 : (c == 61) = false := by simpa using h61
  have b38 : (c == 38) = false := by simpa using h38
  have b124 : (c == 124) = false := by simpa using h124
  have b60 : (c == 60) = false := by simpa using h60
  have b62 : (c == 62) = false := by simpa using h62
  have b33 : (c == 33) = false := by simpa using h33
  have b195 : (c == 195) = false := by simpa using h195
  have b226 : (c == 226) = false := by simpa using h226
  have b194 : (c == 194) = false := by simpa using h194
  have b206 : (c == 206) = false := by simpa using h206
  have b47 : (c == 47) = false := by simpa using h47
  have b64 : (c == 64) = false := by simpa using h64
  have b36 : (c == 36) = false := by simpa using h36
  have b94 : (c == 94) = false := by simpa using h94
  have b46 : (c == 46) = false := by simpa using h46
  have b126 : (c == 126) = false := by simpa using h126
  have b37 : (c == 37) = false := by simpa using h37
  simp [s4', opTable, List.find?, List.isPrefixOf, tu2, bcomm, b32, b40, b41, b43, b45, b42, b123, b125, h123, h125, b64, b59, b44, b91, b93, b58, b61, b38, b124, b60, b62, b33, b195, b226, b194, b206, b47, b94, b37, h32, h10, h13, h40, h41, h43, h45, h42, h59, h44, h91, h93, h58, h61, h38, h124, h60, h62, h33, h195, h226, h194, h206, h47, h64, h94, h37, b36, h36, b126, h126, b46, h46]
  simp only [h34, h39, ite_false]; exact tailc c A B h39

/-! ### s4 = spec kind -/

def kind (l : List UInt8) : UInt64 :=
  match l with
  | [] => 91
  | c :: r =>
    if (c = 32 ∧ r.getD 0 0 ≠ 46) ∨ c = 10 ∨ (c = 13 ∧ r.getD 0 0 = 10) then 90
    else if c = 45 ∧ r.getD 0 0 = 45 then 94
    else if c = 45 ∧ r.getD 0 0 = 62 then 99
    else if c = 47 ∧ r.getD 0 0 = 45 then 95
    else if c = 64 ∧ r.getD 0 0 = 91 then 96
    else if c = 34 then 88
    else if c = 39 then 200
    else match opTable.find? (fun e => e.1.isPrefixOf (c :: r)) with
    | some (_, t) => t
    | none =>
      if isD c then (if ((c :: r).takeWhile isW).all isD then 5 else 0)
      else if isW c then (kwX.lookup ((c :: r).takeWhile isW)).getD 14 else 0

theorem find_pad (l : List UInt8) :
    opTable.find? (fun e => e.1.isPrefixOf l) = opTable.find? (fun e => e.1.isPrefixOf [l.getD 0 0, l.getD 1 0, l.getD 2 0]) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;>
    simp [opTable, List.find?, List.isPrefixOf, bcomm]

theorem s4_eq_s4' (x : List UInt8) (p : UInt64) :
    s4 x p = if p < len x then s4' (rd x p) (rd x (p + 1)) (rd x (p + 2)) (s2 (len' x) x p (s1 (len' x) x p))
      (s3 x p (s1 (len' x) x p)) else 91 := rfl

theorem tw_len (l : List UInt8) : (l.takeWhile isW).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.takeWhile_cons]; split <;> simp <;> omega

theorem take_takeWhile (l : List UInt8) : l.take (l.takeWhile isW).length = l.takeWhile isW := by
  have h := List.takeWhile_append_dropWhile (p := isW) (l := l)
  calc l.take (l.takeWhile isW).length = ((l.takeWhile isW) ++ (l.dropWhile isW)).take (l.takeWhile isW).length := by rw [h]
    _ = l.takeWhile isW := List.take_left' rfl

theorem s4_kind (x : List UInt8) (p : UInt64) (hx : x.length < 2 ^ 32) (hp : p.toNat ≤ x.length) :
    s4 x p = kind (x.drop p.toNat) := by
  rw [s4_eq_s4']
  by_cases hlt : p < len x
  · have hl : p.toNat < x.length := (lt_len hx).1 hlt
    simp only [hlt, ite_true]
    -- the word end
    have he := s1_eq (len' x) x p hx hp (by unfold len'; omega)
    generalize hed : s1 (len' x) x p = e at *
    have htw : ((x.drop p.toNat).takeWhile isW).length ≤ x.length - p.toNat := by
      have := tw_len (x.drop p.toNat); simp at this; omega
    have he1 : e.toNat ≤ x.length := by omega
    have he2 : p.toNat ≤ e.toNat := by omega
    have hw : (x.drop p.toNat).take (e.toNat - p.toNat) = (x.drop p.toNat).takeWhile isW := by
      rw [← take_takeWhile]; congr 1; omega
    have hA := s2_eq (len' x) x p e hx he1 he2 (by unfold len'; omega)
    have hB := s3_eq x p e hx he1 he2
    rw [hw] at hA hB
    have hc : rd x p = (((x.drop p.toNat).take 3).getD 0 0).toUInt64 := rd_seg x p p 3 0 (by omega) (by simp)
    have hd : rd x (p + 1) = (((x.drop p.toNat).take 3).getD 1 0).toUInt64 :=
      rd_seg x p _ 3 1 (by omega) (by simp [UInt64.toNat_add]; omega)
    have hf : rd x (p + 2) = (((x.drop p.toNat).take 3).getD 2 0).toUInt64 :=
      rd_seg x p _ 3 2 (by omega) (by simp [UInt64.toNat_add]; omega)
    rw [hc, hd, hf, hA, hB, s4'_eq]
    obtain ⟨c, r, hcr⟩ : ∃ c r, x.drop p.toNat = c :: r := ⟨_, _, drop_cons hl⟩
    rw [hcr]
    have e1 : ((c :: r).take 3).getD 1 0 = (c :: r).getD 1 0 := by
      simp [List.getD_eq_getElem?_getD]
    have e2 : ((c :: r).take 3).getD 2 0 = (c :: r).getD 2 0 := by
      simp [List.getD_eq_getElem?_getD]
    have e0 : ((c :: r).take 3).getD 0 0 = (c :: r).getD 0 0 := by simp
    rw [e0, e1, e2, ← find_pad (c :: r)]
    simp only [kind]
    by_cases hall : ((c :: r).takeWhile isW).all isD = true <;> simp [hall]
  · have : p.toNat = x.length := by
      have := (not_congr (lt_len hx (p := p))).1 hlt; omega
    simp [hlt, this, kind]


/-! ### the main loop s9 -/

theorem op_props : ∀ e ∈ opTable, e.2 ≠ 0 ∧ e.2 ≠ 5 ∧ e.2 ≠ 14 ∧ e.2 ≠ 90 ∧ e.2 ≠ 91 ∧ e.2 < 256 := by decide
theorem kw_props : ∀ e ∈ kwTable, e.2 ≠ 0 ∧ e.2 ≠ 5 ∧ e.2 ≠ 14 ∧ e.2 ≠ 90 ∧ e.2 ≠ 91 ∧ e.2 < 256 := by decide

theorem s5_op : ∀ e ∈ opTable, ∀ (x : List UInt8) (p : UInt64), s5 x p e.2 = p + e.1.length.toUInt64 := by
  intro e he x p
  simp only [opTable, List.mem_cons, List.not_mem_nil, or_false] at he
  repeat first
    | (rcases he with rfl | he; · simp [s5])
    | (subst he; simp [s5])

theorem op_props2 : ∀ e ∈ opTable, e.2 ≠ 92 ∧ e.2 ≠ 93 ∧ e.2 ≠ 94 ∧ e.2 ≠ 95 ∧ e.2 ≠ 96 ∧ e.2 ≠ 97 ∧ e.2 ≠ 98 ∧ e.2 ≠ 99 ∧ e.2 ≠ 88 ∧ e.2 ≠ 200 := by decide
theorem kw_props2 : ∀ e ∈ kwTable, e.2 ≠ 92 ∧ e.2 ≠ 93 ∧ e.2 ≠ 94 ∧ e.2 ≠ 95 ∧ e.2 ≠ 96 ∧ e.2 ≠ 97 ∧ e.2 ≠ 98 ∧ e.2 ≠ 99 ∧ e.2 ≠ 88 ∧ e.2 ≠ 200 := by decide
theorem s5_93 (x : List UInt8) (p : UInt64) : s5 x p 93 = s1 (len' x) x p := by simp [s5]

theorem op_len : ∀ e ∈ opTable, e.1.length ≤ 3 := by decide

theorem s5_word (x : List UInt8) (p k : UInt64) (hk : k = 5 ∨ k = 14 ∨ ∃ e ∈ kwTable, e.2 = k) :
    s5 x p k = s1 (len' x) x p := by
  have : k ≠ 9 ∧ k ≠ 16 ∧ k ≠ 19 ∧ k ≠ 23 ∧ k ≠ 17 ∧ k ≠ 26 ∧ k ≠ 27 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 10 ∧
      k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 15 ∧ k ≠ 18 ∧ k ≠ 20 ∧ k ≠ 30 ∧ k ≠ 31 ∧ k ≠ 90 ∧ k ≠ 22 ∧ k ≠ 24 ∧ k ≠ 25 ∧ k ≠ 52 ∧ k ≠ 53 ∧
      k ≠ 60 ∧ k ≠ 61 ∧ k ≠ 62 ∧ k ≠ 63 ∧ k ≠ 64 ∧ k ≠ 65 ∧ k ≠ 66 ∧ k ≠ 54 ∧ k ≠ 55 ∧ k ≠ 71 ∧ k ≠ 73 ∧ k ≠ 100 ∧ k ≠ 101 ∧ k ≠ 102 ∧ k ≠ 103 := by
    rcases hk with rfl | rfl | ⟨e, he, rfl⟩
    · decide
    · decide
    · revert e; decide
  have that : k ≠ 77 ∧ k ≠ 78 ∧ k ≠ 79 ∧ k ≠ 80 ∧ k ≠ 81 ∧ k ≠ 82 ∧ k ≠ 83 ∧ k ≠ 84 ∧ k ≠ 85 ∧ k ≠ 86 ∧ k ≠ 87 ∧ k ≠ 67 ∧ k ≠ 108 := by
    clear this
    rcases hk with rfl | rfl | ⟨e, he, rfl⟩
    · decide
    · decide
    · revert e; decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40⟩ := this
  simp [s5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, that]

theorem lookup_mem : ∀ (L : List (List UInt8 × UInt64)) (w : List UInt8) (k : UInt64), L.lookup w = some k →
    ∃ e ∈ L, e.2 = k
  | [], w, k, h => by simp [List.lookup] at h
  | (a, b) :: L, w, k, h => by
      simp only [List.lookup] at h
      split at h
      · exact ⟨(a, b), by simp, by simpa using h⟩
      · obtain ⟨e, he, h2⟩ := lookup_mem L w k h
        exact ⟨e, by simp [he], h2⟩

theorem lookup_key : ∀ (L : List (List UInt8 × UInt64)) (w : List UInt8) (k : UInt64), L.lookup w = some k →
    ∃ e ∈ L, e.1 = w ∧ e.2 = k
  | [], w, k, h => by simp [List.lookup] at h
  | (a, b) :: L, w, k, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i hw; exact ⟨(a, b), by simp, by simpa using (beq_iff_eq.1 hw).symm, by simpa using h⟩
      · obtain ⟨e, he, h2⟩ := lookup_key L w k h
        exact ⟨e, by simp [he], h2⟩

theorem lookup_app : ∀ (L M : List (List UInt8 × UInt64)) (w : List UInt8),
    (L ++ M).lookup w = (L.lookup w).or (M.lookup w)
  | [], M, w => by simp [List.lookup]
  | (a, b) :: L, M, w => by
      simp only [List.cons_append, List.lookup]
      split <;> simp [lookup_app L M w]

theorem kwX_open : kwX.lookup OPEN = some 0 := by decide
theorem kwX_ns : kwX.lookup NS = some 92 := by decide
theorem kwX_sec : kwX.lookup SEC = some 98 := by decide
theorem kwX_end : kwX.lookup END = some 97 := by decide

/-- no word of `kwX` (keyword, scope word, `open`, `private`) is reserved -/
theorem kwX_res (w : List UInt8) (h : KwRes.reserved w = true) : kwX.lookup w = none := by
  rcases hl : kwX.lookup w with _ | k
  · rfl
  · obtain ⟨e, he, rfl, -⟩ := lookup_key _ _ _ hl
    have : ∀ e ∈ kwX, KwRes.reserved e.1 = false := by decide
    rw [this e he] at h; cases h

theorem kwX_drop (w : List UInt8) (h : dropKw.contains w = true) : kwX.lookup w = some 93 := by
  have : w ∈ dropKw := by simpa using h
  simp only [dropKw, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl <;> decide

theorem lookupN_key : ∀ (L : List (List UInt8 × Nat)) (w : List UInt8) (k : Nat), L.lookup w = some k →
    ∃ e ∈ L, e.1 = w ∧ e.2 = k
  | [], w, k, h => by simp [List.lookup] at h
  | (a, b) :: L, w, k, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i hw; exact ⟨(a, b), by simp, by simpa using (beq_iff_eq.1 hw).symm, by simpa using h⟩
      · obtain ⟨e, he, h2⟩ := lookupN_key L w k h
        exact ⟨e, by simp [he], h2⟩

theorem kwX_old (w : List UInt8) (h1 : ¬ (w = OPEN ∨ w = NS ∨ w = SEC ∨ w = END)) (h2 : ¬ dropKw.contains w = true) :
    kwX.lookup w = kwTable.lookup w := by
  rw [kwX, lookup_app]
  rcases hm : List.lookup w [([101, 110, 100], 97), ([111, 112, 101, 110], 0), ([115, 101, 99, 116, 105, 111, 110], 98),
    ([110, 97, 109, 101, 115, 112, 97, 99, 101], 92), ([112, 114, 105, 118, 97, 116, 101], 93)] with _ | k
  · simp
  · exfalso
    obtain ⟨e, he, rfl, -⟩ := lookup_key _ _ _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp_all (config := {decide := true})

theorem head_getD (r : List UInt8) (b : UInt8) (hb : b ≠ 0) : (r.head? = some b) ↔ (r.getD 0 0 = b) := by
  cases r with
  | nil => simp; exact fun e => hb e.symm
  | cons a r => simp

theorem kind_spec (c : UInt8) (r : List UInt8) :
    (kind (c :: r) = 90 ∧ step (c :: r) = some ([], r)) ∨
    (kind (c :: r) = 94 ∧ c = 45 ∧ r.head? = some 45 ∧ step (c :: r) = some ([], r.tail.dropWhile (· != 10))) ∨
    (kind (c :: r) = 99 ∧ c = 45 ∧ r.head? = some 62 ∧ step (c :: r) = some ([17], r.tail)) ∨
    (kind (c :: r) = 95 ∧ c = 47 ∧ r.head? = some 45 ∧ step (c :: r) =
      (if r.tail.head? == some 45 || r.tail.head? == some 33 then (docWs r.length r.tail.tail).bind fun _ => blockEnd 0 r.tail.tail
       else blockEnd 0 r.tail.tail).bind fun t => if r.tail.head? == some 45 && !declNext 2 t then none
         else if r.tail.head? == some 33 && !cmdNext t then none else some ([], t)) ∨
    (kind (c :: r) = 96 ∧ c = 64 ∧ r.head? = some 91 ∧
      step (c :: r) = (attrEnd r.tail [] false).bind fun t =>
        if declNext 1 t then some ([], t) else none) ∨
    (kind (c :: r) = 88 ∧ step (c :: r) = (text r.length r).map fun (w, t) => (88 :: w, t)) ∨
    (kind (c :: r) = 200 ∧ step (c :: r) = charNum r) ∨
    (∃ e ∈ opTable, kind (c :: r) = e.2 ∧ step (c :: r) = some ([e.2], (c :: r).drop e.1.length) ∧
        e.1.isPrefixOf (c :: r) = true) ∨
    (kind (c :: r) = 5 ∧ ((c :: r).takeWhile isW).all isD = true ∧ step (c :: r) =
      if numN ((c :: r).takeWhile isW) < 2 ^ 64 then some (5 :: le8 (numVal ((c :: r).takeWhile isW)), (c :: r).dropWhile isW)
      else none) ∨
    kind (c :: r) = 0 ∨
    (∃ e ∈ kwTable, kind (c :: r) = e.2 ∧ isW c = true ∧ step (c :: r) =
      if ((c :: r).dropWhile isW).head? == some 33 || (((c :: r).dropWhile isW).head? == some 37 && pctW ((c :: r).takeWhile isW)) then none else some ([e.2], (c :: r).dropWhile isW)) ∨
    (kind (c :: r) = 14 ∧ (KwRes.reserved ((c :: r).takeWhile isW) = false →
      step (c :: r) = if ((c :: r).dropWhile isW).head? == some 33 || (((c :: r).dropWhile isW).head? == some 37 && pctW ((c :: r).takeWhile isW)) then none else
      some (14 :: (((c :: r).takeWhile isW).flatMap fun b => [1, b.toUInt64]) ++ [0], (c :: r).dropWhile isW))) ∨
    (kind (c :: r) = 92 ∧ step (c :: r) = (scopeLine 0 ((c :: r).dropWhile isW)).map fun (n, e) => (scopeTok true n, e)) ∨
    (kind (c :: r) = 98 ∧ step (c :: r) = (scopeLine 1 ((c :: r).dropWhile isW)).map fun (n, e) => (scopeTok true n, e)) ∨
    (kind (c :: r) = 97 ∧ step (c :: r) = (scopeLine 2 ((c :: r).dropWhile isW)).map fun (n, e) => (scopeTok false n, e)) ∨
    (kind (c :: r) = 93 ∧ step (c :: r) =
      if declNext 0 ((c :: r).dropWhile isW) then some ([], (c :: r).dropWhile isW) else none) := by
  unfold kind step
  have e10 := head_getD r 10 (by decide)
  have e46 := head_getD r 46 (by decide)
  by_cases hws : (c = 32 ∧ r.head? ≠ some 46) ∨ c = 10 ∨ (c = 13 ∧ r.head? = some 10)
  · have k : (c = 32 ∧ r.getD 0 0 ≠ 46) ∨ c = 10 ∨ (c = 13 ∧ r.getD 0 0 = 10) := by
      rcases hws with h | h | h
      · exact Or.inl ⟨h.1, fun e => h.2 (e46.2 e)⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, e10.1 h.2⟩)
    have : ((c == 32 && r.head? != some 46) || c == 10 || (c == 13 && r.head? == some 10)) = true := by
      rcases hws with h | h | h <;> simp [h]
    left; simp only [ite_eq_left k, ite_eq_left this]; simp
  have k : ¬ ((c = 32 ∧ r.getD 0 0 ≠ 46) ∨ c = 10 ∨ (c = 13 ∧ r.getD 0 0 = 10)) := fun h =>
    hws (h.elim (fun h => Or.inl ⟨h.1, fun e => h.2 (e46.1 e)⟩) (fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr ⟨h.1, e10.2 h.2⟩))))
  have : ¬ ((c == 32 && r.head? != some 46) || c == 10 || (c == 13 && r.head? == some 10)) = true := by
    intro h; apply hws; simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, by simpa using h.2⟩)
  simp only [k, this, ite_false, Bool.false_eq_true]
  have e45 := head_getD r 45 (by decide)
  have e91 := head_getD r 91 (by decide)
  by_cases a1 : c = 45 ∧ r.head? = some 45
  · have k1 : c = 45 ∧ r.getD 0 0 = 45 := ⟨a1.1, e45.1 a1.2⟩
    have b1 : (c == 45 && r.head? == some 45) = true := by simp [a1]
    right; left; rw [ite_eq_left k1, ite_eq_left b1]; exact ⟨rfl, a1.1, a1.2, rfl⟩
  have k1 : ¬ (c = 45 ∧ r.getD 0 0 = 45) := fun h => a1 ⟨h.1, e45.2 h.2⟩
  have b1 : ¬ (c == 45 && r.head? == some 45) = true := by simpa using a1
  rw [ite_eq_right k1, ite_eq_right b1]
  have e62 := head_getD r 62 (by decide)
  by_cases a9 : c = 45 ∧ r.head? = some 62
  · have k9 : c = 45 ∧ r.getD 0 0 = 62 := ⟨a9.1, e62.1 a9.2⟩
    have b9 : (c == 45 && r.head? == some 62) = true := by simp [a9]
    right; right; left; rw [ite_eq_left k9, ite_eq_left b9]; exact ⟨rfl, a9.1, a9.2, rfl⟩
  have k9 : ¬ (c = 45 ∧ r.getD 0 0 = 62) := fun h => a9 ⟨h.1, e62.2 h.2⟩
  have b9 : ¬ (c == 45 && r.head? == some 62) = true := by simpa using a9
  rw [ite_eq_right k9, ite_eq_right b9]
  by_cases a2 : c = 47 ∧ r.head? = some 45
  · have k2 : c = 47 ∧ r.getD 0 0 = 45 := ⟨a2.1, e45.1 a2.2⟩
    have b2 : (c == 47 && r.head? == some 45) = true := by simp [a2]
    right; right; right; left; rw [ite_eq_left k2, ite_eq_left b2]; exact ⟨rfl, a2.1, a2.2, rfl⟩
  have k2 : ¬ (c = 47 ∧ r.getD 0 0 = 45) := fun h => a2 ⟨h.1, e45.2 h.2⟩
  have b2 : ¬ (c == 47 && r.head? == some 45) = true := by simpa using a2
  rw [ite_eq_right k2, ite_eq_right b2]
  by_cases a3 : c = 64 ∧ r.head? = some 91
  · have k3 : c = 64 ∧ r.getD 0 0 = 91 := ⟨a3.1, e91.1 a3.2⟩
    have b3 : (c == 64 && r.head? == some 91) = true := by simp [a3]
    right; right; right; right; left; rw [ite_eq_left k3, ite_eq_left b3]
    exact ⟨rfl, a3.1, a3.2, rfl⟩
  have k3 : ¬ (c = 64 ∧ r.getD 0 0 = 91) := fun h => a3 ⟨h.1, e91.2 h.2⟩
  have b3 : ¬ (c == 64 && r.head? == some 91) = true := by simpa using a3
  rw [ite_eq_right k3, ite_eq_right b3]
  right; right; right; right; right
  by_cases h34 : c = 34
  · subst h34; exact .inl ⟨by simp, by simp⟩
  by_cases h39 : c = 39
  · subst h39; exact .inr (.inl ⟨by simp, by simp⟩)
  right; right
  simp only [h34, h39, beq_iff_eq, ite_false]
  rcases hf : opTable.find? (fun e => e.1.isPrefixOf (c :: r)) with _ | ⟨s, t⟩
  · simp only [hf]
    by_cases hd : isD c = true
    · by_cases ha : ((c :: r).takeWhile isW).all isD = true
      · by_cases hn : numN ((c :: r).takeWhile isW) < 2 ^ 64
        · simp [hd, ha, hn]
        · simp [hd, ha, hn, numLit_allD _ ha hn]
      · simp [hd, ha]
    · by_cases hw : isW c = true
      · simp only [hd, hw, ite_true, ite_false, Bool.false_eq_true]
        by_cases hres : KwRes.reserved ((c :: r).takeWhile isW) = true
        · -- a reserved word: no step, kind 14 (C rejects it after the kind: s84)
          rw [kwX_res _ hres]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun hf => by rw [hres] at hf; cases hf⟩))))
        have hres' : KwRes.reserved ((c :: r).takeWhile isW) = false := by simpa using hres
        simp only [hres', Bool.or_false]
        by_cases hop : (c :: r).takeWhile isW = OPEN
        · rw [hop, kwX_open]; simp
        have b1 : ((c :: r).takeWhile isW == OPEN) = false := by simpa using hop
        rw [ite_eq_right (by simp [b1])]
        rcases hsk : scopeKw.lookup ((c :: r).takeWhile isW) with _ | kk
        · have hne : ∀ w, w ∈ [NS, SEC, END] → (c :: r).takeWhile isW ≠ w := fun w hw e0 => by
            rw [e0] at hsk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> simp (config := {decide := true}) at hsk
          have hlk : ¬ ((c :: r).takeWhile isW = OPEN ∨ (c :: r).takeWhile isW = NS ∨ (c :: r).takeWhile isW = SEC ∨
            (c :: r).takeWhile isW = END) := fun h => h.elim hop (fun h => h.elim (hne NS (by simp)) (fun h => h.elim
              (hne SEC (by simp)) (hne END (by simp))))
          simp only []
          by_cases hdk : dropKw.contains ((c :: r).takeWhile isW) = true
          · rw [kwX_drop _ hdk, ite_eq_left hdk]; simp
          rw [ite_eq_right hdk, kwX_old _ hlk hdk]
          rcases hl : kwTable.lookup ((c :: r).takeWhile isW) with _ | k
          · simp
          · obtain ⟨e, he, rfl⟩ := lookup_mem _ _ _ hl
            simp only [Option.getD_some]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, rfl, by simp [], rfl⟩)))
        · obtain ⟨e, he, h1, h2⟩ := lookupN_key _ _ _ hsk
          simp only [scopeKw, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> simp only at h1 h2 <;> subst h2 <;> rw [← h1]
          · rw [kwX_ns]; simp
          · rw [kwX_sec]; simp
          · rw [kwX_end]; simp
      · simp [hd, hw]
  · have hmem := List.mem_of_find?_eq_some hf
    have hpre := List.find?_some hf
    simp only [hf]
    left
    exact ⟨(s, t), hmem, rfl, rfl, by simpa using hpre⟩

theorem dw_eq (l : List UInt8) : l.dropWhile isW = l.drop (l.takeWhile isW).length := by
  have h := List.takeWhile_append_dropWhile (p := isW) (l := l)
  calc l.dropWhile isW = ((l.takeWhile isW) ++ (l.dropWhile isW)).drop (l.takeWhile isW).length := (List.drop_left' rfl).symm
    _ = _ := by rw [h]

theorem and255' : (∀ e ∈ opTable, e.2 &&& 255 = e.2) ∧ (∀ e ∈ kwTable, e.2 &&& 255 = e.2) := by decide


theorem word_end (x : List UInt8) (p : UInt64) (hx : x.length < 2 ^ 32) (c : UInt8) (r : List UInt8)
    (hdp : x.drop p.toNat = c :: r) :
    (s1 (len' x) x p).toNat = p.toNat + ((c :: r).takeWhile isW).length ∧
    (s1 (len' x) x p).toNat ≤ x.length ∧
    x.drop (s1 (len' x) x p).toNat = (c :: r).dropWhile isW ∧
    (x.drop p.toNat).take ((s1 (len' x) x p).toNat - p.toNat) = (c :: r).takeWhile isW := by
  have hl : p.toNat < x.length := by
    have := congrArg List.length hdp; simp at this; omega
  have he := s1_eq (len' x) x p hx (by omega) (by unfold len'; omega)
  rw [hdp] at he
  have htw := tw_len (c :: r)
  have hlen : (c :: r).length = x.length - p.toNat := by rw [← hdp]; simp
  refine ⟨he, by omega, ?_, ?_⟩
  · rw [he, dw_eq, ← hdp, List.drop_drop]
  · rw [hdp, he, Nat.add_sub_cancel_left]; exact take_takeWhile _

/-! ### trivia scanners (s12: first byte `b`; s11: nested block comment end) -/

theorem u8_beq (a b : UInt8) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  cases h : a == b
  · have : a ≠ b := by simpa using h
    have : a.toUInt64 ≠ b.toUInt64 := fun e => this (UInt8.toUInt64_inj.1 e)
    simpa using this
  · have : a = b := by simpa using h
    simp [this]

/-- s12 stops at the first byte `b` (or the end) -/
theorem s12_eq : ∀ (n : Nat) (x : List UInt8) (p : UInt64) (b : UInt8), x.length < 2 ^ 32 → p.toNat ≤ x.length →
    x.length - p.toNat ≤ n →
    (s12 n x p b.toUInt64).toNat = p.toNat + ((x.drop p.toNat).takeWhile (· != b)).length
  | 0, x, p, b, hx, hp, hn => by
      have : p.toNat = x.length := by omega
      simp [s12, this]
  | n + 1, x, p, b, hx, hp, hn => by
      simp only [s12]
      by_cases hl : p.toNat < x.length
      · have hlt : p < len x := (lt_len hx).2 hl
        rw [drop_cons hl, ite_eq_left hlt, rd_eq, u8_beq]
        generalize x.getD p.toNat 0 = a
        by_cases ha : (a == b) = true
        · have := beq_iff_eq.1 ha; subst this; rw [ite_eq_left ha]; simp
        · have hp1 : (p + 1).toNat = p.toNat + 1 := inc_toNat hl hx
          have := s12_eq n x (p + 1) b hx (by omega) (by omega)
          rw [hp1] at this
          rw [ite_eq_right ha, this]
          simp at ha; simp [ha]; omega
      · have : p.toNat = x.length := by omega
        have : ¬ p < len x := by rw [lt_len hx]; omega
        simp [*]

theorem dropWhile_eq_drop {p : UInt8 → Bool} (l : List UInt8) : l.dropWhile p = l.drop (l.takeWhile p).length := by
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  calc l.dropWhile p = ((l.takeWhile p) ++ (l.dropWhile p)).drop (l.takeWhile p).length := (List.drop_left' rfl).symm
    _ = _ := by rw [h]

theorem s12_drop (x : List UInt8) (p : UInt64) (b : UInt8) (hx : x.length < 2 ^ 32) (hp : p.toNat ≤ x.length) :
    (s12 (len' x) x p b.toUInt64).toNat ≤ x.length ∧
    x.drop (s12 (len' x) x p b.toUInt64).toNat = (x.drop p.toNat).dropWhile (· != b) := by
  have he := s12_eq (len' x) x p b hx hp (by unfold len'; omega)
  have htw : ((x.drop p.toNat).takeWhile (· != b)).length ≤ (x.drop p.toNat).length := by
    exact (List.takeWhile_prefix _).length_le
  refine ⟨by simp at htw; omega, ?_⟩
  rw [he, dropWhile_eq_drop, List.drop_drop]

theorem s11_end (m : Nat) (x : List UInt8) (q d : UInt64) (hx : x.length < 2 ^ 32) (hq : q.toNat = x.length) :
    s11 m x q d = 0 := by
  cases m with
  | zero => rfl
  | succ m => have : ¬ q < len x := by rw [lt_len hx]; omega
              simp [s11, this]

theorem u64_lit (a : UInt8) (k : UInt8) : (a.toUInt64 == k.toUInt64) = true ↔ a = k := by rw [u8_beq]; simp

/-- s11 (when it does not reject) finds the end of the nested block comment -/
theorem s11_sound : ∀ (n : Nat) (x : List UInt8) (i d : UInt64), x.length < 2 ^ 32 → i.toNat ≤ x.length →
    d.toNat ≤ i.toNat → s11 n x i d ≠ 0 →
    (s11 n x i d).toNat ≤ x.length ∧ blockEnd d.toNat (x.drop i.toNat) = some (x.drop (s11 n x i d).toNat)
  | 0, x, i, d, hx, hi, hd, h => by simp [s11] at h
  | n + 1, x, i, d, hx, hi, hd, h => by
      have hlt : i < len x := by
        cases Decidable.em (i < len x) with
        | inl h' => exact h'
        | inr h' => simp only [s11, ite_eq_right h'] at h; exact absurd rfl h
      have hl : i.toNat < x.length := (lt_len hx).1 hlt
      have hi1 := inc_toNat hl hx
      have IH1 : s11 n x (i + 1) d ≠ 0 → (s11 n x (i + 1) d).toNat ≤ x.length ∧
          blockEnd d.toNat (x.drop (i.toNat + 1)) = some (x.drop (s11 n x (i + 1) d).toNat) := by
        intro h2; have := s11_sound n x (i + 1) d hx (by omega) (by omega) h2; rwa [hi1] at this
      have hs : s11 (n + 1) x i d = if rd x i == 45 then if rd x (i + 1) == 47 then if d == 0 then i + 2 else s11 n x (i + 2) (d - 1) else s11 n x (i + 1) d
          else if rd x i == 47 then if rd x (i + 1) == 45 then s11 n x (i + 2) (d + 1) else s11 n x (i + 1) d
          else s11 n x (i + 1) d := by simp only [s11, ite_eq_left hlt]
      rw [hs] at h ⊢
      rw [drop_cons hl]
      have hra : rd x i = (x.getD i.toNat 0).toUInt64 := rd_eq x i
      generalize x.getD i.toNat 0 = a at hra
      rw [hra] at h ⊢
      have l45 : (45 : UInt64) = (45 : UInt8).toUInt64 := rfl
      have l47 : (47 : UInt64) = (47 : UInt8).toUInt64 := rfl
      rcases hr : x.drop (i.toNat + 1) with _ | ⟨a', r'⟩
      · have hend : i.toNat + 1 = x.length := by
          have := congrArg List.length hr; simp at this; omega
        have hrd1 : rd x (i + 1) = 0 := by
          rw [rd_eq, hi1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ i.toNat + 1)]
        have hz := s11_end n x (i + 1) d hx (by omega)
        rw [hrd1] at h; simp [hz] at h
      have hl1 : i.toNat + 1 < x.length := by
        have := congrArg List.length hr; simp at this; omega
      have hi2 : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
      have hd2 : drop_cons hl1 = drop_cons hl1 := rfl
      have hr2 := drop_cons hl1
      rw [hr] at hr2
      simp only [List.cons.injEq] at hr2
      obtain ⟨ea', er'⟩ := hr2
      have hrb : rd x (i + 1) = a'.toUInt64 := by rw [rd_eq, hi1, ea']
      have er2 : x.drop (i.toNat + 2) = r' := by rw [show i.toNat + 2 = i.toNat + 1 + 1 by omega]; exact er'.symm
      rw [hrb] at h ⊢
      have IH2 : ∀ d' : UInt64, d'.toNat ≤ i.toNat + 2 → s11 n x (i + 2) d' ≠ 0 → (s11 n x (i + 2) d').toNat ≤ x.length ∧
          blockEnd d'.toNat r' = some (x.drop (s11 n x (i + 2) d').toNat) := by
        intro d' h1 h2; have := s11_sound n x (i + 2) d' hx (by omega) (by omega) h2; rwa [hi2, er2] at this
      rw [l45, l47] at h ⊢
      simp only [blockEnd]
      by_cases c45 : a = 45
      · subst c45
        by_cases c47 : a' = 47
        · subst c47
          simp only [u64_lit, ite_true, and_self] at h ⊢
          by_cases d0 : d = 0
          · subst d0; simp [hi2, er2]; omega
          · have d0' : d.toNat ≠ 0 := fun e => d0 (UInt64.toNat.inj (by simpa using e))
            rw [ite_eq_right d0'] at ⊢; simp only [beq_iff_eq, ite_false, d0] at h ⊢
            have hsub : (d - 1).toNat = d.toNat - 1 := by
              rw [UInt64.toNat_sub_of_le]; · simp
              · rw [UInt64.le_iff_toNat_le]; simp; omega
            have := IH2 (d - 1) (by omega) h; rwa [hsub] at this
        · have : ¬ (a'.toUInt64 == (47 : UInt8).toUInt64) = true := by rw [u64_lit]; exact c47
          simp only [u64_lit, ite_true, true_and, this, ite_false, c47] at h ⊢
          have := IH1 h; rw [hr] at this; simpa using this
      · have n45 : ¬ (a.toUInt64 == (45 : UInt8).toUInt64) = true := by rw [u64_lit]; exact c45
        simp only [n45, ite_false, c45, false_and] at h ⊢
        by_cases c47 : a = 47
        · subst c47
          by_cases c45' : a' = 45
          · subst c45'
            simp only [u64_lit, ite_true, and_self] at h ⊢
            have := IH2 (d + 1) (by rw [UInt64.toNat_add]; simp; omega) h
            have hadd : (d + 1).toNat = d.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
            rwa [hadd] at this
          · have : ¬ (a'.toUInt64 == (45 : UInt8).toUInt64) = true := by rw [u64_lit]; exact c45'
            simp only [u64_lit, ite_true, this, ite_false, c45', and_false] at h ⊢
            have := IH1 h; rw [hr] at this; simpa using this
        · have n47 : ¬ (a.toUInt64 == (47 : UInt8).toUInt64) = true := by rw [u64_lit]; exact c47
          simp only [n47, ite_false, c47, false_and] at h ⊢
          have := IH1 h; rw [hr] at this; simpa using this

/-! ### trivia checks (s13: a skipped line; s14: an attribute; s15: Lean's whitespace after a doc opener) -/

theorem rd_at (x : List UInt8) (i k : UInt64) (hx : x.length < 2 ^ 32) (hi : i.toNat ≤ x.length) (hk : k.toNat < 16) :
    rd x (i + k) = ((x.drop i.toNat).getD k.toNat 0).toUInt64 := by
  rw [rd_eq]
  have : (i + k).toNat = i.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  rw [this]; simp [List.getD_eq_getElem?_getD]

theorem rd_at0 (x : List UInt8) (i : UInt64) : rd x i = ((x.drop i.toNat).getD 0 0).toUInt64 := by
  rw [rd_eq]; simp [List.getD_eq_getElem?_getD]

theorem blockEnd_le : ∀ (d : Nat) (l t : List UInt8), blockEnd d l = some t → t.length ≤ l.length
  | _, [], _, h => by simp [blockEnd] at h
  | _, [_], _, h => by simp [blockEnd] at h
  | d, c :: c' :: r, t, h => by
    simp only [blockEnd] at h
    split at h
    · split at h
      · cases h; simp; omega
      · have := blockEnd_le _ r t h; simp; omega
    · split at h
      · have := blockEnd_le _ r t h; simp; omega
      · have := blockEnd_le _ (c' :: r) t h; simp at this ⊢; omega

theorem lt_or_end (x : List UInt8) (i : UInt64) (hx : x.length < 2 ^ 32) (hi : i.toNat ≤ x.length) :
    (i < len x ∧ i.toNat < x.length) ∨ (¬ i < len x ∧ x.drop i.toNat = []) := by
  by_cases h : i.toNat < x.length
  · exact .inl ⟨(lt_len hx).2 h, h⟩
  · exact .inr ⟨fun h' => h ((lt_len hx).1 h'), by simp; omega⟩

/-! ### scope lines (s13 spaces, s21 small letters, s20 the name's form, s22 the line) and module docs (s24, s25) -/

theorem s13_eq : ∀ (n : Nat) (x : List UInt8) (p : UInt64), x.length < 2 ^ 32 → p.toNat ≤ x.length →
    x.length - p.toNat ≤ n →
    (s13 n x p).toNat = p.toNat + ((x.drop p.toNat).takeWhile (· == 32)).length
  | 0, x, p, hx, hp, hn => by
      have : p.toNat = x.length := by omega
      simp [s13, this]
  | n + 1, x, p, hx, hp, hn => by
      simp only [s13]
      by_cases hl : p.toNat < x.length
      · have hlt : p < len x := (lt_len hx).2 hl
        rw [drop_cons hl, ite_eq_left hlt, rd_eq]
        have l32 : (32 : UInt64) = (32 : UInt8).toUInt64 := rfl
        rw [l32, u8_beq]
        generalize x.getD p.toNat 0 = a
        by_cases ha : (a == 32) = true
        · have hp1 : (p + 1).toNat = p.toNat + 1 := inc_toNat hl hx
          have := s13_eq n x (p + 1) hx (by omega) (by omega)
          rw [hp1] at this
          rw [ite_eq_left ha, this]
          simp at ha; simp [ha]; omega
        · rw [ite_eq_right ha]; simp at ha; simp [ha]
      · have : p.toNat = x.length := by omega
        have : ¬ p < len x := by rw [lt_len hx]; omega
        simp [*]

theorem s13_drop (x : List UInt8) (p : UInt64) (hx : x.length < 2 ^ 32) (hp : p.toNat ≤ x.length) :
    p.toNat ≤ (s13 (len' x) x p).toNat ∧ (s13 (len' x) x p).toNat ≤ x.length ∧
    x.drop (s13 (len' x) x p).toNat = (x.drop p.toNat).dropWhile (· == 32) := by
  have he := s13_eq (len' x) x p hx hp (by unfold len'; omega)
  have htw : ((x.drop p.toNat).takeWhile (· == 32)).length ≤ (x.drop p.toNat).length :=
    (List.takeWhile_prefix _).length_le
  refine ⟨by omega, by simp at htw; omega, ?_⟩
  rw [he, dropWhile_eq_drop, List.drop_drop]

theorem low_eq (b : UInt8) : (96 < b.toUInt64 ∧ b.toUInt64 < 123) ↔ (97 ≤ b && b ≤ 122) = true := by
  have : ∀ v : BitVec 8, (96 < (UInt8.ofBitVec v).toUInt64 ∧ (UInt8.ofBitVec v).toUInt64 < 123) ↔
      (97 ≤ UInt8.ofBitVec v && UInt8.ofBitVec v ≤ 122) = true := by decide
  exact this b.toBitVec

theorem cap_eq (b : UInt8) : (64 < b.toUInt64 ∧ b.toUInt64 < 91) → (65 ≤ b && b ≤ 90) = true := by
  have : ∀ v : BitVec 8, (64 < (UInt8.ofBitVec v).toUInt64 ∧ (UInt8.ofBitVec v).toUInt64 < 91) →
      (65 ≤ UInt8.ofBitVec v && UInt8.ofBitVec v ≤ 90) = true := by decide
  exact this b.toBitVec

theorem s21_eq : ∀ (n : Nat) (x : List UInt8) (p : UInt64), x.length < 2 ^ 32 → p.toNat ≤ x.length →
    x.length - p.toNat ≤ n →
    (s21 n x p).toNat = p.toNat + ((x.drop p.toNat).takeWhile fun b => 97 ≤ b && b ≤ 122).length
  | 0, x, p, hx, hp, hn => by
      have : p.toNat = x.length := by omega
      simp [s21, this]
  | n + 1, x, p, hx, hp, hn => by
      simp only [s21]
      by_cases hl : p.toNat < x.length
      · have hlt : p < len x := (lt_len hx).2 hl
        rw [drop_cons hl, ite_eq_left hlt, rd_eq]
        have hp1 : (p + 1).toNat = p.toNat + 1 := inc_toNat hl hx
        have IH := s21_eq n x (p + 1) hx (by omega) (by omega)
        rw [hp1] at IH
        generalize x.getD p.toNat 0 = a
        by_cases ha : (97 ≤ a && a ≤ 122) = true
        · obtain ⟨h1, h2⟩ := (low_eq a).2 ha
          rw [ite_eq_left h1, ite_eq_left h2, IH]; simp only [List.takeWhile_cons, ha, ite_true, List.length_cons]; omega
        · have hn : ¬ (96 < a.toUInt64 ∧ a.toUInt64 < 123) := fun e => ha ((low_eq a).1 e)
          have : (List.takeWhile (fun b => 97 ≤ b && b ≤ 122) (a :: x.drop (p.toNat + 1))).length = 0 := by
            simp only [List.takeWhile_cons, ha, Bool.false_eq_true, ite_false, List.length_nil]
          rw [this]
          by_cases h1 : 96 < a.toUInt64
          · rw [ite_eq_left h1, ite_eq_right (fun h2 => hn ⟨h1, h2⟩)]; simp
          · rw [ite_eq_right h1]; simp
      · have : p.toNat = x.length := by omega
        have : ¬ p < len x := by rw [lt_len hx]; omega
        simp [*]

theorem takeWhile_take_lt {p : UInt8 → Bool} : ∀ (l : List UInt8) (m : Nat), (l.takeWhile p).length < m →
    (l.take m).takeWhile p = l.takeWhile p
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | a :: l, m + 1, h => by
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ite_true, List.length_cons] at h ⊢
      simp only [List.take_succ_cons, List.takeWhile_cons, ha, ite_true]
      rw [takeWhile_take_lt l m (by omega)]
    · simp [ha]

theorem g8 (a : UInt8) (n : Nat) (hn : n < 256) (e : (a.toUInt64 == (no_index (OfNat.ofNat n : UInt64))) = true) :
    a = (no_index (OfNat.ofNat n : UInt8)) := (tu2 a n hn).1 (by simpa using e)

set_option maxHeartbeats 2000000 in
/-- s20 (when it accepts) checks a scope name's form -/
theorem s20_sound (x : List UInt8) (a b : UInt64) (hx : x.length < 2 ^ 32) (hab : a.toNat < b.toNat)
    (hb : b.toNat ≤ x.length) (h : s20 x a b = 1) : nsName ((x.drop a.toNat).take (b.toNat - a.toNat)) = true := by
  obtain ⟨c, r, hcr⟩ : ∃ c r, x.drop a.toNat = c :: r := ⟨_, _, drop_cons (by omega)⟩
  have ha1 : (a + 1).toNat = a.toNat + 1 := inc_toNat (n := x.length) (by omega) hx
  have hr : x.drop (a.toNat + 1) = r := by rw [← List.tail_drop, hcr]; rfl
  have hrl : r.length = x.length - a.toNat - 1 := by have := congrArg List.length hcr; simp at this; omega
  have hj := s21_eq (len' x) x (a + 1) hx (by omega) (by unfold len'; omega)
  rw [ha1, hr] at hj
  unfold s20 at h
  simp only at h
  generalize hJ : s21 (len' x) x (a + 1) = j at h hj
  have hc0 : rd x a = c.toUInt64 := by rw [rd_at0, hcr]; rfl
  rw [hc0] at h
  have hm : b.toNat - a.toNat = (b.toNat - a.toNat - 1) + 1 := by omega
  rw [hcr, hm, List.take_succ_cons]
  split at h <;> try (cases h)
  rename_i c1; split at h <;> try (cases h)
  rename_i c2; split at h <;> try (cases h)
  rename_i c3; split at h <;> try (cases h)
  rename_i c4
  have hjb : j.toNat < b.toNat := UInt64.lt_iff_toNat_lt.1 c3
  obtain ⟨A, hA⟩ : ∃ A, A = r.takeWhile fun b => 97 ≤ b && b ≤ 122 := ⟨_, rfl⟩
  rw [← hA] at hj
  have hAt : (r.take (b.toNat - a.toNat - 1)).takeWhile (fun b => 97 ≤ b && b ≤ 122) = A := by
    rw [hA]; exact takeWhile_take_lt r _ (by rw [← hA]; omega)
  have hDt : (r.take (b.toNat - a.toNat - 1)).dropWhile (fun b => 97 ≤ b && b ≤ 122) =
      (x.drop j.toNat).take (b.toNat - j.toNat) := by
    rw [dropWhile_eq_drop, hAt, List.drop_take, ← hr, List.drop_drop]
    rw [hj, show b.toNat - (a.toNat + 1 + A.length) = b.toNat - a.toNat - 1 - A.length by omega]
  have hs2 := s2_eq (len' x) x j b hx hb (by omega) (by unfold len'; omega)
  rw [hs2] at c4
  have hall : ((x.drop j.toNat).take (b.toNat - j.toNat)).all isD = true := by
    exact Decidable.byContradiction fun hn => by simp [hn] at c4
  have hne : (x.drop j.toNat).take (b.toNat - j.toNat) ≠ [] := by
    intro e; have := congrArg List.length e; simp at this; omega
  have hcap := cap_eq c ⟨c1, c2⟩
  simp only [nsName, hAt, hDt]
  simp only [Bool.and_eq_true, hcap, true_and, bne_iff_ne, ne_eq, hne, not_false_eq_true, hall, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  have hAl : A.length = j.toNat - a.toNat - 1 := by omega
  have rdA : ∀ k, k < A.length → rd x (a + 1 + k.toUInt64) = (A.getD k 0).toUInt64 := fun k hk => by
    have hk' : (a + 1 + k.toUInt64).toNat = a.toNat + 1 + k := by
      simp [UInt64.toNat_add]; omega
    rw [rd_eq, hk']
    have : A.getD k 0 = r.getD k 0 := by
      have hp : A <+: r := by rw [hA]; exact List.takeWhile_prefix _
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hp.length_le), hp.getElem hk]
    rw [this, ← hr]; simp [List.getD_eq_getElem?_getD]
  constructor
  · intro e
    have hl3 : A.length = 2 := by have := congrArg List.length e; simp at this; omega
    have hj3 : j = a + 3 := by apply UInt64.toNat.inj; simp [UInt64.toNat_add]; omega
    have e0 : c = 73 := by simp at e; exact e.1
    have e1 : A.getD 0 0 = 110 := by simp at e; rw [e.2]; rfl
    have e2 : A.getD 1 0 = 116 := by simp at e; rw [e.2]; rfl
    have r1 := rdA 0 (by omega); have r2 := rdA 1 (by omega)
    simp at r1 r2
    rw [show (a + 1 + 1 : UInt64) = a + 2 by ac_rfl] at r2
    simp only [List.getD_eq_getElem?_getD] at e1 e2
    simp [hj3, e0, r1, r2] at h; rw [e1, e2] at h; exact h rfl rfl
  · intro e
    have hl5 : A.length = 4 := by have := congrArg List.length e; simp at this; omega
    have hj3 : ¬ j = a + 3 := fun h3 => by rw [h3] at hjb hAl; simp [UInt64.toNat_add] at hAl; omega
    have hj5 : j = a + 5 := by apply UInt64.toNat.inj; simp [UInt64.toNat_add]; omega
    have e0 : c = 70 := by simp at e; exact e.1
    simp at e
    have r1 := rdA 0 (by omega); have r2 := rdA 1 (by omega); have r3 := rdA 2 (by omega); have r4 := rdA 3 (by omega)
    simp at r1 r2 r3 r4
    rw [show (a + 1 + 1 : UInt64) = a + 2 by ac_rfl] at r2
    rw [show (a + 1 + 2 : UInt64) = a + 3 by ac_rfl] at r3
    rw [show (a + 1 + 3 : UInt64) = a + 4 by ac_rfl] at r4
    simp [hj5, e0, r1, r2, r3, r4, e.2] at h

theorem s12_ge (x : List UInt8) (p : UInt64) (b : UInt8) (hx : x.length < 2 ^ 32) (hp : p.toNat ≤ x.length) :
    p.toNat ≤ (s12 (len' x) x p b.toUInt64).toNat := by
  have := s12_eq (len' x) x p b hx hp (by unfold len'; omega); omega

theorem head1 (r : List UInt8) (b : UInt8) (hb : b ≠ 0) : (r.tail.head? = some b) ↔ (r.getD 1 0 = b) := by
  cases r with
  | nil => simp; exact fun e => hb e.symm
  | cons a r => rw [List.tail_cons, head_getD r b hb]; simp

/-- s15 (when it does not reject) skips Lean's whitespace after a doc opener -/
theorem s15_sound : ∀ (n : Nat) (x : List UInt8) (i : UInt64), x.length < 2 ^ 32 → i.toNat ≤ x.length →
    s15 n x i ≠ 0 → (s15 n x i).toNat ≤ x.length ∧
      ∀ F, x.length - i.toNat < F → docWs F (x.drop i.toNat) = some (x.drop (s15 n x i).toNat)
  | 0, x, i, hx, hi, h => by simp [s15] at h
  | n + 1, x, i, hx, hi, h => by
    rcases lt_or_end x i hx hi with ⟨hlt, hl⟩ | ⟨hlt, he⟩
    · have IH : ∀ j : UInt64, i.toNat < j.toNat → j.toNat ≤ x.length → s15 n x j ≠ 0 →
          (s15 n x j).toNat ≤ x.length ∧
          ∀ f, x.length - i.toNat ≤ f → docWs f (x.drop j.toNat) = some (x.drop (s15 n x j).toNat) := by
        intro j h1 h2 h3
        obtain ⟨a, b⟩ := s15_sound n x j hx h2 h3
        exact ⟨a, fun f hf => b f (by omega)⟩
      have hi1 := inc_toNat hl hx
      have hd := drop_cons hl
      have e1 : rd x (i + 1) = ((x.drop (i.toNat + 1)).getD 0 0).toUInt64 := by
        rw [rd_at x i 1 hx hi (by decide), hd]; simp
      have e2 : rd x (i + 2) = ((x.drop (i.toNat + 1)).getD 1 0).toUInt64 := by
        rw [rd_at x i 2 hx hi (by decide), hd]; simp
      have e0 : rd x i = (x.getD i.toNat 0).toUInt64 := rd_eq x i
      have hb := IH (i + 1) (by omega) (by omega)
      rw [hi1] at hb
      -- the line comment: from the newline on
      have hlc : ∀ (hne : s15 n x (s12 (len' x) x (i + 1) 10) ≠ 0),
          (s15 n x (s12 (len' x) x (i + 1) 10)).toNat ≤ x.length ∧ ∀ f, x.length - i.toNat ≤ f →
          docWs f ((x.drop (i.toNat + 1)).dropWhile (· != 10)) = some (x.drop (s15 n x (s12 (len' x) x (i + 1) 10)).toNat) := by
        intro hne
        have l10 : (10 : UInt64) = (10 : UInt8).toUInt64 := rfl
        rw [l10] at hne ⊢
        obtain ⟨q1, q2⟩ := s12_drop x (i + 1) 10 hx (by omega)
        have q3 := s12_ge x (i + 1) 10 hx (by omega)
        rw [hi1] at q2 q3
        rw [← q2]; exact IH _ (by omega) q1 hne
      -- the plain block comment: from its end on
      have hbc : ∀ (hne : s11 (len' x) x (i + 3) 0 ≠ 0) (hne2 : s15 n x (s11 (len' x) x (i + 3) 0) ≠ 0),
          (s15 n x (s11 (len' x) x (i + 3) 0)).toNat ≤ x.length ∧ ∀ f, x.length - i.toNat ≤ f →
          (blockEnd 0 (x.drop (i.toNat + 1)).tail.tail).bind (docWs f) = some (x.drop (s15 n x (s11 (len' x) x (i + 3) 0)).toNat) := by
        intro hne hne2
        have hl1 : i.toNat + 3 ≤ x.length ∨ x.length < i.toNat + 3 := by omega
        rcases hl1 with hl1 | hl1
        · have hi2 : (i + 3).toNat = i.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
          obtain ⟨q1, q2⟩ := s11_sound _ x (i + 3) 0 hx (by omega) (by simp) hne
          rw [hi2, show (0 : UInt64).toNat = 0 from rfl] at q2
          have q3 := blockEnd_le _ _ _ q2
          simp at q3
          have ht : (x.drop (i.toNat + 1)).tail.tail = x.drop (i.toNat + 3) := by rw [List.tail_drop, List.tail_drop]
          rw [ht, q2]
          exact IH _ (by omega) q1 hne2
        · have hn : ¬ (i + 3 < len x) := by rw [lt_len hx, UInt64.toNat_add]; simp; omega
          exact absurd (by generalize len' x = m; cases m <;> simp [s11, hn]) hne
      simp only [s15, ite_eq_left hlt] at h ⊢
      simp only [e1, e2] at h ⊢
      simp only [e0] at h ⊢
      rw [hd]
      generalize hr : x.drop (i.toNat + 1) = r at h hb hlc hbc hd ⊢
      generalize x.getD i.toNat 0 = a at h hd ⊢
      have l10 : (10 : UInt64) = (10 : UInt8).toUInt64 := rfl
      have l13 : (13 : UInt64) = (13 : UInt8).toUInt64 := rfl
      have l9 : (9 : UInt64) = (9 : UInt8).toUInt64 := rfl
      have l32 : (32 : UInt64) = (32 : UInt8).toUInt64 := rfl
      have l33 : (33 : UInt64) = (33 : UInt8).toUInt64 := rfl
      have l45 : (45 : UInt64) = (45 : UInt8).toUInt64 := rfl
      have l47 : (47 : UInt64) = (47 : UInt8).toUInt64 := rfl
      rw [l10, l13, l9, l32, l33, l45, l47] at h ⊢
      simp only [u64_lit] at h ⊢
      have r10 := head_getD r 10 (by decide)
      have r45 := head_getD r 45 (by decide)
      have t45 := head1 r 45 (by decide)
      have t33 := head1 r 33 (by decide)
      have dz : ∀ f, x.length - i.toNat < f → ∃ g, f = g + 1 ∧ x.length - i.toNat ≤ g := fun f hf =>
        ⟨f - 1, by omega, by omega⟩
      by_cases c32 : a = 32
      · subst c32; simp (config := {decide := true}) only [ite_true] at h ⊢
        obtain ⟨b1, b2⟩ := hb h
        refine ⟨b1, fun f hf => ?_⟩
        obtain ⟨g, rfl, hg⟩ := dz f hf
        simp only [docWs]; rw [ite_eq_left (by simp)]; exact b2 g (by omega)
      by_cases c10 : a = 10
      · subst c10; simp (config := {decide := true}) only [ite_true, ite_false] at h ⊢
        obtain ⟨b1, b2⟩ := hb h
        refine ⟨b1, fun f hf => ?_⟩
        obtain ⟨g, rfl, hg⟩ := dz f hf
        simp only [docWs]; rw [ite_eq_left (by simp)]; exact b2 g (by omega)
      by_cases c13 : a = 13
      · subst c13; simp (config := {decide := true}) only [ite_true, ite_false] at h ⊢
        by_cases d10 : r.getD 0 0 = 10
        · simp only [d10, ite_true] at h ⊢
          obtain ⟨b1, b2⟩ := hb h
          refine ⟨b1, fun f hf => ?_⟩
          obtain ⟨g, rfl, hg⟩ := dz f hf
          simp only [docWs]; rw [ite_eq_left (by simp [r10.2 d10])]; exact b2 g (by omega)
        · simp only [d10, ite_false] at h ⊢; exact absurd rfl h
      by_cases c9 : a = 9
      · subst c9; simp (config := {decide := true}) only [ite_true, ite_false] at h
      by_cases c45 : a = 45
      · subst c45; simp (config := {decide := true}) only [ite_true, ite_false] at h ⊢
        by_cases d45 : r.getD 0 0 = 45
        · simp only [d45, ite_true] at h ⊢
          obtain ⟨b1, b2⟩ := hlc h
          refine ⟨b1, fun f hf => ?_⟩
          obtain ⟨g, rfl, hg⟩ := dz f hf
          simp only [docWs]; rw [ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_left (by simp (config := {decide := true}) [r45.2 d45])]; exact b2 g (by omega)
        · simp only [d45, ite_false] at h ⊢
          refine ⟨by omega, fun f hf => ?_⟩
          obtain ⟨g, rfl, hg⟩ := dz f hf
          simp only [docWs]
          rw [ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (fun e => d45 (r45.1 e.2)), ite_eq_right (by simp (config := {decide := true})), hd]
      by_cases c47 : a = 47
      · subst c47; simp (config := {decide := true}) only [ite_true, ite_false] at h ⊢
        by_cases d45 : r.getD 0 0 = 45
        · simp only [d45, ite_true] at h ⊢
          by_cases e45 : r.getD 1 0 = 45
          · simp only [e45, ite_true] at h ⊢
            refine ⟨by omega, fun f hf => ?_⟩
            obtain ⟨g, rfl, hg⟩ := dz f hf
            simp only [docWs]
            rw [ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (fun e => e.2.2.1 (t45.2 e45)), hd]
          by_cases e33 : r.getD 1 0 = 33
          · simp only [e33, ite_true, ite_self] at h ⊢
            refine ⟨by omega, fun f hf => ?_⟩
            obtain ⟨g, rfl, hg⟩ := dz f hf
            simp only [docWs]
            rw [ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (fun e => e.2.2.2 (t33.2 e33)), hd]
          simp only [e45, e33, ite_false] at h ⊢
          by_cases z : s11 (len' x) x (i + 3) 0 = 0
          · simp [z] at h
          simp only [beq_iff_eq, z, ite_false] at h ⊢
          obtain ⟨b1, b2⟩ := hbc z h
          refine ⟨b1, fun f hf => ?_⟩
          obtain ⟨g, rfl, hg⟩ := dz f hf
          simp only [docWs]
          rw [ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})),
            ite_eq_left (by simp (config := {decide := true}) only [true_and, r45.2 d45]
                            exact ⟨fun e => e45 (t45.1 e), fun e => e33 (t33.1 e)⟩)]
          exact b2 g (by omega)
        · simp only [d45, ite_false] at h ⊢
          refine ⟨by omega, fun f hf => ?_⟩
          obtain ⟨g, rfl, hg⟩ := dz f hf
          simp only [docWs]
          rw [ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (by simp (config := {decide := true})), ite_eq_right (fun e => d45 (r45.1 e.2.1)), hd]
      simp only [c32, c10, c13, c9, c45, c47, ite_false] at h ⊢
      refine ⟨by omega, fun f hf => ?_⟩
      obtain ⟨g, rfl, hg⟩ := dz f hf
      simp only [docWs]
      rw [ite_eq_right (by simp [c32, c10, c13]), ite_eq_right (by simp [c9, c13]), ite_eq_right (by simp [c45]), ite_eq_right (by simp [c47]), hd]
    · simp only [s15, ite_eq_right hlt]
      refine ⟨hi, fun f hf => ?_⟩
      rw [he]; cases f with
      | zero => omega
      | succ g => simp [docWs]

theorem getD_drop (x : List UInt8) (j k : Nat) : (x.drop j).getD k 0 = x.getD (j + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- the name s14 is reading: the bytes from `ws` (0: none) up to `i`, reversed (as `attrEnd` keeps it) -/
def nameAt (x : List UInt8) (ws i : UInt64) : List UInt8 :=
  if ws = 0 then [] else ((x.drop ws.toNat).take (i.toNat - ws.toNat)).reverse

theorem take_succ_rev (l : List UInt8) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).reverse = l.getD k 0 :: (l.take k).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- s14 (when it does not reject) ends an attribute, as Lean's attribute grammar -/
theorem s14_sound : ∀ (n : Nat) (x : List UInt8) (i ws d : UInt64), x.length < 2 ^ 32 → i.toNat ≤ x.length →
    0 < i.toNat → ws.toNat ≤ i.toNat → (d = 0 ∨ d = 1) → s14 n x i ws d ≠ 0 →
    (s14 n x i ws d).toNat ≤ x.length ∧
      attrEnd (x.drop i.toNat) (nameAt x ws i) (d == 1) = some (x.drop (s14 n x i ws d).toNat)
  | 0, x, i, ws, d, hx, hi, hi0, hws, hd, h => by simp [s14] at h
  | n + 1, x, i, ws, d, hx, hi, hi0, hws, hd, h => by
    rcases lt_or_end x i hx hi with ⟨hlt, hl⟩ | ⟨hlt, _⟩
    · have hi1 := inc_toNat hl hx
      have hdc := drop_cons hl
      generalize hv : s14 (n + 1) x i ws d = v at h ⊢
      simp only [s14, ite_eq_left hlt, rd_eq] at hv
      rw [hdc]
      simp only [attrEnd]
      obtain ⟨a, ha⟩ : ∃ a, x.getD i.toNat 0 = a := ⟨_, rfl⟩
      simp only [ha] at hv ⊢
      have IH := fun ws' d' h1 h2 h3 => s14_sound n x (i + 1) ws' d' hx (by omega) (by omega) h1 h2 h3
      rw [hi1] at IH
      by_cases cw : isW a = true
      · rw [s0_eq, ite_eq_left cw] at hv
        simp only [ite_eq_left cw, beq_self_eq_true, ite_true] at hv ⊢
        rcases hd with rfl | rfl
        · simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false] at hv ⊢
          subst hv
          have hws' : (if ws == 0 then i else ws).toNat ≤ i.toNat + 1 := by split <;> omega
          obtain ⟨a1, a2⟩ := IH _ 0 hws' (.inl rfl) h
          refine ⟨a1, ?_⟩
          have hname : nameAt x (if ws == 0 then i else ws) (i + 1) = a :: nameAt x ws i := by
            subst ha
            by_cases w0 : ws = 0
            · subst w0
              have hi0' : i ≠ 0 := fun e => by subst e; simp at hi0
              simp [nameAt, hi0', hi1, List.take_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
            · have hw0 : (ws == 0) = false := by simpa using w0
              simp only [nameAt, hw0, ite_false, w0, Bool.false_eq_true, ite_false, hi1]
              rw [show i.toNat + 1 - ws.toNat = (i.toNat - ws.toNat) + 1 by omega]
              rw [take_succ_rev _ _ (by simp; omega), getD_drop, show ws.toNat + (i.toNat - ws.toNat) = i.toNat by omega]
          rw [hname] at a2; simpa using a2
        · subst hv; simp at h
      · rw [s0_eq, ite_eq_right cw] at hv
        simp only [ite_eq_right cw, Bool.false_eq_true, ite_false, show ((0 : UInt64) == 1) = false from rfl] at hv ⊢
        have hs16 : ws ≠ 0 → s16 x ws i = 1 → attrNames.contains (nameAt x ws i).reverse = true := fun w0 e => by
          rw [s16_eq x ws i hx hi hws] at e
          simp only [nameAt, w0, ite_false, List.reverse_reverse]
          split at e
          · assumption
          · cases e
        generalize hd2 : (if ws == 0 then d else if s16 x ws i == 1 then 1 else 2) = d2 at hv
        by_cases d2' : d2 = 2
        · subst d2'; subst hv; simp at h
        have hspec : (d2 = 0 ∨ d2 = 1) ∧ ¬ (nameAt x ws i ≠ [] ∧ attrNames.contains (nameAt x ws i).reverse = false) ∧
            ((d == 1) || decide (nameAt x ws i ≠ [])) = (d2 == 1) := by
          subst hd2
          by_cases w0 : ws = 0
          · subst w0; simp [nameAt]; rcases hd with rfl | rfl <;> simp
          · have hw0 : (ws == 0) = false := by simpa using w0
            simp only [hw0, Bool.false_eq_true, ite_false] at d2' ⊢
            by_cases e1 : s16 x ws i = 1
            · have hc := hs16 w0 e1
              have hne : nameAt x ws i ≠ [] := fun e => by rw [e] at hc; simp [attrNames] at hc
              simp [e1, hne] <;> simpa using hc
            · simp [e1] at d2'
        obtain ⟨h01, h2, h3⟩ := hspec
        rw [ite_eq_right (by simpa using h2)]
        simp only [h3, show (d2 == 2) = false from by simpa using d2', Bool.false_eq_true, ite_false] at hv ⊢
        have l32 : (32 : UInt64) = (32 : UInt8).toUInt64 := rfl
        have l44 : (44 : UInt64) = (44 : UInt8).toUInt64 := rfl
        have l93 : (93 : UInt64) = (93 : UInt8).toUInt64 := rfl
        rw [l32, l44, l93] at hv
        simp only [u64_lit] at hv
        have nil0 : nameAt x 0 (i + 1) = [] := by simp [nameAt]
        by_cases c32 : a = 32
        · subst c32; simp only [beq_self_eq_true, ite_true] at hv ⊢
          subst hv
          obtain ⟨a1, a2⟩ := IH 0 d2 (by simp) h01 h
          rw [nil0] at a2; exact ⟨a1, a2⟩
        have b32 : (a == 32) = false := by simpa using c32
        simp only [c32, b32, ite_false, Bool.false_eq_true] at hv ⊢
        by_cases c44 : a = 44
        · subst c44; simp only [beq_self_eq_true, ite_true] at hv ⊢
          rcases h01 with rfl | rfl
          · subst hv; simp at h
          · simp only [beq_self_eq_true, ite_true] at hv ⊢
            subst hv
            obtain ⟨a1, a2⟩ := IH 0 0 (by simp) (.inl rfl) h
            rw [nil0] at a2; exact ⟨a1, by simpa using a2⟩
        have b44 : (a == 44) = false := by simpa using c44
        simp only [c44, b44, ite_false, Bool.false_eq_true] at hv ⊢
        by_cases c93 : a = 93
        · subst c93; simp only [beq_self_eq_true, ite_true] at hv ⊢
          rcases h01 with rfl | rfl
          · subst hv; simp at h
          · simp only [beq_self_eq_true, ite_true] at hv ⊢
            subst hv; exact ⟨by omega, by rw [hi1]⟩
        have b93 : (a == 93) = false := by simpa using c93
        simp only [c93, ite_false] at hv
        subst hv; simp at h
    · simp [s14, hlt] at h

theorem pre_of : ∀ (w l : List UInt8), (∀ b ∈ w, b ≠ 0) → (∀ k < w.length, l.getD k 0 = w.getD k 0) →
    w.isPrefixOf l = true
  | [], _, _, _ => by simp [List.isPrefixOf]
  | b :: w, l, hw, h => by
    have h0 := h 0 (by simp); simp at h0
    cases l with
    | nil => simp at h0; exact absurd h0.symm (hw b (by simp))
    | cons a l =>
      simp at h0; subst h0
      simp only [List.isPrefixOf, beq_self_eq_true, Bool.true_and]
      exact pre_of w l (fun c hc => hw c (by simp [hc])) (fun k hk => by have := h (k + 1) (by simp; omega); simpa using this)

theorem headW (l : List UInt8) (k : Nat) : ((l.drop k).head?.map isW).getD false = isW (l.getD k 0) := by
  rw [List.head?_drop]; simp only [List.getD_eq_getElem?_getD]
  cases l[k]? <;> simp [isW]

theorem dw_head : ∀ l : List UInt8, ((l.dropWhile isW).head?.map isW).getD false = false
  | [] => rfl
  | a :: l => by
    by_cases ha : isW a = true
    · rw [List.dropWhile_cons_of_pos ha]; exact dw_head l
    · rw [List.dropWhile_cons_of_neg ha]; simp [ha]

theorem startsWord_tw (l : List UInt8) : startsWord (l.takeWhile isW) l = true := by
  simp only [startsWord, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨List.isPrefixOf_iff_prefix.2 (List.takeWhile_prefix _), ?_⟩
  rw [← dw_eq]; simpa using dw_head l

theorem kwX_92 : ∀ e ∈ kwX, e.2 = 92 → e.1 = NS := by decide
theorem kwX_97 : ∀ e ∈ kwX, e.2 = 97 → e.1 = END := by decide
theorem kwX_98 : ∀ e ∈ kwX, e.2 = 98 → e.1 = SEC := by decide
theorem kwX_107 : ∀ e ∈ kwX, e.2 = 107 → e.1 = INDU := by decide
theorem kwX_87 : ∀ e ∈ kwX, e.2 = 105 → e.1 = STRUCT := by decide

/-- s45: the word at `j`, by its kind -/
theorem s45_sound (x : List UInt8) (j k : UInt64) (w : List UInt8) (hx : x.length < 2 ^ 32) (hj : j.toNat ≤ x.length)
    (hk : k ≠ 14) (hw : ∀ e ∈ kwX, e.2 = k → e.1 = w) (h : s45 x j = k) : startsWord w (x.drop j.toNat) = true := by
  have he := s1_eq (len' x) x j hx hj (by unfold len'; omega)
  have hl := tw_len (x.drop j.toNat)
  have hl2 : (x.drop j.toNat).length = x.length - j.toNat := by simp
  have hs3 := s3_eq x j (s1 (len' x) x j) hx (by omega) (by omega)
  rw [show (s1 (len' x) x j).toNat - j.toNat = ((x.drop j.toNat).takeWhile isW).length by omega, take_takeWhile] at hs3
  unfold s45 at h
  rw [hs3] at h
  rcases hl : kwX.lookup ((x.drop j.toNat).takeWhile isW) with _ | c
  · rw [hl] at h; simp at h; exact absurd h.symm hk
  · rw [hl] at h; simp at h; subst h
    obtain ⟨e, he, h1, h2⟩ := lookup_key _ _ _ hl
    rw [← hw e he h2, h1]; exact startsWord_tw _

/-- s25: `structure` or a scope word at `j` -/
theorem s25_sound (x : List UInt8) (j : UInt64) (hx : x.length < 2 ^ 32) (hj : j.toNat ≤ x.length) (h : s25 x j = 1) :
    (startsWord STRUCT (x.drop j.toNat) || startsWord INDU (x.drop j.toNat) || startsWord NS (x.drop j.toNat) || startsWord SEC (x.drop j.toNat) ||
      startsWord END (x.drop j.toNat)) = true := by
  unfold s25 at h; simp only at h
  split at h
  · rename_i e1; simp [s45_sound x j 105 STRUCT hx hj (by decide) kwX_87 (by simpa using e1)]
  split at h
  · rename_i e1; simp [s45_sound x j 107 INDU hx hj (by decide) kwX_107 (by simpa using e1)]
  unfold s23 at h
  split at h
  · rename_i e1; simp [s45_sound x j 92 NS hx hj (by decide) kwX_92 (by simpa using e1)]
  split at h
  · rename_i e1; simp [s45_sound x j 97 END hx hj (by decide) kwX_97 (by simpa using e1)]
  split at h
  · rename_i e1; simp [s45_sound x j 98 SEC hx hj (by decide) kwX_98 (by simpa using e1)]
  · cases h

theorem kwX_1 : ∀ e ∈ kwX, e.2 = 1 → e.1 = DEF := by decide
theorem kwX_93 : ∀ e ∈ kwX, e.2 = 93 → e.1 = PRIV := by decide

/-- s18: `def`, or `private` when `0 < k`, as a word at `j` -/
theorem s18_sound (x : List UInt8) (j k : UInt64) (hx : x.length < 2 ^ 32) (hj : j.toNat ≤ x.length) (h : s18 x j k = 1) :
    ((decide (1 ≤ k.toNat) && startsWord PRIV (x.drop j.toNat)) || startsWord DEF (x.drop j.toNat)) = true := by
  unfold s18 at h; simp only at h
  split at h
  · rename_i e; simp [s45_sound x j 1 DEF hx hj (by decide) kwX_1 (by simpa using e)]
  split at h
  · rename_i e
    split at h
    · rename_i hk
      have hk1 : 1 ≤ k.toNat := by rw [UInt64.lt_iff_toNat_lt] at hk; simp at hk; omega
      simp [s45_sound x j 93 PRIV hx hj (by decide) kwX_93 (by simpa using e), hk1]
    · cases h
  · cases h

/-- s17 (when it accepts) checks what follows a declaration modifier -/
theorem s17_sound (x : List UInt8) (i k : UInt64) (hx : x.length < 2 ^ 32) (hi : i.toNat ≤ x.length) (h : s17 x i k = 1) :
    declNext k.toNat (x.drop i.toNat) = true := by
  unfold s17 at h
  simp only at h
  split at h
  · cases h
  rename_i hj
  have hj' : s15 (len' x) x i ≠ 0 := by simpa using hj
  obtain ⟨q1, q2⟩ := s15_sound _ x i hx hi hj'
  have hd := q2 ((x.drop i.toNat).length + 1) (by simp <;> omega)
  simp only [declNext, hd]
  generalize hJ : s15 (len' x) x i = j at h q1 ⊢
  have hs : s18 x j k = 1 → ((k.toNat == 2 && ([64, 91].isPrefixOf (x.drop j.toNat) || startsWord STRUCT (x.drop j.toNat) || startsWord INDU (x.drop j.toNat))) ||
      (decide (1 ≤ k.toNat) && startsWord PRIV (x.drop j.toNat)) || startsWord DEF (x.drop j.toNat)) = true := fun e => by
    have := s18_sound x j k hx q1 e
    simp only [Bool.or_eq_true] at this ⊢
    rcases this with b | c
    · exact .inl (.inr b)
    · exact .inr c
  split at h
  · rename_i hk2
    have hk : k.toNat = 2 := by simp at hk2; subst hk2; rfl
    split at h
    · split at h
      · rename_i e0 e1
        rw [rd_at0] at e0; rw [rd_at x j 1 hx q1 (by decide)] at e1
        have g : ∀ (a : UInt8) (n : Nat), n < 256 → (a.toUInt64 == (no_index (OfNat.ofNat n : UInt64))) = true → a = (no_index (OfNat.ofNat n : UInt8)) :=
          fun a n hn e => (tu2 a n hn).1 (by simpa using e)
        have p : [64, 91].isPrefixOf (x.drop j.toNat) = true := pre_of _ _ (by decide) (fun m hm => by
          simp at hm; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · exact g _ _ (by decide) e0
          · exact g _ _ (by decide) e1)
        simp [hk, p]
      · exact hs h
    · split at h
      · rename_i e1
        simp [hk, s45_sound x j 105 STRUCT hx q1 (by decide) kwX_87 (by simpa using e1)]
      split at h
      · rename_i e1
        simp [hk, s45_sound x j 107 INDU hx q1 (by decide) kwX_107 (by simpa using e1)]
      · exact hs h
  · exact hs h

/-- s24 (when it accepts) checks what follows a module doc comment -/
theorem s24_sound (x : List UInt8) (i : UInt64) (hx : x.length < 2 ^ 32) (hi : i.toNat ≤ x.length) (h : s24 x i = 1) :
    cmdNext (x.drop i.toNat) = true := by
  unfold s24 at h
  simp only at h
  split at h
  · cases h
  rename_i hj
  have hj' : s15 (len' x) x i ≠ 0 := by simpa using hj
  obtain ⟨q1, q2⟩ := s15_sound _ x i hx hi hj'
  have hd := q2 ((x.drop i.toNat).length + 1) (by simp <;> omega)
  simp only [cmdNext, hd]
  generalize hJ : s15 (len' x) x i = j at h q1 ⊢
  split at h
  · rename_i hlt
    have hl : j.toNat < x.length := (lt_len hx).1 hlt
    split at h
    · split at h
      · rename_i e0 e1
        rw [rd_at0] at e0; rw [rd_at x j 1 hx q1 (by decide)] at e1
        have : [47, 45].isPrefixOf (x.drop j.toNat) = true := pre_of _ _ (by decide) (fun m hm => by
          simp at hm; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · exact g8 _ _ (by decide) e0
          · exact g8 _ _ (by decide) e1)
        simp [this]
      · cases h
    split at h
    · split at h
      · rename_i e0 e1
        rw [rd_at0] at e0; rw [rd_at x j 1 hx q1 (by decide)] at e1
        have : [64, 91].isPrefixOf (x.drop j.toNat) = true := pre_of _ _ (by decide) (fun m hm => by
          simp at hm; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · exact g8 _ _ (by decide) e0
          · exact g8 _ _ (by decide) e1)
        simp [this]
      · cases h
    split at h
    · rename_i hs18
      have := s18_sound x j 1 hx q1 (by simpa using hs18)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
      rcases this with ⟨-, a⟩ | a <;> simp [a]
    · have := s25_sound x j hx q1 h
      simp only [Bool.or_eq_true] at this ⊢
      rcases this with (((a | a) | a) | a) | a <;> simp [a]
  · cases h

/-- s22 (when it accepts, with the positions s9 computes) checks a scope line -/
theorem s22_sound (x : List UInt8) (q a b e k : UInt64) (kk : Nat) (hx : x.length < 2 ^ 32) (hq : q.toNat ≤ x.length)
    (ha : a = s13 (len' x) x q) (hb : b = s1 (len' x) x a) (he : e = s13 (len' x) x b)
    (hkk : (k = 92 ∧ kk = 0) ∨ (k = 98 ∧ kk = 1) ∨ (k = 97 ∧ kk = 2)) (h : s22 x q a b e k = 1) :
    a.toNat ≤ b.toNat ∧ b.toNat ≤ x.length ∧ e.toNat ≤ x.length ∧
    scopeLine kk (x.drop q.toNat) = some ((x.drop a.toNat).take (b.toNat - a.toNat), x.drop e.toNat) := by
  obtain ⟨a1, a2, a3⟩ := s13_drop x q hx hq
  rw [← ha] at a1 a2 a3
  have b1 := s1_eq (len' x) x a hx a2 (by unfold len'; omega)
  rw [← hb] at b1
  have htw := tw_len (x.drop a.toNat)
  have hlen : (x.drop a.toNat).length = x.length - a.toNat := by simp
  have b2 : b.toNat ≤ x.length := by omega
  have b3 : x.drop b.toNat = (x.drop a.toNat).dropWhile isW := by rw [b1, dw_eq, List.drop_drop]
  have b4 : (x.drop a.toNat).take (b.toNat - a.toNat) = (x.drop a.toNat).takeWhile isW := by
    rw [b1, Nat.add_sub_cancel_left]; exact take_takeWhile _
  obtain ⟨e1, e2, e3⟩ := s13_drop x b hx b2
  rw [← he] at e1 e2 e3
  refine ⟨by omega, b2, e2, ?_⟩
  unfold scopeLine
  simp only []
  rw [← a3, ← b4, ← b3, ← e3]
  unfold s22 at h
  simp only at h
  have hv : ((x.drop e.toNat).head? = none ∨ (x.drop e.toNat).head? = some 10 ∨
      ((x.drop e.toNat).head? = some 13 ∧ (x.drop e.toNat).tail.head? = some 10)) ∧
      (if (a == b) = true then (if (k == 92) = true then (0 : UInt64) else 1)
       else if (k == 98) = true then 0 else if (rd x q == 32) = true then s20 x a b else 0) = 1 := by
    by_cases hlt : e < len x
    · have hl : e.toNat < x.length := (lt_len hx).1 hlt
      obtain ⟨c, r, hcr⟩ : ∃ c r, x.drop e.toNat = c :: r := ⟨_, _, drop_cons hl⟩
      have hc : rd x e = c.toUInt64 := by rw [rd_at0, hcr]; rfl
      simp only [hlt, ite_true, hc] at h
      by_cases h10 : (c.toUInt64 == 10) = true
      · simp only [h10, ite_true] at h
        exact ⟨.inr (.inl (by rw [hcr, g8 c 10 (by decide) h10]; rfl)), by simpa using h⟩
      · simp only [h10, Bool.false_eq_true, ite_false] at h
        by_cases h13 : (c.toUInt64 == 13) = true
        · simp only [h13, ite_true] at h
          have hd : rd x (e + 1) = (r.getD 0 0).toUInt64 := by
            rw [rd_at x e 1 hx (by omega) (by decide), hcr]; simp
          rw [hd] at h
          by_cases h10' : ((r.getD 0 0).toUInt64 == 10) = true
          · simp only [h10', ite_true] at h
            refine ⟨.inr (.inr ⟨by rw [hcr, g8 c 13 (by decide) h13]; rfl, ?_⟩), by simpa using h⟩
            rw [hcr]; exact (head_getD r 10 (by decide)).2 (g8 _ 10 (by decide) h10')
          · simp only [h10', Bool.false_eq_true, ite_false] at h; simp at h
        · simp [h13] at h
    · have : e.toNat = x.length := by have := (not_congr (lt_len hx (p := e))).1 hlt; omega
      simp only [hlt, ite_false] at h
      exact ⟨.inl (by simp [this]), by simpa using h⟩
  obtain ⟨hv, h⟩ := hv
  have hlen0 : ((x.drop a.toNat).take (b.toNat - a.toNat)).length = b.toNat - a.toNat := by simp; omega
  by_cases hab : a = b
  · subst hab
    have k0 : kk ≠ 0 := fun e0 => by
      rcases hkk with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp at h
      · cases e0
      · cases e0
    simp only [Nat.sub_self, List.take_zero]
    rw [ite_eq_left ⟨hv, by simp [k0]⟩]
  · have hab' : (a == b) = false := by simpa using hab
    simp only [hab', Bool.false_eq_true, ite_false] at h
    have hlt : a.toNat < b.toNat := by
      have : a.toNat ≠ b.toNat := fun e0 => hab (UInt64.toNat.inj e0)
      omega
    have hne : (x.drop a.toNat).take (b.toNat - a.toNat) ≠ [] := by
      intro e0; have := congrArg List.length e0; simp at this; omega
    have k1 : kk ≠ 1 ∧ (k == 98) = false := by
      rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact ⟨by decide, by decide⟩
      · simp at h
      · exact ⟨by decide, by decide⟩
    simp only [k1.2, Bool.false_eq_true, ite_false] at h
    by_cases h32 : (rd x q == 32) = true
    · simp only [h32, ite_true] at h
      have hql : q.toNat < x.length := by omega
      have h32' : (x.drop q.toNat).head? = some 32 := by
        obtain ⟨c, r, hcr⟩ : ∃ c r, x.drop q.toNat = c :: r := ⟨_, _, drop_cons hql⟩
        rw [rd_at0, hcr] at h32; rw [hcr, g8 c 32 (by decide) h32]; rfl
      have hns := s20_sound x a b hx hlt b2 h
      rw [ite_eq_left ⟨hv, by simp [hne, k1.1, h32', hns]⟩]
    · simp [h32] at h

/-! ### numerals with `_` separators or a base prefix `0x` `0b` `0o` (`numLit`; C: s33 digit value, s39 the 2^64 bound, s34 check,
s35 value, s36 the base) -/

theorem s33_eq (b : UInt8) : s33 b.toUInt64 = if isHex b then (hexDig b).toUInt64 else 16 := by
  have : ∀ v : BitVec 8, s33 (UInt8.ofBitVec v).toUInt64 =
      if isHex (UInt8.ofBitVec v) then (hexDig (UInt8.ofBitVec v)).toUInt64 else 16 := by decide
  exact this b.toBitVec

theorem hexDig_lt (b : UInt8) (h : isHex b = true) : hexDig b < 16 := by
  have : ∀ v : BitVec 8, isHex (UInt8.ofBitVec v) = true → hexDig (UInt8.ofBitVec v) < 16 := by decide
  exact this b.toBitVec h

theorem isD_s33 (c : UInt8) : (s33 c.toUInt64 < 10) ↔ (isD c = true) := by
  have : ∀ v : BitVec 8, (s33 (UInt8.ofBitVec v).toUInt64 < 10) ↔ (isD (UInt8.ofBitVec v) = true) := by decide
  exact this c.toBitVec

theorem sep_foldl_ge (b : Nat) (hb : 1 ≤ b) (l : List UInt8) (a : Nat) :
    a ≤ l.foldl (fun a c => if c = 95 then a else a * b + hexDig c) a := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    by_cases h : c = 95
    · rw [ite_eq_left h]; exact ih a
    · rw [ite_eq_right h]
      have := ih (a * b + hexDig c)
      have := Nat.le_mul_of_pos_right a hb
      omega

theorem sepOk_mem (b : Nat) : ∀ (l : List UInt8) (nd : Bool), sepOk b l nd = true → ∀ c ∈ l, c = 95 ∨ isHex c = true
  | [], _, _, c, hc => by cases hc
  | a :: l, nd, h, c, hc => by
    simp only [sepOk] at h
    by_cases ha : a = 95
    · rw [ite_eq_left ha] at h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inl ha
      · exact sepOk_mem b l true h c hc
    · rw [ite_eq_right ha] at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inr h.1.1
      · exact sepOk_mem b l false h.2 c hc

/-- the bases C knows, with `s37` (quotient) and `s38` (remainder) of 2^64 - 1 -/
theorem base_props (b : UInt64) (hb : b = 2 ∨ b = 8 ∨ b = 10 ∨ b = 16) :
    1 ≤ b.toNat ∧ b.toNat ≤ 16 ∧ (s37 b).toNat * b.toNat + (s38 b).toNat = 2 ^ 64 - 1 := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- C's bound check: `a * b + d` does not wrap -/
theorem s39_ok (a d b : UInt64) (hb : b = 2 ∨ b = 8 ∨ b = 10 ∨ b = 16) (hd : d.toNat < b.toNat) (h : s39 a d b = 1) :
    a.toNat * b.toNat + d.toNat < 2 ^ 64 := by
  obtain ⟨-, -, hm⟩ := base_props b hb
  unfold s39 at h
  by_cases g : s37 b < a
  · rw [ite_eq_left g] at h; cases h
  rw [ite_eq_right g] at h
  have ga : a.toNat ≤ (s37 b).toNat := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 g)
  by_cases g2 : (a == s37 b) = true
  · rw [ite_eq_left g2] at h
    by_cases g3 : s38 b < d
    · rw [ite_eq_left g3] at h; cases h
    have gd : d.toNat ≤ (s38 b).toNat := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 g3)
    rw [beq_iff_eq.1 g2]; omega
  · have ne : a.toNat ≠ (s37 b).toNat := fun e => g2 (beq_iff_eq.2 (UInt64.toNat_inj.1 e))
    have h1 : (a.toNat + 1) * b.toNat ≤ (s37 b).toNat * b.toNat := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h1
    omega

theorem s34_sound : ∀ (n : Nat) (x : List UInt8) (i e a b k : UInt64), x.length < 2 ^ 32 → e.toNat ≤ x.length →
    i.toNat ≤ e.toNat → e.toNat - i.toNat ≤ n → (b = 2 ∨ b = 8 ∨ b = 10 ∨ b = 16) → s34 n x i e a b k = 1 →
    sepOk b.toNat ((x.drop i.toNat).take (e.toNat - i.toNat)) (k != 0) = true ∧
    ((x.drop i.toNat).take (e.toNat - i.toNat)).foldl (fun a c => if c = 95 then a else a * b.toNat + hexDig c) a.toNat
      < 2 ^ 64
  | 0, x, i, e, a, b, k, _, _, _, _, _, h => by simp [s34] at h
  | n + 1, x, i, e, a, b, k, hx, he, hi, hn, hb, h => by
    simp only [s34] at h
    by_cases hlt : i < e
    · rw [ite_eq_left hlt] at h
      have hl : i.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hm : e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 := by omega
      rw [hm, take_step (by omega)]
      rw [rd_eq] at h
      generalize x.getD i.toNat 0 = bb at h ⊢
      by_cases h95 : (bb.toUInt64 == 95) = true
      · rw [ite_eq_left h95] at h
        have b95 : bb = 95 := (u64_lit bb 95).1 h95
        obtain ⟨h1, h2⟩ := s34_sound n x (i + 1) e a b 1 hx he (by omega) (by omega) hb h
        rw [hi1] at h1 h2
        subst b95
        simp only [sepOk, List.foldl_cons, ite_true]
        exact ⟨h1, h2⟩
      · rw [ite_eq_right h95] at h
        have n95 : bb ≠ 95 := fun e' => h95 ((u64_lit bb 95).2 e')
        rw [s33_eq] at h
        by_cases hx16 : isHex bb = true
        · simp only [ite_eq_left hx16] at h
          have hd := hexDig_lt bb hx16
          have hdn : (hexDig bb).toUInt64.toNat = hexDig bb := by simp; omega
          by_cases hlb : (hexDig bb).toUInt64 < b
          · rw [ite_eq_left hlb] at h
            have hlb' : hexDig bb < b.toNat := by have := UInt64.lt_iff_toNat_lt.1 hlb; rwa [hdn] at this
            by_cases h39 : (s39 a (hexDig bb).toUInt64 b == 1) = true
            · rw [ite_eq_left h39] at h
              have hov := s39_ok a _ b hb (by rw [hdn]; exact hlb') (beq_iff_eq.1 h39)
              rw [hdn] at hov
              have ha' : (a * b + (hexDig bb).toUInt64).toNat = a.toNat * b.toNat + hexDig bb := by
                rw [UInt64.toNat_add, UInt64.toNat_mul, hdn, Nat.mod_eq_of_lt (a := a.toNat * b.toNat) (by omega),
                  Nat.mod_eq_of_lt hov]
              obtain ⟨h1, h2⟩ := s34_sound n x (i + 1) e _ b 0 hx he (by omega) (by omega) hb h
              rw [hi1] at h1 h2; rw [ha'] at h2
              simp only [sepOk, List.foldl_cons, ite_eq_right n95, hx16, Bool.true_and]
              exact ⟨by simpa [hlb'] using h1, h2⟩
            · rw [ite_eq_right h39] at h; cases h
          · rw [ite_eq_right hlb] at h; cases h
        · simp only [ite_eq_right hx16] at h
          rcases hb with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) at h
    · rw [ite_eq_right hlt] at h
      have : e.toNat - i.toNat = 0 := by have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
      rw [this]
      by_cases hk : (k == 0) = true
      · have k0 : k = 0 := beq_iff_eq.1 hk
        subst k0; simp [sepOk]; exact a.toNat_lt
      · rw [ite_eq_right hk] at h; cases h

theorem s35_eq : ∀ (n : Nat) (x : List UInt8) (i e a b : UInt64), x.length < 2 ^ 32 → e.toNat ≤ x.length →
    i.toNat ≤ e.toNat → e.toNat - i.toNat ≤ n → 1 ≤ b.toNat →
    (∀ c ∈ (x.drop i.toNat).take (e.toNat - i.toNat), c = 95 ∨ isHex c = true) →
    ((x.drop i.toNat).take (e.toNat - i.toNat)).foldl (fun a c => if c = 95 then a else a * b.toNat + hexDig c) a.toNat
      < 2 ^ 64 →
    (s35 n x i e a b).toNat =
      ((x.drop i.toNat).take (e.toNat - i.toNat)).foldl (fun a c => if c = 95 then a else a * b.toNat + hexDig c) a.toNat
  | 0, x, i, e, a, b, _, _, hi, hn, _, _, _ => by
    have : e.toNat - i.toNat = 0 := by omega
    simp [s35, this]
  | n + 1, x, i, e, a, b, hx, he, hi, hn, hb1, hd, hb => by
    simp only [s35]
    by_cases hlt : i < e
    · rw [ite_eq_left hlt]
      have hl : i.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hm : e.toNat - i.toNat = (e.toNat - (i.toNat + 1)) + 1 := by omega
      rw [hm, take_step (by omega)] at hd hb ⊢
      rw [rd_eq]
      generalize x.getD i.toNat 0 = bb at hd hb ⊢
      simp only [List.foldl_cons] at hb ⊢
      have hc := hd bb (List.mem_cons_self ..)
      have hd' : ∀ c ∈ (x.drop (i.toNat + 1)).take (e.toNat - (i.toNat + 1)), c = 95 ∨ isHex c = true :=
        fun c hc => hd c (List.mem_cons_of_mem _ hc)
      by_cases h95 : (bb.toUInt64 == 95) = true
      · have b95 : bb = 95 := (u64_lit bb 95).1 h95
        rw [ite_eq_left h95]
        rw [ite_eq_left b95] at hb ⊢
        have := s35_eq n x (i + 1) e a b hx he (by omega) (by omega) hb1 (by rw [hi1]; exact hd') (by rw [hi1]; exact hb)
        rw [this, hi1]
      · have n95 : bb ≠ 95 := fun e' => h95 ((u64_lit bb 95).2 e')
        rw [ite_eq_right h95]
        rw [ite_eq_right n95] at hb ⊢
        have hx16 : isHex bb = true := hc.resolve_left n95
        rw [s33_eq, ite_eq_left hx16]
        have hdg := hexDig_lt bb hx16
        have hdn : (hexDig bb).toUInt64.toNat = hexDig bb := by simp; omega
        have hge := sep_foldl_ge b.toNat hb1 ((x.drop (i.toNat + 1)).take (e.toNat - (i.toNat + 1)))
          (a.toNat * b.toNat + hexDig bb)
        have ha' : (a * b + (hexDig bb).toUInt64).toNat = a.toNat * b.toNat + hexDig bb := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, hdn, Nat.mod_eq_of_lt (a := a.toNat * b.toNat) (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have := s35_eq n x (i + 1) e (a * b + (hexDig bb).toUInt64) b hx he (by omega) (by omega) hb1
          (by rw [hi1]; exact hd') (by rw [hi1, ha']; exact hb)
        rw [this, hi1, ha']
    · have : e.toNat - i.toNat = 0 := by have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
      rw [ite_eq_right hlt, this]; simp

theorem op_notD (c : UInt8) (r : List UInt8) (hd : isD c = true) :
    opTable.find? (fun e => e.1.isPrefixOf (c :: r)) = none := by
  have hc : ∀ v : BitVec 8, isD (UInt8.ofBitVec v) = true → UInt8.ofBitVec v = 48 ∨ UInt8.ofBitVec v = 49 ∨
      UInt8.ofBitVec v = 50 ∨ UInt8.ofBitVec v = 51 ∨ UInt8.ofBitVec v = 52 ∨ UInt8.ofBitVec v = 53 ∨
      UInt8.ofBitVec v = 54 ∨ UInt8.ofBitVec v = 55 ∨ UInt8.ofBitVec v = 56 ∨ UInt8.ofBitVec v = 57 := by decide
  have hc' : c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 := hc c.toBitVec hd
  rw [List.find?_eq_none]
  intro e he
  have tab : ∀ c ∈ ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57] : List UInt8), ∀ e ∈ opTable, e.1.head? ≠ some c ∧ e.1 ≠ [] := by
    decide
  obtain ⟨h1, h2⟩ := tab c (by simpa using hc') e he
  cases h : e.1 with
  | nil => exact absurd h h2
  | cons a l => rw [h] at h1; simp at h1; simp [List.isPrefixOf, h1]

/-- a digit-led word of kind 0 is not all digits -/
theorem kind0_notD (c : UInt8) (r : List UInt8) (hd : isD c = true) (h : kind (c :: r) = 0) :
    ((c :: r).takeWhile isW).all isD = false := by
  obtain ⟨n32, n10, n13, n45, n47, n64, -⟩ := isD_ne c hd
  have n34 : c ≠ 34 := by rintro rfl; exact absurd hd (by decide)
  have n39 : c ≠ 39 := by rintro rfl; exact absurd hd (by decide)
  simp only [kind, n32, n10, n13, n45, n47, n64, n34, n39, false_and, false_or, ite_false, op_notD c r hd, hd, ite_true] at h
  cases e : ((c :: r).takeWhile isW).all isD
  · rfl
  · rw [e] at h; simp at h

/-- a `numLit` word that is not all digits: `step` reads it as a number token -/
theorem num_step (c : UInt8) (r : List UInt8) (hd : isD c = true) (hnd : ((c :: r).takeWhile isW).all isD = false)
    (h : numLit ((c :: r).takeWhile isW) = true) :
    step (c :: r) = some (5 :: le8 (numV ((c :: r).takeWhile isW)), (c :: r).dropWhile isW) := by
  obtain ⟨n32, n10, n13, n45, n47, n64, -⟩ := isD_ne c hd
  have n34 : c ≠ 34 := by rintro rfl; exact absurd hd (by decide)
  have n39 : c ≠ 39 := by rintro rfl; exact absurd hd (by decide)
  unfold step
  simp only [op_notD c r hd]
  simp [hnd, h, hd, n32, n10, n13, n45, n47, n64, n34, n39]

/-- C's base `s36` of the word from `p` to its end `ee` (when not 0): the word is digit-led, its `radix` is that base,
and its digits are the bytes from `q` -/
theorem s36_spec (x : List UInt8) (p ee : UInt64) (hx : x.length < 2 ^ 32) (c : UInt8) (r : List UInt8)
    (hdp : x.drop p.toNat = c :: r) (wb1 : ee.toNat = p.toNat + ((c :: r).takeWhile isW).length)
    (wb2 : ee.toNat ≤ x.length) (wb4 : (x.drop p.toNat).take (ee.toNat - p.toNat) = (c :: r).takeWhile isW)
    (h0 : s36 x p ee ≠ 0) :
    isD c = true ∧ ∃ (q : UInt64) (d : List UInt8), (if s36 x p ee = 10 then p else p + 2) = q ∧
      (s36 x p ee = 2 ∨ s36 x p ee = 8 ∨ s36 x p ee = 10 ∨ s36 x p ee = 16) ∧ radix ((c :: r).takeWhile isW) = some ((s36 x p ee).toNat, d) ∧
      q.toNat ≤ ee.toNat ∧ (x.drop q.toNat).take (ee.toNat - q.toNat) = d := by
  have hl : p.toNat < x.length := by have := congrArg List.length hdp; simp at this; omega
  have g0 : x.getD p.toNat 0 = c := by
    have := congrArg (fun l => l.getD 0 0) hdp; simp only [List.getD_cons_zero] at this
    rw [← this]; simp [List.getD_eq_getElem?_getD]
  generalize hB : s36 x p ee = B at *
  unfold s36 at hB
  rw [rd_eq, g0] at hB
  by_cases hd : s33 c.toUInt64 < 10
  case neg => rw [ite_eq_right hd] at hB; exact absurd hB.symm h0
  rw [ite_eq_left hd] at hB
  have hD : isD c = true := (isD_s33 c).1 hd
  have fin10 : radix ((c :: r).takeWhile isW) = some (10, (c :: r).takeWhile isW) →
      (isD c = true ∧ ∃ (q : UInt64) (d : List UInt8), (if (10 : UInt64) = 10 then p else p + 2) = q ∧
        ((10 : UInt64) = 2 ∨ (10 : UInt64) = 8 ∨ (10 : UInt64) = 10 ∨ (10 : UInt64) = 16) ∧
        radix ((c :: r).takeWhile isW) = some ((10 : UInt64).toNat, d) ∧
        q.toNat ≤ ee.toNat ∧ (x.drop q.toNat).take (ee.toNat - q.toNat) = d) :=
    fun hr => ⟨hD, p, _, ite_eq_left rfl, .inr (.inr (.inl rfl)), hr, by omega, wb4⟩
  by_cases h48 : (c.toUInt64 == 48) = true
  case neg =>
    rw [ite_eq_right h48] at hB; subst hB
    have n48 : c ≠ 48 := fun e' => h48 ((u64_lit c 48).2 e')
    refine fin10 ?_
    unfold radix
    split
    · rename_i heq
      obtain ⟨-, -, -, -, -, -, -, -, -, hw, -⟩ := isD_ne c hD
      simp [hw] at heq
      exact absurd heq.1 n48
    · rfl
  rw [ite_eq_left h48] at hB
  have c48 : c = 48 := (u64_lit c 48).1 h48
  subst c48
  have hw48 : isW 48 = true := by decide
  by_cases h1 : p + 1 < ee
  case neg =>
    rw [ite_eq_right h1] at hB; subst hB
    refine fin10 ?_
    have p1' : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hlen : ((48 :: r).takeWhile isW).length ≤ 1 := by
      have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 h1); omega
    have : (48 :: r).takeWhile isW = [48] := by
      simp only [List.takeWhile_cons, hw48, ite_true, List.length_cons] at hlen ⊢
      have : (r.takeWhile isW).length = 0 := by omega
      rw [List.length_eq_zero_iff.1 this]
    rw [this]; rfl
  rw [ite_eq_left h1] at hB
  have p2 : (p + 2).toNat = p.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  have p1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hlen : 2 ≤ ((48 :: r).takeWhile isW).length := by have := UInt64.lt_iff_toNat_lt.1 h1; omega
  obtain ⟨b, r', rfl⟩ : ∃ b r', r = b :: r' := by
    cases r with
    | nil => simp [List.takeWhile_cons] at hlen; simp (config := {decide := true}) at hlen
    | cons b r' => exact ⟨b, r', rfl⟩
  have hwb : isW b = true := by
    cases hb : isW b
    · simp [hw48, hb] at hlen
    · rfl
  have hw : (48 :: b :: r').takeWhile isW = 48 :: b :: r'.takeWhile isW := by simp [hw48, hwb]
  have g1 : x.getD (p.toNat + 1) 0 = b := by
    have := congrArg (fun l => l.getD 1 0) hdp
    rw [show (48 :: b :: r').getD 1 0 = b from rfl] at this; rw [← this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [rd_eq, p1, g1] at hB
  have hx2 : (x.drop (p + 2).toNat).take (ee.toNat - (p + 2).toNat) = r'.takeWhile isW := by
    rw [show r'.takeWhile isW = ((48 :: b :: r').takeWhile isW).drop 2 by rw [hw]; rfl, ← wb4, List.drop_take, p2,
      List.drop_drop, Nat.sub_sub]
  have hrx : radix (48 :: b :: r'.takeWhile isW) =
      (if b = 120 ∨ b = 88 then some (16, r'.takeWhile isW) else if b = 98 ∨ b = 66 then some (2, r'.takeWhile isW)
       else if b = 111 ∨ b = 79 then some (8, r'.takeWhile isW) else if b = 95 then none
       else some (10, 48 :: b :: r'.takeWhile isW)) := by simp only [radix]
  have finP : ∀ B : UInt64, (B = 2 ∨ B = 8 ∨ B = 16) →
      radix (48 :: b :: r'.takeWhile isW) = some (B.toNat, r'.takeWhile isW) →
      (isD 48 = true ∧ ∃ (q : UInt64) (d : List UInt8), (if B = 10 then p else p + 2) = q ∧
        (B = 2 ∨ B = 8 ∨ B = 10 ∨ B = 16) ∧
        radix ((48 :: b :: r').takeWhile isW) = some (B.toNat, d) ∧
        q.toNat ≤ ee.toNat ∧ (x.drop q.toNat).take (ee.toNat - q.toNat) = d) :=
    fun B hB hr => ⟨hD, p + 2, _, ite_eq_right (by rcases hB with rfl | rfl | rfl <;> decide),
      by rcases hB with rfl | rfl | rfl <;> simp, by rw [hw]; exact hr, by rw [p2]; omega, hx2⟩
  have lit : ∀ k : UInt8, (b.toUInt64 == k.toUInt64) = true ↔ b = k := fun k => u64_lit b k
  by_cases a1 : (b.toUInt64 == 120) = true
  · rw [ite_eq_left a1] at hB; subst hB
    exact finP 16 (.inr (.inr rfl)) (by rw [hrx, ite_eq_left (.inl ((lit 120).1 a1))]; rfl)
  rw [ite_eq_right a1] at hB
  by_cases a2 : (b.toUInt64 == 88) = true
  · rw [ite_eq_left a2] at hB; subst hB
    exact finP 16 (.inr (.inr rfl)) (by rw [hrx, ite_eq_left (.inr ((lit 88).1 a2))]; rfl)
  rw [ite_eq_right a2] at hB
  have n1 : ¬ (b = 120 ∨ b = 88) := fun e' => e'.elim (fun e' => a1 ((lit 120).2 e')) (fun e' => a2 ((lit 88).2 e'))
  by_cases a3 : (b.toUInt64 == 98) = true
  · rw [ite_eq_left a3] at hB; subst hB
    exact finP 2 (.inl rfl) (by rw [hrx, ite_eq_right n1, ite_eq_left (.inl ((lit 98).1 a3))]; rfl)
  rw [ite_eq_right a3] at hB
  by_cases a4 : (b.toUInt64 == 66) = true
  · rw [ite_eq_left a4] at hB; subst hB
    exact finP 2 (.inl rfl) (by rw [hrx, ite_eq_right n1, ite_eq_left (.inr ((lit 66).1 a4))]; rfl)
  rw [ite_eq_right a4] at hB
  have n2 : ¬ (b = 98 ∨ b = 66) := fun e' => e'.elim (fun e' => a3 ((lit 98).2 e')) (fun e' => a4 ((lit 66).2 e'))
  by_cases a5 : (b.toUInt64 == 111) = true
  · rw [ite_eq_left a5] at hB; subst hB
    exact finP 8 (.inr (.inl rfl)) (by rw [hrx, ite_eq_right n1, ite_eq_right n2, ite_eq_left (.inl ((lit 111).1 a5))]; rfl)
  rw [ite_eq_right a5] at hB
  by_cases a6 : (b.toUInt64 == 79) = true
  · rw [ite_eq_left a6] at hB; subst hB
    exact finP 8 (.inr (.inl rfl)) (by rw [hrx, ite_eq_right n1, ite_eq_right n2, ite_eq_left (.inr ((lit 79).1 a6))]; rfl)
  rw [ite_eq_right a6] at hB
  have n3 : ¬ (b = 111 ∨ b = 79) := fun e' => e'.elim (fun e' => a5 ((lit 111).2 e')) (fun e' => a6 ((lit 79).2 e'))
  by_cases a7 : (b.toUInt64 == 95) = true
  · rw [ite_eq_left a7] at hB; exact absurd hB.symm h0
  rw [ite_eq_right a7] at hB; subst hB
  refine fin10 ?_
  have n4 : b ≠ 95 := fun e' => a7 ((lit 95).2 e')
  rw [hw, hrx, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4]

/-- C's numeral check (`s36` the base, `s34`) passed on the word from `p` to its end `ee`: `step` reads a number token of
the C value `s35` -/
theorem num_ok (x : List UInt8) (p ee : UInt64) (hx : x.length < 2 ^ 32) (c : UInt8) (r : List UInt8)
    (hdp : x.drop p.toNat = c :: r) (wb1 : ee.toNat = p.toNat + ((c :: r).takeWhile isW).length)
    (wb2 : ee.toNat ≤ x.length) (wb4 : (x.drop p.toNat).take (ee.toNat - p.toNat) = (c :: r).takeWhile isW)
    (hk : kind (c :: r) = 0) (h0 : s36 x p ee ≠ 0)
    (h : s34 (len' x) x (if s36 x p ee = 10 then p else p + 2) ee 0 (s36 x p ee) 1 = 1) :
    step (c :: r) = some (5 :: le8 (numV ((c :: r).takeWhile isW)), (c :: r).dropWhile isW) ∧
    (s35 (len' x) x (if s36 x p ee = 10 then p else p + 2) ee 0 (s36 x p ee)).toNat = numV ((c :: r).takeWhile isW) := by
  obtain ⟨hD, q, d, hq, hB, hrad, hqe, hdt⟩ := s36_spec x p ee hx c r hdp wb1 wb2 wb4 h0
  rw [hq] at h ⊢
  obtain ⟨hb1, -, -⟩ := base_props _ hB
  obtain ⟨hok, hbnd⟩ := s34_sound (len' x) x q ee 0 _ 1 hx wb2 hqe (by unfold len'; omega) hB h
  rw [hdt, show (0 : UInt64).toNat = 0 from rfl] at hbnd
  rw [hdt] at hok
  have hv := s35_eq (len' x) x q ee 0 _ hx wb2 hqe (by unfold len'; omega) hb1
    (by rw [hdt]; exact sepOk_mem _ _ _ hok) (by rw [hdt]; exact hbnd)
  rw [hdt, show (0 : UInt64).toNat = 0 from rfl] at hv
  have hnl : numLit ((c :: r).takeWhile isW) = true := by
    simp only [numLit, hrad, sepN, Bool.and_eq_true]
    exact ⟨hok, decide_eq_true hbnd⟩
  have hnv : numV ((c :: r).takeWhile isW) =
      d.foldl (fun a c => if c = 95 then a else a * (s36 x p ee).toNat + hexDig c) 0 := by
    simp only [numV, hrad, sepN]
  exact ⟨num_step c r hD (kind0_notD c r hD hk) hnl, by rw [hv, hnv]⟩


/-- a word without a digit is found -/
theorem s90_ok (x : List UInt8) (e : UInt64) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length) : ∀ (n : Nat) (i : UInt64), i.toNat ≤ e.toNat →
    ((x.drop i.toNat).take (e.toNat - i.toNat)).any isD = false → s90 n x i e = 1
  | 0, _, _, _ => rfl
  | n + 1, i, hi, h => by
    simp only [s90]
    by_cases hl : i.toNat < e.toNat
    rotate_left
    · rw [ite_eq_right (mt UInt64.lt_iff_toNat_lt.1 hl)]
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 hl)]
    have hd : x.drop i.toNat = x[i.toNat] :: x.drop (i.toNat + 1) := List.drop_eq_getElem_cons (by omega)
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [hd, show e.toNat - i.toNat = (e.toNat - (i + 1).toNat) + 1 by omega, List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff, ← i1] at h
    have hr : rd x i = (x[i.toNat]).toUInt64 := by
      rw [rd_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have nd : ∀ b : UInt8, isD b = false → ¬ b.toUInt64 - 48 < 10 := fun b => by
      have : ∀ n < 256, isD (UInt8.ofNat n) = false → ¬ (UInt8.ofNat n).toUInt64 - 48 < 10 := by decide +kernel
      simpa using this b.toNat b.toNat_lt
    rw [ite_eq_right (hr ▸ nd _ h.1)]
    exact s90_ok x e hx he n (i + 1) (by omega) h.2

/-- if `s89` lets the word from `p` to `e` pass, so does the specification -/
theorem s89_ok (x : List UInt8) (p e : UInt64) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length) (hp : p.toNat ≤ e.toNat)
    (h : ((x.drop e.toNat).head? == some 33 || ((x.drop e.toNat).head? == some 37 && pctW ((x.drop p.toNat).take (e.toNat - p.toNat)))) = true) : s89 x p e = 1 := by
  unfold s89
  rw [rd_eq, List.getD_eq_getElem?_getD]
  rw [List.head?_drop] at h
  cases hc : x[e.toNat]? with
  | none => rw [hc] at h; simp at h
  | some b =>
    rw [hc] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
    rcases h with rfl | ⟨rfl, h⟩
    · rfl
    · simp only [pctW, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      have hd : ¬ e - p < 4 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hp)]
        have := h.1; simp only [List.length_take, List.length_drop] at this; simp; omega
      show (if e - p < 4 then 0 else s90 (len' x) x p e) = 1
      rw [ite_eq_right hd]; exact s90_ok x e hx he _ p hp h.2

/-! ### a text and a character constant (`s91` to `s95`) -/

theorem getD_ne {x : List UInt8} {n : Nat} (h : x.getD n 0 ≠ 0) : n < x.length ∧ x.drop n = x.getD n 0 :: x.drop (n + 1) := by
  have hn : n < x.length := by
    by_cases hn : n < x.length
    · exact hn
    · exact absurd (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]) h
  exact ⟨hn, drop_cons hn⟩

/-- a place and a byte in one word (`s91`) -/
theorem enc8 (m : UInt64) (b : UInt8) (h : m.toNat < 2 ^ 40) : ((m * 256 + b.toUInt64) >>> 8 = m) ∧ ((m * 256 + b.toUInt64) &&& 255 = b.toUInt64) ∧ (0 < m.toNat → m * 256 + b.toUInt64 ≠ 0) := by
  have hb := b.toNat_lt
  have e : (m * 256 + b.toUInt64).toNat = m.toNat * 256 + b.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  refine ⟨?_, ?_, fun hm h0 => ?_⟩
  · apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftRight, e]; simp [Nat.shiftRight_eq_div_pow]; omega
  · apply UInt64.toNat_inj.1
    rw [UInt64.toNat_and, e, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp
  · have := congrArg UInt64.toNat h0; rw [e] at this; simp at this; omega

theorem hexv (a b : UInt8) (ha : isHex a = true) (hb : isHex b = true) (h8 : hexDig a < 8) :
    s33 a.toUInt64 * 16 + s33 b.toUInt64 = (UInt8.ofNat (16 * hexDig a + hexDig b)).toUInt64 := by
  have := hexDig_lt b hb
  rw [s33_eq, s33_eq, ite_eq_left ha, ite_eq_left hb]
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

theorem s33_lt8 (a : UInt8) (h : s33 a.toUInt64 < 8) : isHex a = true ∧ hexDig a < 8 := by
  rw [s33_eq] at h
  by_cases ha : isHex a = true
  · rw [ite_eq_left ha, UInt64.lt_iff_toNat_lt] at h; have := hexDig_lt a ha; simp at h; exact ⟨ha, by omega⟩
  · rw [ite_eq_right ha] at h; exact absurd h (by decide)
theorem s33_lt16 (a : UInt8) (h : s33 a.toUInt64 < 16) : isHex a = true := by
  rw [s33_eq] at h
  by_cases ha : isHex a = true
  · exact ha
  · rw [ite_eq_right ha] at h; exact absurd h (by decide)

theorem isHex_ne (a : UInt8) (h : isHex a = true) : a ≠ 0 := by rintro rfl; exact absurd h (by decide)

/-- the escape letters -/
def escV (e : UInt8) : UInt8 := if e = 92 ∨ e = 34 ∨ e = 39 then e else if e = 110 then 10 else if e = 116 then 9 else if e = 114 then 13 else 0
theorem escV_eq (e : UInt8) : (if e.toUInt64 == 92 then 92 else if e.toUInt64 == 34 then 34 else if e.toUInt64 == 39 then 39 else if e.toUInt64 == 110 then 10 else
    if e.toUInt64 == 116 then 9 else if e.toUInt64 == 114 then 13 else k0) = (escV e).toUInt64 := by
  have : ∀ v : BitVec 8, (if (UInt8.ofBitVec v).toUInt64 == 92 then 92 else if (UInt8.ofBitVec v).toUInt64 == 34 then 34 else if (UInt8.ofBitVec v).toUInt64 == 39 then 39 else
    if (UInt8.ofBitVec v).toUInt64 == 110 then 10 else if (UInt8.ofBitVec v).toUInt64 == 116 then 9 else if (UInt8.ofBitVec v).toUInt64 == 114 then 13 else k0) = (escV (UInt8.ofBitVec v)).toUInt64 := by decide
  exact this e.toBitVec

theorem chr_esc (q e : UInt8) (l : List UInt8) (h : e ≠ 120) (hv : escV e ≠ 0) : chr q (92 :: e :: l) = some (escV e, l) := by
  unfold escV at hv ⊢; unfold chr
  split
  · simp_all
  · rename_i h1; injection h1 with _ h1; injection h1 with h1 h2; subst h1 h2
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · simp_all
  · rename_i h1 h2; injection h2 with h3 h4; subst h3 h4; exact absurd rfl (h1 _ _ rfl)
  · simp_all
theorem chr_plain (q c : UInt8) (l : List UInt8) (h1 : 32 ≤ c) (h2 : c ≤ 126) (h3 : c ≠ 92) (h4 : c ≠ q) : chr q (c :: l) = some (c, l) := by
  unfold chr; split <;> simp_all

/-- `s91` is `chr` -/
theorem s91_sound (x : List UInt8) (p : UInt64) (q : UInt8) (hx : x.length < 2 ^ 32) (hp : p.toNat ≤ x.length + 4) (r : UInt64) (h : s91 x p q.toUInt64 = r) (h0 : r ≠ 0) :
    ∃ b, chr q (x.drop p.toNat) = some (b, x.drop (r >>> 8).toNat) ∧ p.toNat < (r >>> 8).toNat ∧ (r >>> 8).toNat ≤ x.length ∧ r &&& 255 = b.toUInt64 := by
  have ad : ∀ k : Nat, k < 8 → (p + k.toUInt64).toNat = p.toNat + k := fun k hk => by rw [UInt64.toNat_add]; simp; omega
  have r1 : rd x (p + 1) = (x.getD (p.toNat + 1) 0).toUInt64 := by rw [rd_eq]; rw [show p + 1 = p + (1 : Nat).toUInt64 from rfl, ad 1 (by omega)]
  have r2 : rd x (p + 2) = (x.getD (p.toNat + 2) 0).toUInt64 := by rw [rd_eq]; rw [show p + 2 = p + (2 : Nat).toUInt64 from rfl, ad 2 (by omega)]
  have r3 : rd x (p + 3) = (x.getD (p.toNat + 3) 0).toUInt64 := by rw [rd_eq]; rw [show p + 3 = p + (3 : Nat).toUInt64 from rfl, ad 3 (by omega)]
  have a1 : (p + 1).toNat = p.toNat + 1 := ad 1 (by omega)
  have a2 : (p + 2).toNat = p.toNat + 2 := ad 2 (by omega)
  have a4 : (p + 4).toNat = p.toNat + 4 := ad 4 (by omega)
  unfold s91 at h
  obtain ⟨c, hc⟩ : ∃ c, x.getD p.toNat 0 = c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ c, x.getD (p.toNat + 1) 0 = c := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ c, x.getD (p.toNat + 2) 0 = c := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ c, x.getD (p.toNat + 3) 0 = c := ⟨_, rfl⟩
  simp only [r1, r2, r3, rd_eq x p, hc, he, ha, hb] at h
  -- the answer for a place n and a byte v
  have fin : ∀ (n : Nat) (m : UInt64) (v : UInt8), m.toNat = p.toNat + n → 0 < n → n ≤ 4 → p.toNat + n ≤ x.length → m * 256 + v.toUInt64 = r → chr q (x.drop p.toNat) = some (v, x.drop (p.toNat + n)) →
      ∃ b, chr q (x.drop p.toNat) = some (b, x.drop (r >>> 8).toNat) ∧ p.toNat < (r >>> 8).toNat ∧ (r >>> 8).toNat ≤ x.length ∧ r &&& 255 = b.toUInt64 := by
    intro n m v hm hn h4 hl hr hs
    obtain ⟨g1, g2, -⟩ := enc8 m v (by omega)
    rw [hr] at g1 g2
    exact ⟨v, by rw [hs, g1, hm], by rw [g1]; omega, by rw [g1]; omega, g2⟩
  by_cases c92 : c = 92
  · subst c92
    obtain ⟨l0, d0⟩ := getD_ne (x := x) (n := p.toNat) (by rw [hc]; decide)
    rw [hc] at d0
    simp only [show ((92 : UInt8).toUInt64 == 92) = true by decide, ite_true] at h
    by_cases e120 : e = 120
    · subst e120
      obtain ⟨l1, d1⟩ := getD_ne (x := x) (n := p.toNat + 1) (by rw [he]; decide)
      rw [he] at d1
      simp only [show ((120 : UInt8).toUInt64 == 120) = true by decide, ite_true] at h
      by_cases h8 : s33 a.toUInt64 < 8
      · by_cases h16 : s33 b.toUInt64 < 16
        · obtain ⟨ha1, ha2⟩ := s33_lt8 a h8
          have hb1 := s33_lt16 b h16
          obtain ⟨l2, d2⟩ := getD_ne (x := x) (n := p.toNat + 2) (by rw [ha]; exact isHex_ne a ha1)
          obtain ⟨l3, d3⟩ := getD_ne (x := x) (n := p.toNat + 3) (by rw [hb]; exact isHex_ne b hb1)
          rw [ha] at d2; rw [hb] at d3
          simp only [h8, h16, ite_true, hexv a b ha1 hb1 ha2] at h
          refine fin 4 (p + 4) _ a4 (by omega) (by omega) (by omega) h ?_
          rw [d0, d1, d2, d3]; simp [chr, ha1, hb1, ha2]
        · simp [h8, h16] at h; exact absurd h.symm h0
      · simp [h8] at h; exact absurd h.symm h0
    · have n120 : (e.toUInt64 == 120) = false := by simpa using fun k => e120 ((tu e 120 (by decide)).1 k)
      simp only [n120, Bool.false_eq_true, ite_false, escV_eq] at h
      by_cases hv : escV e = 0
      · rw [hv] at h; simp at h; exact absurd h.symm h0
      · have hv' : ((escV e).toUInt64 == 0) = false := by
          have := (tu (escV e) 0 (by decide)); simpa using fun k => hv (this.1 k)
        simp only [hv', Bool.false_eq_true, ite_false] at h
        have hne : e ≠ 0 := by rintro rfl; exact hv (by decide)
        obtain ⟨l1, d1⟩ := getD_ne (x := x) (n := p.toNat + 1) (by rw [he]; exact hne)
        rw [he] at d1
        refine fin 2 (p + 2) _ a2 (by omega) (by omega) (by omega) h ?_
        rw [d0, d1]; exact chr_esc q e _ e120 hv
  · have n92 : (c.toUInt64 == 92) = false := by simpa using fun k => c92 ((tu c 92 (by decide)).1 k)
    simp only [n92, Bool.false_eq_true, ite_false] at h
    by_cases b1 : c.toUInt64 < 32
    · simp [b1] at h; exact absurd h.symm h0
    by_cases b2 : 126 < c.toUInt64
    · simp [b1, b2] at h; exact absurd h.symm h0
    by_cases b3 : c = q
    · simp [b1, b2, b3] at h; exact absurd h.symm h0
    have b3' : (c.toUInt64 == q.toUInt64) = false := by simpa using fun k => b3 (UInt8.toUInt64_inj.1 k)
    simp only [b1, b2, b3', Bool.false_eq_true, ite_false] at h
    have hc1 : 32 ≤ c ∧ c ≤ 126 := by
      rw [UInt64.lt_iff_toNat_lt] at b1 b2; rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le]; simp at b1 b2 ⊢; omega
    obtain ⟨l0, d0⟩ := getD_ne (x := x) (n := p.toNat) (by rw [hc]; rintro rfl; exact absurd hc1.1 (by decide))
    rw [hc] at d0
    refine fin 1 (p + 1) c a1 (by omega) (by omega) (by omega) h ?_
    rw [d0]; exact chr_plain q c _ hc1.1 hc1.2 c92 b3
theorem chr_len {q : UInt8} {l r : List UInt8} {b : UInt8} (h : chr q l = some (b, r)) : r.length < l.length := by
  unfold chr at h
  split at h
  · split at h
    · injection h with h; injection h with _ h; subst h; simp; omega
    · cases h
  · repeat' (split at h)
    all_goals first | (cases h; done) | (injection h with h; injection h with _ h; subst h; simp; omega)
  · split at h
    · injection h with h; injection h with _ h; subst h; simp
    · cases h
  · cases h

/-- the fuel of `text` does not matter once it is enough -/
theorem text_fuel : ∀ (n m : Nat) (l : List UInt8) (v : List UInt64 × List UInt8), text n l = some v → l.length ≤ m → text m l = some v
  | 0, _, _, _, h, _ => by simp [text] at h
  | n + 1, m, l, v, h, hm => by
    unfold text at h
    by_cases h34 : l.head? = some 34
    · rw [ite_eq_left h34] at h
      cases l with
      | nil => simp at h34
      | cons a l' => obtain ⟨m', rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
                     unfold text; rw [ite_eq_left h34]; exact h
    · rw [ite_eq_right h34] at h
      obtain ⟨⟨b, r⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
      have hl := chr_len hc
      obtain ⟨m', rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      unfold text; rw [ite_eq_right h34, hc]; simp only [Option.bind_some] at h ⊢
      by_cases hb : b = 0
      · rw [ite_eq_left hb] at h; cases h
      rw [ite_eq_right hb] at h ⊢
      obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 h
      rw [text_fuel n m' r w hw (by omega)]; simp [he]

/-- `s92` is `text` -/
theorem s92_sound (x : List UInt8) (hx : x.length < 2 ^ 32) : ∀ (n : Nat) (p : UInt64) (o : Buf) (e : UInt64) (o1 : Buf), p.toNat ≤ x.length → s92 n x p o = (e, o1) → e ≠ 0 →
    ∃ w, text n (x.drop p.toNat) = some (w, x.drop e.toNat) ∧ o1 = o ++ w ∧ e.toNat ≤ x.length
  | 0, p, o, e, o1, _, h, h0 => by simp [s92] at h; exact absurd h.1.symm h0
  | n + 1, p, o, e, o1, hp, h, h0 => by
    unfold s92 at h
    have h34 : (rd x p == 34) = true ↔ (x.drop p.toNat).head? = some 34 := by
      rw [rd_eq, beq_iff_eq, tu2 _ 34 (by decide)]
      constructor
      · intro g; obtain ⟨-, d⟩ := getD_ne (x := x) (n := p.toNat) (by rw [g]; decide); rw [d, g]; rfl
      · intro g; cases hd : x.drop p.toNat with
        | nil => rw [hd] at g; simp at g
        | cons a l => rw [hd] at g; simp at g; subst g
                      have := congrArg (·.getD 0 0) hd; simpa [List.getD_eq_getElem?_getD] using this
    by_cases g : (rd x p == 34) = true
    · rw [ite_eq_left g] at h
      injection h with h1 h2
      have g' := h34.1 g
      have hl : p.toNat < x.length := by
        by_cases hl : p.toNat < x.length
        · exact hl
        · rw [List.drop_eq_nil_of_le (by omega)] at g'; simp at g'
      have e1 : e.toNat = p.toNat + 1 := by rw [← h1]; exact inc_toNat hl hx
      refine ⟨[0], ?_, by rw [← h2, q0_eq]; rfl, by omega⟩
      unfold text; rw [ite_eq_left g', e1]; simp
    · rw [ite_eq_right g] at h
      have g' : ¬ (x.drop p.toNat).head? = some 34 := fun k => g (h34.2 k)
      simp only at h
      by_cases r0 : (s91 x p 34 &&& 255 == 0) = true
      · rw [ite_eq_left r0] at h; injection h with h1 _; exact absurd h1.symm h0
      rw [ite_eq_right r0] at h
      have rn : s91 x p 34 ≠ 0 := by intro k; rw [k] at r0; exact r0 (by decide)
      obtain ⟨b, c1, c2, c3, c4⟩ := s91_sound x p 34 hx (by omega) _ rfl rn
      rw [show ((34 : UInt8).toUInt64) = 34 from rfl] at c1 c2 c3 c4
      obtain ⟨w, t1, t2, t3⟩ := s92_sound x hx n _ _ _ _ c3 h h0
      have hb : b ≠ 0 := by rintro rfl; rw [c4] at r0; exact r0 (by decide)
      refine ⟨1 :: b.toUInt64 :: w, ?_, ?_, t3⟩
      · unfold text; rw [ite_eq_right g', c1]; simp only [Option.bind_some, hb, ite_false, t1, Option.map_some]
      · rw [t2, q0_eq, q0_eq, c4, show (1 : UInt64) &&& 255 = 1 from rfl]; simp

/-- the bytes of a packed word -/
theorem s82_bytes (x : List UInt8) (p e K : UInt64) (h : s82 x p e = K) :
    s81 x p e = K.toUInt8.toUInt64 ∧ s81 x (p + 1) e = (K >>> 8).toUInt8.toUInt64 ∧ s81 x (p + 2) e = (K >>> 16).toUInt8.toUInt64 ∧ s81 x (p + 3) e = (K >>> 24).toUInt8.toUInt64 ∧
      s81 x (p + 4) e = (K >>> 32).toUInt8.toUInt64 ∧ s81 x (p + 5) e = (K >>> 40).toUInt8.toUInt64 ∧ s81 x (p + 6) e = (K >>> 48).toUInt8.toUInt64 ∧ s81 x (p + 7) e = (K >>> 56).toUInt8.toUInt64 := by
  have b : ∀ q, ∃ v : UInt8, s81 x q e = v.toUInt64 := fun q => by
    unfold s81; split
    · exact ⟨_, rd_eq x q⟩
    · exact ⟨0, rfl⟩
  obtain ⟨b0, h0⟩ := b p
  obtain ⟨b1, h1⟩ := b (p + 1)
  obtain ⟨b2, h2⟩ := b (p + 2)
  obtain ⟨b3, h3⟩ := b (p + 3)
  obtain ⟨b4, h4⟩ := b (p + 4)
  obtain ⟨b5, h5⟩ := b (p + 5)
  obtain ⟨b6, h6⟩ := b (p + 6)
  obtain ⟨b7, h7⟩ := b (p + 7)
  have k := ext8 b0 b1 b2 b3 b4 b5 b6 b7
  simp only at k
  unfold s82 at h
  rw [h0, h1, h2, h3, h4, h5, h6, h7] at h
  rw [h] at k
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := k
  exact ⟨by rw [h0, k0], by rw [h1, k1], by rw [h2, k2], by rw [h3, k3], by rw [h4, k4], by rw [h5, k5], by rw [h6, k6], by rw [h7, k7]⟩

/-- a byte that `s81` reads and that is not 0 -/
theorem s81_ne (x : List UInt8) (p : UInt64) (n k : Nat) (e : UInt64) (v : UInt8) (hp : p.toNat < 2 ^ 40) (hk : k < 16) (h : s81 x (p + n.toUInt64) e = v.toUInt64) (hv : v ≠ 0) (hn : n = k) :
    (x.drop p.toNat).getD k 0 = v := by
  subst hn
  unfold s81 at h
  split at h
  · rw [rd_eq, UInt8.toUInt64_inj] at h
    rw [getD_drop, ← h]; congr 1; rw [UInt64.toNat_add]; simp; omega
  · exact absurd (UInt8.toUInt64_inj.1 (h.symm : v.toUInt64 = (0 : UInt8).toUInt64)) hv

theorem tonat_pre (x : List UInt8) (p : UInt64) (hp : p.toNat < 2 ^ 40) (h : s82 x p (p + 6) = 127961276576814) : TONAT.isPrefixOf (x.drop p.toNat) = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, -⟩ := s82_bytes _ _ _ _ h
  rw [show p = p + (0 : Nat).toUInt64 by simp] at h0
  refine pre_of _ _ (by decide) fun k hk => ?_
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp [TONAT] at hk; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s81_ne x p 0 0 _ _ hp (by omega) (h0.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 1 1 _ _ hp (by omega) (h1.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 2 2 _ _ hp (by omega) (h2.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 3 3 _ _ hp (by omega) (h3.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 4 4 _ _ hp (by omega) (h4.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 5 5 _ _ hp (by omega) (h5.trans (by decide)) (by decide) rfl

theorem tou64_pre (x : List UInt8) (p : UInt64) (hp : p.toNat < 2 ^ 40) (h : s82 x p (p + 8) = 6156266958374401582) (g : s82 x (p + 8) (p + 13) = 224251899465) :
    TOU64.isPrefixOf (x.drop p.toNat) = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := s82_bytes _ _ _ _ h
  obtain ⟨g0, g1, g2, g3, g4, -, -, -⟩ := s82_bytes _ _ _ _ g
  rw [show p = p + (0 : Nat).toUInt64 by simp] at h0
  rw [UInt64.add_assoc, show (8 : UInt64) + 1 = (9 : Nat).toUInt64 from rfl] at g1
  rw [UInt64.add_assoc, show (8 : UInt64) + 2 = (10 : Nat).toUInt64 from rfl] at g2
  rw [UInt64.add_assoc, show (8 : UInt64) + 3 = (11 : Nat).toUInt64 from rfl] at g3
  rw [UInt64.add_assoc, show (8 : UInt64) + 4 = (12 : Nat).toUInt64 from rfl] at g4
  refine pre_of _ _ (by decide) fun k hk => ?_
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by simp [TOU64] at hk; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s81_ne x p 0 0 _ _ hp (by omega) (h0.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 1 1 _ _ hp (by omega) (h1.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 2 2 _ _ hp (by omega) (h2.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 3 3 _ _ hp (by omega) (h3.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 4 4 _ _ hp (by omega) (h4.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 5 5 _ _ hp (by omega) (h5.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 6 6 _ _ hp (by omega) (h6.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 7 7 _ _ hp (by omega) (h7.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 8 8 _ _ hp (by omega) (g0.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 9 9 _ _ hp (by omega) (g1.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 10 10 _ _ hp (by omega) (g2.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 11 11 _ _ hp (by omega) (g3.trans (by decide)) (by decide) rfl
  · exact s81_ne x p 12 12 _ _ hp (by omega) (g4.trans (by decide)) (by decide) rfl

theorem pre2 (l : List UInt8) (h : TOU64.isPrefixOf l = true) : TONAT.isPrefixOf l = false := by
  match l, h with
  | [], h => simp [TOU64, List.isPrefixOf] at h
  | [_], h => simp [TOU64, List.isPrefixOf] at h
  | _ :: b :: _, h => simp only [TOU64, TONAT, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h ⊢; rw [← h.2.1]; simp

theorem charNum_of {l t s : List UInt8} {b : UInt8} (hc : chr 39 l = some (b, 39 :: t)) (ht : (if TONAT.isPrefixOf t = true then TONAT else TOU64) = s)
    (h : s.isPrefixOf t = true ∧ (((t.drop s.length).head?.map isW).getD false) = false ∧ (t.drop s.length).head? ≠ some 33 ∧ (t.drop s.length).head? ≠ some 37) :
    charNum l = some (([6, 5] : List UInt64) ++ [b.toUInt64, 0, 0, 0, 0, 0, 0, 0] ++ [8, if s = TONAT then 35 else 3, 7], t.drop s.length) := by
  subst ht; unfold charNum; rw [hc]; exact ite_eq_left ⟨rfl, h⟩

/-- `s94`, `s95` are `charNum` -/
theorem s95_sound (x : List UInt8) (hx : x.length < 2 ^ 32) (p : UInt64) (hp : p.toNat ≤ x.length) (r e : UInt64) (hr : s91 x p 39 = r) (h : s95 x r = e) (h0 : e ≠ 0) :
    ∃ b : UInt8, charNum (x.drop p.toNat) = some (([6, 5] : List UInt64) ++ [b.toUInt64, 0, 0, 0, 0, 0, 0, 0] ++ [8, s94 x ((r >>> 8) + 1), 7], x.drop e.toNat) ∧ (r &&& 255 = b.toUInt64) ∧
      e.toNat ≤ x.length ∧ (s94 x ((r >>> 8) + 1) = 3 ∨ s94 x ((r >>> 8) + 1) = 35) := by
  unfold s95 at h
  simp only at h
  by_cases r0 : r = 0
  · simp [r0] at h; exact absurd h.symm h0
  obtain ⟨b, c1, c2, c3, c4⟩ := s91_sound x p 39 hx (by omega) r hr r0
  generalize hj : r >>> 8 = j at *
  have r0' : (r == 0) = false := by simpa using r0
  simp only [r0', Bool.false_eq_true, ite_false] at h
  have q39 : (rd x j == 39) = true := by
    by_cases q39 : (rd x j == 39) = true
    · exact q39
    · rw [ite_eq_right q39] at h; exact absurd h.symm h0
  rw [ite_eq_left q39] at h
  have g39 : x.getD j.toNat 0 = 39 := by rw [rd_eq, beq_iff_eq, tu2 _ 39 (by decide)] at q39; exact q39
  obtain ⟨jl, jd⟩ := getD_ne (x := x) (n := j.toNat) (by rw [g39]; decide)
  rw [g39] at jd
  have j1 : (j + 1).toNat = j.toNat + 1 := inc_toNat jl hx
  -- the rest after the suffix s of n bytes
  have fin : ∀ (s : List UInt8) (n : Nat) (k : UInt64), s.length = n → n ≤ 13 → s.isPrefixOf (x.drop (j.toNat + 1)) = true → (if TONAT.isPrefixOf (x.drop (j.toNat + 1)) = true then TONAT else TOU64) = s →
      (if s = TONAT then (35 : UInt64) else 3) = k → e = j + 1 + n.toUInt64 → (if s0 (rd x e) == 1 then 0 else if rd x e == 33 then 0 else if rd x e == 37 then 0 else e) = e →
      charNum (x.drop p.toNat) = some (([6, 5] : List UInt64) ++ [b.toUInt64, 0, 0, 0, 0, 0, 0, 0] ++ [8, k, 7], x.drop e.toNat) ∧ e.toNat ≤ x.length := by
    intro s n k hn h13 hs ht hk he hc
    have pl := (List.isPrefixOf_iff_prefix.1 hs).length_le
    simp only [List.length_drop] at pl
    have en : e.toNat = j.toNat + 1 + n := by rw [he, UInt64.toNat_add, j1]; simp; omega
    refine ⟨?_, by omega⟩
    have n1 : ¬ (s0 (rd x e) == 1) = true := by intro k; rw [ite_eq_left k] at hc; exact h0 hc.symm
    rw [ite_eq_right n1] at hc
    have n2 : ¬ (rd x e == 33) = true := by intro k; rw [ite_eq_left k] at hc; exact h0 hc.symm
    rw [ite_eq_right n2] at hc
    have n3 : ¬ (rd x e == 37) = true := by intro k; rw [ite_eq_left k] at hc; exact h0 hc.symm
    rw [rd_eq, s0_eq] at n1
    rw [rd_eq, beq_iff_eq, tu2 _ 33 (by decide)] at n2
    rw [rd_eq, beq_iff_eq, tu2 _ 37 (by decide)] at n3
    have hd : (x.drop (j.toNat + 1)).drop s.length = x.drop e.toNat := by rw [List.drop_drop, hn, en]
    have w1 : ((x.drop e.toNat).head?.map isW).getD false = false := by rw [headW]; simpa using n1
    have hh : ∀ c : UInt8, c ≠ 0 → x.getD e.toNat 0 ≠ c → (x.drop e.toNat).head? ≠ some c := fun c c0 hc h => by
      apply hc; rw [List.head?_drop] at h; simp [List.getD_eq_getElem?_getD, h]
    rw [charNum_of (c1.trans (by rw [jd])) ht (by rw [hd]; exact ⟨hs, w1, hh 33 (by decide) n2, hh 37 (by decide) n3⟩), hd, hk]
  refine ⟨b, ?_⟩
  generalize hk : s94 x (j + 1) = k at *
  unfold s94 at hk
  by_cases k1 : (s82 x (j + 1) (j + 1 + 6) == 127961276576814) = true
  · rw [ite_eq_left k1] at hk; subst hk
    simp only [show ((35 : UInt64) == 35) = true from rfl, show ((35 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_true, ite_false] at h
    have P := tonat_pre x (j + 1) (by omega) (by simpa using k1)
    rw [j1] at P
    have he : e = j + 7 := by
      repeat' (split at h)
      all_goals first | exact absurd h.symm h0 | exact h.symm
    subst he
    obtain ⟨f1, f2⟩ := fin TONAT 6 35 rfl (by omega) P (by rw [ite_eq_left P]) (by simp) (by rw [UInt64.add_assoc]; rfl) h
    exact ⟨f1, c4, f2, .inr rfl⟩
  · rw [ite_eq_right k1] at hk
    by_cases k2 : (s93 x (j + 1) == 6156266958374401582) = true
    · rw [ite_eq_left k2] at hk
      by_cases k3 : (s82 x (j + 1 + 8) (j + 1 + 13) == 224251899465) = true
      · rw [ite_eq_left k3] at hk; subst hk
        simp only [show ((3 : UInt64) == 35) = false from rfl, show ((3 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false] at h
        have P := tou64_pre x (j + 1) (by omega) (by simpa [s93] using k2) (by simpa using k3)
        rw [j1] at P
        have he : e = j + 14 := by
          repeat' (split at h)
          all_goals first | exact absurd h.symm h0 | exact h.symm
        subst he
        obtain ⟨f1, f2⟩ := fin TOU64 13 3 rfl (by omega) P (by rw [ite_eq_right (by rw [pre2 _ P]; simp)]) (by decide) (by rw [UInt64.add_assoc]; rfl) h
        exact ⟨f1, c4, f2, .inl rfl⟩
      · rw [ite_eq_right k3] at hk; subst hk; simp at h; exact absurd h.symm h0
    · rw [ite_eq_right k2] at hk; subst hk; simp at h; exact absurd h.symm h0

/-- an operator starts with a byte that cannot start a word -/
theorem op_first : ∀ e ∈ opTable, e.1 ≠ [] ∧ isW (e.1.headD 0) = false := by decide

theorem s0_first (x : List UInt8) (p : UInt64) (c : UInt8) (r : List UInt8) (hdp : x.drop p.toNat = c :: r) :
    s0 (rd x p) = if isW c then 1 else 0 := by
  have hc : x.getD p.toNat 0 = c := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hdp]; rfl
  rw [rd_eq, hc, s0_eq]

/-- the Buf `sq` of byte offsets `sl` (then one more word `sv`) read from index `j` -/
structure SB (sq : Buf) (sl : List Nat) (sv j : UInt64) : Prop where
  e : sq = sl.map Nat.toUInt64 ++ [sv]
  lt : ∀ i ∈ sl, i < 2 ^ 64
  len : sl.length < 2 ^ 32
  j : j.toNat ≤ sl.length

theorem SB.j1 {sq : Buf} {sl : List Nat} {sv j : UInt64} (h : SB sq sl sv j) : (j + 1).toNat = j.toNat + 1 := by
  have := h.len; have := h.j; rw [UInt64.toNat_add]; simp; omega

theorem SB.bs {sq : Buf} {sl : List Nat} {sv j : UInt64} (h : SB sq sl sv j) : (bsize sq).toNat = sl.length + 1 := by
  have := h.len; rw [h.e]; simp [bsize]; omega

theorem SB.s44 {sq : Buf} {sl : List Nat} {sv j : UInt64} (h : SB sq sl sv j) (p : UInt64) :
    (s44 sq j p == 1) = decide ((sl.drop j.toNat).head? = some p.toNat) := by
  unfold C.s44
  have hlt : (j + 1 < bsize sq) ↔ j.toNat < sl.length := by rw [UInt64.lt_iff_toNat_lt, h.j1, h.bs]; omega
  by_cases c : j.toNat < sl.length
  · rw [ite_eq_left (hlt.2 c)]
    have hd : sl.drop j.toNat = sl[j.toNat] :: sl.drop (j.toNat + 1) := List.drop_eq_getElem_cons c
    have hb : bget sq j = (sl[j.toNat]).toUInt64 := by rw [h.e]; simp [bget, List.getD, List.getElem?_append, c]
    have hl := h.lt sl[j.toNat] (List.getElem_mem c)
    rw [hd, hb]
    by_cases e : sl[j.toNat] = p.toNat
    · have : (sl[j.toNat]).toUInt64 = p := by rw [e]; simp
      simp [e]
    · have : ¬ (sl[j.toNat]).toUInt64 = p := fun q => e (by rw [← q]; simp; omega)
      simp [this, e, List.getElem?_eq_getElem c]
  · rw [ite_eq_right (fun q => c (hlt.1 q))]
    have : sl.drop j.toNat = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]

theorem SB.next {sq : Buf} {sl : List Nat} {sv j : UInt64} {i : Nat} (h : SB sq sl sv j)
    (hd : (sl.drop j.toNat).head? = some i) : SB sq sl sv (j + 1) ∧ sl.drop j.toNat = i :: sl.drop (j + 1).toNat := by
  have c : j.toNat < sl.length := by
    apply Classical.byContradiction; intro c
    have : sl.drop j.toNat = [] := List.drop_eq_nil_of_le (by omega)
    simp [this] at hd
  have hd' : sl.drop j.toNat = sl[j.toNat] :: sl.drop (j.toNat + 1) := List.drop_eq_getElem_cons c
  rw [hd'] at hd; simp only [List.head?_cons, Option.some.injEq] at hd
  exact ⟨⟨h.e, h.lt, h.len, by rw [h.j1]; omega⟩, by rw [hd', h.j1, hd]⟩

theorem SB.fin {sq : Buf} {sl : List Nat} {sv j : UInt64} (h : SB sq sl sv j) :
    (j + 1 == bsize sq) = decide (sl.drop j.toNat = []) := by
  have hj := h.j
  have : (j + 1 = bsize sq) ↔ j.toNat = sl.length := by rw [← UInt64.toNat_inj, h.j1, h.bs]; omega
  by_cases c : j.toNat = sl.length
  · simp [this.2 c, c]
  · have : ¬ (j + 1 = bsize sq) := fun q => c (this.1 q)
    have hne : sl.drop j.toNat ≠ [] := fun q => by
      have := congrArg List.length q; simp at this; omega
    simp [this, hne]

/-- no offsets: `LexesS` is `Lexes` -/
theorem lexesS_nil {n : Nat} {l : List UInt8} {t : List UInt64} (h : LexesS n [] l t) : Lexes l t := by
  generalize hs : ([] : List Nat) = s at h
  induction h with
  | nil => exact .nil
  | site _ _ _ => cases hs
  | cons _ hst _ ih => exact .cons hst (ih hs)

theorem lexes_S {n : Nat} {l : List UInt8} {t : List UInt64} (h : Lexes l t) : LexesS n [] l t := by
  induction h with
  | nil => exact .nil
  | cons hst _ ih => exact .cons (fun i hi => by simp at hi) hst ih

theorem s9_sound : ∀ (n : Nat) (x : List UInt8) (p : UInt64) (o t : Buf) (sq : Buf) (j : UInt64) (sl : List Nat)
    (sv : UInt64), SB sq sl sv j → x.length < 2 ^ 32 → p.toNat ≤ x.length →
    s9 n x p o sq j = t → t ≠ [] → ∃ t', LexesS x.length (sl.drop j.toNat) (x.drop p.toNat) t' ∧ t = o ++ t'
  | 0, x, p, o, t, sq, j, sl, sv, hw, hx, hp, h, ht => by
      exact absurd (by simpa [s9, bnew] using h.symm) ht
  | n + 1, x, p, o, t, sq, j, sl, sv, hw0, hx, hp, h, ht => by
      have hk := s4_kind x p hx hp
      simp only [s9] at h
      rw [hk, hw0.s44 p] at h
      by_cases hsite : (sl.drop j.toNat).head? = some p.toNat
      · rw [ite_eq_left (by simpa using hsite)] at h
        obtain ⟨hw1, hd1⟩ := hw0.next hsite
        obtain ⟨t', hL, ht'⟩ := s9_sound n x p _ t sq (j + 1) sl sv hw1 hx hp h ht
        refine ⟨13 :: t', ?_, by rw [ht', show q0 o 13 = o ++ [13] from rfl]; simp⟩
        rw [hd1]; exact LexesS.site (by simp; omega) hL
      rw [ite_eq_right (by simpa using hsite)] at h
      have hw := hw0
      rcases hdp : x.drop p.toNat with _ | ⟨c, r⟩
      · rw [hdp] at h
        have : kind [] = 91 := by simp [kind]
        simp only [this, hw.fin] at h
        simp at h
        by_cases he : sl.length ≤ j.toNat
        · rw [ite_eq_left he] at h; rw [List.drop_eq_nil_of_le he]; exact ⟨[], LexesS.nil, by simp [h]⟩
        · rw [ite_eq_right he] at h; exact absurd (by simpa [bnew] using h.symm) ht
      · rw [hdp] at h
        have NS : ∀ i, (sl.drop j.toNat).head? = some i → i + (c :: r).length ≠ x.length := fun i hi e => by
          have e2 : (c :: r).length = x.length - p.toNat := by rw [← hdp]; simp
          rw [e2] at e; exact hsite (by rw [hi]; congr 1; omega)
        have hl : p.toNat < x.length := by
          have := congrArg List.length hdp; simp at this; omega
        have hr : ∀ m, x.drop (p.toNat + m) = (c :: r).drop m := fun m => by rw [← hdp, List.drop_drop]
        have hlenc : (c :: r).length = x.length - p.toNat := by rw [← hdp]; simp
        have l10 : (10 : UInt64) = (10 : UInt8).toUInt64 := rfl
        have l93 : (93 : UInt64) = (93 : UInt8).toUInt64 := rfl
        have two : ∀ b : UInt8, r.head? = some b → (p + 2).toNat = p.toNat + 2 ∧ p.toNat + 2 ≤ x.length ∧
            x.drop (p.toNat + 2) = r.tail := fun b hb => by
          clear h
          cases r with
          | nil => simp at hb
          | cons a r' =>
            simp only [List.length_cons] at hlenc
            refine ⟨by rw [UInt64.toNat_add]; simp; omega, by omega, ?_⟩
            rw [hr 2]; simp
        rcases kind_spec c r with ⟨hk90, hst⟩ | ⟨hk94, -, hr0, hst⟩ | ⟨hk99, -, hr0, hst⟩ | ⟨hk95, -, hr0, hst⟩ | ⟨hk96, -, hr0, hst⟩ |
            ⟨hk88, hst⟩ | ⟨hk200, hst⟩ | ⟨e, he, hke, hst, hpre⟩ | ⟨hk5, hall, hst⟩ | hk0 | ⟨e, he, hke, hst⟩ | ⟨hk14, hst⟩ | ⟨hk92, hst⟩ | ⟨hk98, hst⟩ | ⟨hk97, hst⟩ | ⟨hk93, hst⟩
        · simp [hk90] at h
          have hp1 := inc_toNat (p := p) (n := x.length) hl hx
          obtain ⟨t', hL, ht'⟩ := s9_sound n x (p + 1) o t sq j sl sv hw hx (by omega) h ht
          rw [hp1, hr 1] at hL
          exact ⟨[] ++ t', LexesS.cons NS hst (by simpa using hL), by simpa using ht'⟩
        · simp [hk94] at h
          obtain ⟨hp2, hp2l, hr2⟩ := two 45 hr0
          rw [l10] at h
          obtain ⟨hq1, hq2⟩ := s12_drop x (p + 2) 10 hx (by omega)
          obtain ⟨t', hL, ht'⟩ := s9_sound n x _ o t sq j sl sv hw hx hq1 h ht
          rw [hq2, hp2, hr2] at hL
          exact ⟨[] ++ t', LexesS.cons NS hst hL, by simpa using ht'⟩
        · simp [hk99] at h
          obtain ⟨hp2, hp2l, hr2⟩ := two 62 hr0
          obtain ⟨t', hL, ht'⟩ := s9_sound n x _ _ t sq j sl sv hw hx (by omega) h ht
          rw [hp2, hr2] at hL
          have h17 : (17 : UInt64) &&& 255 = 17 := by decide
          exact ⟨[17] ++ t', LexesS.cons NS hst hL, by rw [ht', q0_eq, h17]; simp⟩
        · simp [s23, hk95] at h
          obtain ⟨hp2, hp2l, hr2⟩ := two 45 hr0
          have hlenr : r.length = x.length - p.toNat - 1 := by simp at hlenc; omega
          have e2 : rd x (p + 2) = (r.tail.getD 0 0).toUInt64 := by
            rw [rd_eq, hp2, ← hr2]; simp [List.getD_eq_getElem?_getD]
          simp only [e2] at h
          have h45 := head_getD r.tail 45 (by decide)
          have h33 := head_getD r.tail 33 (by decide)
          have nlit : ∀ (a k : UInt8), a ≠ k → ¬ a.toUInt64 = k.toUInt64 := fun a k hk e =>
            hk ((u64_lit a k).1 (by simp [e]))
          have l45 : (45 : UInt64) = (45 : UInt8).toUInt64 := rfl
          have l33 : (33 : UInt64) = (33 : UInt8).toUInt64 := rfl
          by_cases d45 : r.tail.getD 0 0 = 45
          · have y45 : (r.tail.getD 0 0).toUInt64 = 45 := by rw [d45]; rfl
            simp only [y45, ite_true] at h
            have dc : r.tail.head? = some 45 := h45.2 d45
            have hc : (r.tail.head? == some 45 || r.tail.head? == some 33) = true := by simp [dc]
            split at h
            · exact absurd (by simpa [bnew] using h.symm) ht
            rename_i hne
            split at h
            · exact absurd (by simpa [bnew] using h.symm) ht
            rename_i hne2
            obtain ⟨a2, r2, hrt⟩ : ∃ a2 r2, r.tail = a2 :: r2 := by
              cases hrt : r.tail with
              | nil => simp [hrt] at dc
              | cons a2 r2 => exact ⟨_, _, rfl⟩
            have hlx := congrArg List.length hr2; rw [hrt] at hlx; simp at hlx
            have hp3 : (p + 3).toNat = p.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
            have hr3 : x.drop (p.toNat + 3) = r.tail.tail := by
              rw [show p.toNat + 3 = p.toNat + 2 + 1 by omega, ← List.tail_drop, hr2]
            split at h
            · exact absurd (by simpa [bnew] using h.symm) ht
            rename_i hne3
            obtain ⟨-, q2⟩ := s15_sound _ x (p + 3) hx (by omega) hne
            obtain ⟨w1, w2⟩ := s11_sound _ x (p + 3) 0 hx (by omega) (by simp) hne3
            rw [hp3, hr3] at w2
            have hd := q2 r.length (by rw [hp3]; omega)
            rw [hp3, hr3] at hd
            split at h
            · rename_i hs17
              have hdn := s17_sound x _ 2 hx w1 (by simpa using hs17)
              simp at hdn
              obtain ⟨t', hL, ht'⟩ := s9_sound n x _ o t sq j sl sv hw hx w1 h ht
              refine ⟨[] ++ t', LexesS.cons NS (by rw [hst, ite_eq_left hc, hd]; simp at w2; simp [w2, dc, hdn]) hL, by simpa using ht'⟩
            · exact absurd (by simpa [bnew] using h.symm) ht
          by_cases d33 : r.tail.getD 0 0 = 33
          · have y33 : (r.tail.getD 0 0).toUInt64 = 33 := by rw [d33]; rfl
            simp (config := {decide := true}) only [y33, ite_true, ite_false] at h
            have dc : r.tail.head? = some 33 := h33.2 d33
            have hc : (r.tail.head? == some 45 || r.tail.head? == some 33) = true := by simp [dc]
            split at h
            · exact absurd (by simpa [bnew] using h.symm) ht
            rename_i hne
            split at h
            · exact absurd (by simpa [bnew] using h.symm) ht
            rename_i hne2
            obtain ⟨a2, r2, hrt⟩ : ∃ a2 r2, r.tail = a2 :: r2 := by
              cases hrt : r.tail with
              | nil => simp [hrt] at dc
              | cons a2 r2 => exact ⟨_, _, rfl⟩
            have hlx := congrArg List.length hr2; rw [hrt] at hlx; simp at hlx
            have hp3 : (p + 3).toNat = p.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
            have hr3 : x.drop (p.toNat + 3) = r.tail.tail := by
              rw [show p.toNat + 3 = p.toNat + 2 + 1 by omega, ← List.tail_drop, hr2]
            split at h
            · exact absurd (by simpa [bnew] using h.symm) ht
            rename_i hne3
            obtain ⟨-, q2⟩ := s15_sound _ x (p + 3) hx (by omega) hne
            obtain ⟨w1, w2⟩ := s11_sound _ x (p + 3) 0 hx (by omega) (by simp) hne3
            rw [hp3, hr3] at w2
            have hd := q2 r.length (by rw [hp3]; omega)
            rw [hp3, hr3] at hd
            split at h
            · rename_i hs24
              have hcn := s24_sound x _ hx w1 (by simpa using hs24)
              obtain ⟨t', hL, ht'⟩ := s9_sound n x _ o t sq j sl sv hw hx w1 h ht
              refine ⟨[] ++ t', LexesS.cons NS (by rw [hst, ite_eq_left hc, hd]; simp at w2; simp [w2, dc, hcn]) hL, by simpa using ht'⟩
            · exact absurd (by simpa [bnew] using h.symm) ht
          have n45 : ¬ (r.tail.getD 0 0).toUInt64 = 45 := by rw [l45]; exact nlit _ _ d45
          have n33 : ¬ (r.tail.getD 0 0).toUInt64 = 33 := by rw [l33]; exact nlit _ _ d33
          simp only [n45, n33, ite_false] at h
          have hc : ¬ (r.tail.head? == some 45 || r.tail.head? == some 33) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or]; exact ⟨fun e => d45 (h45.1 e), fun e => d33 (h33.1 e)⟩
          split at h
          · exact absurd (by simpa [bnew] using h.symm) ht
          split at h
          · exact absurd (by simpa [bnew] using h.symm) ht
          rename_i hne
          have hl3 : p.toNat + 3 ≤ x.length := by
            refine Decidable.byContradiction fun hc3 => ?_
            have hn : ¬ (p + 3 < len x) := by rw [lt_len hx, UInt64.toNat_add]; simp; omega
            exact hne (by generalize len' x = m; cases m <;> simp [s11, hn])
          have hp3 : (p + 3).toNat = p.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
          have hr3 : x.drop (p.toNat + 3) = r.tail.tail := by
            rw [show p.toNat + 3 = p.toNat + 2 + 1 by omega, ← List.tail_drop, hr2]
          obtain ⟨hq1, hq2⟩ := s11_sound _ x (p + 3) 0 hx (by omega) (by simp) hne
          rw [hp3, hr3] at hq2
          obtain ⟨t', hL, ht'⟩ := s9_sound n x _ o t sq j sl sv hw hx hq1 h ht
          have nd : (r.tail.head? == some 45) = false := by simpa using fun e => d45 (h45.1 e)
          have nd3 : (r.tail.head? == some 33) = false := by simpa using fun e => d33 (h33.1 e)
          refine ⟨[] ++ t', LexesS.cons NS (by
            rw [hst, ite_eq_right hc]; simp at hq2
            simp only [hq2, Option.bind_some, nd, nd3, Bool.false_and, Bool.false_eq_true, ite_false]) hL, by simpa using ht'⟩
        · simp [s23, hk96] at h
          obtain ⟨hp2, hp2l, hr2⟩ := two 91 hr0
          split at h
          · exact absurd (by simpa [bnew] using h.symm) ht
          rename_i hne
          split at h
          · rename_i hs17
            obtain ⟨hq1, hq2⟩ := s14_sound _ x (p + 2) 0 0 hx (by omega) (by omega) (by simp) (.inl rfl) hne
            have hdn := s17_sound x _ 1 hx hq1 (by simpa using hs17)
            simp at hdn
            rw [hp2, hr2] at hq2
            simp [nameAt] at hq2
            generalize hq : s14 (len' x) x (p + 2) 0 0 = q at *
            obtain ⟨t', hL, ht'⟩ := s9_sound n x _ o t sq j sl sv hw hx hq1 h ht
            exact ⟨[] ++ t', LexesS.cons NS (by rw [hst, hq2]; simp only [Option.bind_some, hdn, ↓reduceIte]) hL, by simpa using ht'⟩
          · exact absurd (by simpa [bnew] using h.symm) ht
        · -- a text
          simp [s23, hk88] at h
          have p1 := inc_toNat (p := p) (n := x.length) hl hx
          generalize hz : s92 (len' x) x (p + 1) (q0 o 88) = z at h
          obtain ⟨e, o1⟩ := z
          simp only at h
          by_cases he : e = 0
          · rw [ite_eq_left he] at h; exact absurd (by simpa [bnew] using h.symm) ht
          rw [ite_eq_right he] at h
          obtain ⟨w, t1, t2, t3⟩ := s92_sound x hx _ (p + 1) _ e o1 (by omega) hz he
          rw [p1, hr 1] at t1
          have t1 := text_fuel _ r.length r _ (by simpa using t1) (Nat.le_refl _)
          obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx t3 h ht
          refine ⟨(88 :: w) ++ t', LexesS.cons NS (by rw [hst, t1]; rfl) hL, ?_⟩
          rw [ht', t2, q0_eq, show (88 : UInt64) &&& 255 = 88 from rfl]; simp
        · -- a character constant
          simp [s23, hk200] at h
          have p1 := inc_toNat (p := p) (n := x.length) hl hx
          by_cases he : s95 x (s91 x (p + 1) 39) = 0
          · rw [ite_eq_left he] at h; exact absurd (by simpa [bnew] using h.symm) ht
          rw [ite_eq_right he] at h
          obtain ⟨b, t1, t2, t3, t4⟩ := s95_sound x hx (p + 1) (by omega) _ _ rfl rfl he
          rw [p1, hr 1] at t1
          obtain ⟨t', hL, ht'⟩ := s9_sound n x _ _ t sq j sl sv hw hx t3 h ht
          refine ⟨_ ++ t', LexesS.cons NS (by rw [hst]; simpa using t1) hL, ?_⟩
          have k0 : ∀ k : UInt64, (k = 3 ∨ k = 35) → k &&& 255 = k := by rintro k (rfl | rfl) <;> rfl
          have l8 : le8 (b.toUInt64).toNat = [b.toUInt64, 0, 0, 0, 0, 0, 0, 0] := by
            have : ∀ v : BitVec 8, le8 ((UInt8.ofBitVec v).toUInt64).toNat = [(UInt8.ofBitVec v).toUInt64, 0, 0, 0, 0, 0, 0, 0] := by decide
            exact this b.toBitVec
          rw [ht', q0_eq, q0_eq, q0_eq, s8_eq, q0_eq, q0_eq, t2, l8, k0 _ t4]; simp <;> decide
        · obtain ⟨h0, h5, h14, h90, h91, h256⟩ := op_props e he
          obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := op_props2 e he
          simp [s23, hke, h0, h5, h14, h90, h91, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10] at h
          rw [s5_op e he x p] at h
          have hfc : isW c = false := by
            obtain ⟨hne, hw0⟩ := op_first e he
            obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil hne
            rw [hb] at hpre hw0
            simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hpre
            rw [← hpre.1]; simpa using hw0
          rw [s0_first x p c r hdp, hfc] at h
          simp only [Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide, ite_self] at h
          have hpre' := (List.isPrefixOf_iff_prefix.1 hpre).length_le
          have hlen3 := op_len e he
          have hlenc : (c :: r).length = x.length - p.toNat := by rw [← hdp]; simp
          have hq : (p + e.1.length.toUInt64).toNat = p.toNat + e.1.length := by
            simp [UInt64.toNat_add]; omega
          obtain ⟨t', hL, ht'⟩ := s9_sound n x _ _ t sq j sl sv hw hx (by rw [hq]; omega) h ht
          rw [hq, hr] at hL
          refine ⟨[e.2] ++ t', LexesS.cons NS hst hL, ?_⟩
          rw [ht', q0_eq, (and255'.1 e he)]; simp
        · simp [hk5] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [s5_word x p 5 (Or.inl rfl)] at h
          generalize hed : s1 (len' x) x p = ee at *
          have hm : p.toNat ≤ ee.toNat := by omega
          split at h
          · rename_i h28
            have hbig := s28_sound (len' x) x p ee 0 hx wb2 hm (by unfold len'; omega) (by rw [wb4]; exact hall) (by simpa using h28)
            rw [wb4] at hbig
            rw [ite_eq_left (by simpa [numN] using hbig)] at hst
            have hv := s6_eq (len' x) x p ee 0 hx wb2 hm (by unfold len'; omega) (by rw [wb4]; exact hall)
            rw [wb4] at hv
            obtain ⟨t', hL, ht'⟩ := s9_sound n x ee _ t sq j sl sv hw hx wb2 h ht
            rw [wb3] at hL
            refine ⟨(5 :: le8 (numVal ((c :: r).takeWhile isW))) ++ t', LexesS.cons NS hst hL, ?_⟩
            rw [ht', s8_eq, q0_eq]
            have hnv : (s6 (len' x) x p ee 0).toNat = numVal ((c :: r).takeWhile isW) := by rw [hv]; simp [numVal]
            have h5' : (5 : UInt64) &&& 255 = 5 := by decide
            rw [hnv, h5']; simp
          · exact absurd (by simpa [bnew] using h.symm) ht
        · simp [hk0] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          generalize hed : s1 (len' x) x p = ee at *
          by_cases hb0 : s36 x p ee = 0
          · rw [ite_eq_left hb0] at h; exact absurd (by simpa [bnew] using h.symm) ht
          rw [ite_eq_right hb0] at h
          by_cases h34 : s34 (len' x) x (if s36 x p ee = 10 then p else p + 2) ee 0 (s36 x p ee) 1 = 1
          · rw [ite_eq_left h34] at h
            obtain ⟨hstep, hval⟩ := num_ok x p ee hx c r hdp wb1 wb2 wb4 hk0 hb0 h34
            obtain ⟨t', hL, ht'⟩ := s9_sound n x ee _ t sq j sl sv hw hx wb2 h ht
            rw [wb3] at hL
            refine ⟨_ ++ t', LexesS.cons NS hstep hL, ?_⟩
            have h5' : (5 : UInt64) &&& 255 = 5 := by decide
            rw [ht', s8_eq, q0_eq, hval, h5']; simp
          · rw [ite_eq_right h34] at h; exact absurd (by simpa [bnew] using h.symm) ht
        · obtain ⟨h0, h5, h14, h90, h91, h256⟩ := kw_props e he
          obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := kw_props2 e he
          simp [s23, hke, h0, h5, h14, h90, h91, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [s5_word x p e.2 (Or.inr (Or.inr ⟨e, he, rfl⟩))] at h
          obtain ⟨hwc, hst⟩ := hst
          rw [s0_first x p c r hdp, hwc] at h
          generalize hed : s1 (len' x) x p = ee at *
          by_cases r33 : (((c :: r).dropWhile isW).head? == some 33 || (((c :: r).dropWhile isW).head? == some 37 && pctW ((c :: r).takeWhile isW))) = true
          · have := s89_ok x p ee hx wb2 (by omega) (by rw [wb3, wb4]; exact r33)
            rw [this] at h; simp only [ite_true] at h; exact absurd (by simpa [bnew] using h.symm) ht
          have h89 : s89 x p ee ≠ 1 := fun e => ht (by rw [e] at h; simpa [bnew] using h.symm)
          rw [ite_eq_right h89] at h
          rw [ite_eq_right r33] at hst
          obtain ⟨t', hL, ht'⟩ := s9_sound n x ee _ t sq j sl sv hw hx wb2 h ht
          rw [wb3] at hL
          refine ⟨[e.2] ++ t', LexesS.cons NS hst hL, ?_⟩
          rw [ht', q0_eq, (and255'.2 e he)]; simp
        · simp [hk14] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [s5_word x p 14 (Or.inr (Or.inl rfl))] at h
          generalize hed : s1 (len' x) x p = ee at *
          by_cases r33 : (((c :: r).dropWhile isW).head? == some 33 || (((c :: r).dropWhile isW).head? == some 37 && pctW ((c :: r).takeWhile isW))) = true
          · have := s89_ok x p ee hx wb2 (by omega) (by rw [wb3, wb4]; exact r33)
            rw [this] at h; simp only [ite_true] at h; exact absurd (by simpa [bnew] using h.symm) ht
          have h89 : s89 x p ee ≠ 1 := fun e => ht (by rw [e] at h; simpa [bnew] using h.symm)
          rw [ite_eq_right h89] at h
          have hm : p.toNat ≤ ee.toNat := by omega
          -- C rejects a reserved word (s84 ≠ 0); otherwise the spec's step is the identifier
          have h84 : s84 x p ee = 0 := by
            refine Decidable.byContradiction fun hne => ht ?_
            rw [← h]; simp [hne, bnew]
          simp only [h84, ↓reduceIte] at h
          have hst := hst (by
            have := KwRes.s84_res x p ee hx wb2 hm h84
            rwa [wb4] at this)
          rw [ite_eq_right r33] at hst
          have hv := s7_eq (len' x) x p ee (q0 o 14) hx wb2 hm (by unfold len'; omega)
          rw [wb4] at hv
          rw [hv] at h
          obtain ⟨t', hL, ht'⟩ := s9_sound n x ee _ t sq j sl sv hw hx wb2 h ht
          rw [wb3] at hL
          refine ⟨(14 :: (((c :: r).takeWhile isW).flatMap fun b => [1, b.toUInt64]) ++ [0]) ++ t', LexesS.cons NS hst hL, ?_⟩
          rw [ht', q0_eq]
          have h14' : (14 : UInt64) &&& 255 = 14 := by decide
          rw [h14']; simp
        · simp [s23, hk92] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [show s5 x p 92 = s1 (len' x) x p by simp [s5]] at h
          generalize hq : s1 (len' x) x p = q at *
          generalize ha : s13 (len' x) x q = a at h
          generalize hb : s1 (len' x) x a = b at h
          generalize he : s13 (len' x) x b = e at h
          split at h
          · rename_i h22
            obtain ⟨z1, z2, z3, z4⟩ := s22_sound x q a b e 92 0 hx wb2 ha.symm hb.symm he.symm (by decide) (by simpa using h22)
            rw [wb3] at z4
            rw [z4] at hst
            simp only [Option.map_some] at hst
            split at h
            · rename_i hab
              have hab' : a = b := by simpa using hab
              obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx z3 h ht
              refine ⟨scopeTok true ((x.drop a.toNat).take (b.toNat - a.toNat)) ++ t', LexesS.cons NS hst hL, ?_⟩
              rw [ht', q0_eq]; subst hab'; simp (config := {decide := true}) [scopeTok]
            · rename_i hab
              have hab' : a ≠ b := by simpa using hab
              have hlt : a.toNat < b.toNat := by
                have : a.toNat ≠ b.toNat := fun e0 => hab' (UInt64.toNat.inj e0)
                omega
              have hne : (x.drop a.toNat).take (b.toNat - a.toNat) ≠ [] := by
                intro e0; have := congrArg List.length e0; simp at this; omega
              have hv := s7_eq (len' x) x a b (q0 (q0 o 48) 14) hx z2 z1 (by unfold len'; omega)
              rw [show (k0 + 48 : UInt64) = 48 from rfl, hv] at h
              obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx z3 h ht
              refine ⟨scopeTok true ((x.drop a.toNat).take (b.toNat - a.toNat)) ++ t', LexesS.cons NS hst hL, ?_⟩
              rw [ht', q0_eq, q0_eq]; simp (config := {decide := true}) [scopeTok, hne]
          · exact absurd (by simpa [bnew] using h.symm) ht
        · simp [s23, hk98] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [show s5 x p 98 = s1 (len' x) x p by simp [s5]] at h
          generalize hq : s1 (len' x) x p = q at *
          generalize ha : s13 (len' x) x q = a at h
          generalize hb : s1 (len' x) x a = b at h
          generalize he : s13 (len' x) x b = e at h
          split at h
          · rename_i h22
            obtain ⟨z1, z2, z3, z4⟩ := s22_sound x q a b e 98 1 hx wb2 ha.symm hb.symm he.symm (by decide) (by simpa using h22)
            rw [wb3] at z4
            rw [z4] at hst
            simp only [Option.map_some] at hst
            split at h
            · rename_i hab
              have hab' : a = b := by simpa using hab
              obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx z3 h ht
              refine ⟨scopeTok true ((x.drop a.toNat).take (b.toNat - a.toNat)) ++ t', LexesS.cons NS hst hL, ?_⟩
              rw [ht', q0_eq]; subst hab'; simp (config := {decide := true}) [scopeTok]
            · rename_i hab
              have hab' : a ≠ b := by simpa using hab
              have hlt : a.toNat < b.toNat := by
                have : a.toNat ≠ b.toNat := fun e0 => hab' (UInt64.toNat.inj e0)
                omega
              have hne : (x.drop a.toNat).take (b.toNat - a.toNat) ≠ [] := by
                intro e0; have := congrArg List.length e0; simp at this; omega
              have hv := s7_eq (len' x) x a b (q0 (q0 o 48) 14) hx z2 z1 (by unfold len'; omega)
              rw [show (k0 + 48 : UInt64) = 48 from rfl, hv] at h
              obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx z3 h ht
              refine ⟨scopeTok true ((x.drop a.toNat).take (b.toNat - a.toNat)) ++ t', LexesS.cons NS hst hL, ?_⟩
              rw [ht', q0_eq, q0_eq]; simp (config := {decide := true}) [scopeTok, hne]
          · exact absurd (by simpa [bnew] using h.symm) ht
        · simp [s23, hk97] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [show s5 x p 97 = s1 (len' x) x p by simp [s5]] at h
          generalize hq : s1 (len' x) x p = q at *
          generalize ha : s13 (len' x) x q = a at h
          generalize hb : s1 (len' x) x a = b at h
          generalize he : s13 (len' x) x b = e at h
          split at h
          · rename_i h22
            obtain ⟨z1, z2, z3, z4⟩ := s22_sound x q a b e 97 2 hx wb2 ha.symm hb.symm he.symm (by decide) (by simpa using h22)
            rw [wb3] at z4
            rw [z4] at hst
            simp only [Option.map_some] at hst
            split at h
            · rename_i hab
              have hab' : a = b := by simpa using hab
              obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx z3 h ht
              refine ⟨scopeTok false ((x.drop a.toNat).take (b.toNat - a.toNat)) ++ t', LexesS.cons NS hst hL, ?_⟩
              rw [ht', q0_eq]; subst hab'; simp (config := {decide := true}) [scopeTok]
            · rename_i hab
              have hab' : a ≠ b := by simpa using hab
              have hlt : a.toNat < b.toNat := by
                have : a.toNat ≠ b.toNat := fun e0 => hab' (UInt64.toNat.inj e0)
                omega
              have hne : (x.drop a.toNat).take (b.toNat - a.toNat) ≠ [] := by
                intro e0; have := congrArg List.length e0; simp at this; omega
              have hv := s7_eq (len' x) x a b (q0 (q0 o 49) 14) hx z2 z1 (by unfold len'; omega)
              rw [hv] at h
              obtain ⟨t', hL, ht'⟩ := s9_sound n x e _ t sq j sl sv hw hx z3 h ht
              refine ⟨scopeTok false ((x.drop a.toNat).take (b.toNat - a.toNat)) ++ t', LexesS.cons NS hst hL, ?_⟩
              rw [ht', q0_eq, q0_eq]; simp (config := {decide := true}) [scopeTok, hne]
          · exact absurd (by simpa [bnew] using h.symm) ht
        · simp [s23, hk93] at h
          obtain ⟨wb1, wb2, wb3, wb4⟩ := word_end x p hx c r hdp
          rw [s5_93] at h
          split at h
          · rename_i hs17
            have hdn := s17_sound x _ 0 hx wb2 (by simpa using hs17)
            simp at hdn
            rw [wb3] at hdn
            obtain ⟨t', hL, ht'⟩ := s9_sound n x _ o t sq j sl sv hw hx wb2 h ht
            rw [wb3] at hL
            exact ⟨[] ++ t', LexesS.cons NS (by rw [hst, ite_eq_left hdn]) hL, by simpa using ht'⟩
          · exact absurd (by simpa [bnew] using h.symm) ht

/-- Raw lexer soundness: if `C.s43` returns a nonempty buffer, the input lexes to exactly that buffer
(`Lexes` = Nano/Lexer/Lex2Spec.lean; inputs under 2^32 bytes).  The lexer the driver calls is `C.s10`
(`s10_sound`, Nano/Lexer/NlSound.lean). -/
theorem s43_sound (x : List UInt8) (hx : x.length < 2 ^ 32) (t : Buf) (h : s43 x = t) (ht : t ≠ []) :
    Lexes x t := by
  obtain ⟨t', hL, e⟩ := s9_sound 16777216 x 0 bnew t (bpush bnew 0) 0 [] 0
    ⟨rfl, fun _ hi => by simp at hi, by simp, by simp⟩ hx (by simp) h ht
  simp only [bnew, List.nil_append] at e
  subst e; exact lexesS_nil (by simpa using hL)

/-- sanity (non-vacuity of the spec): `def x` lexes to `1, 14 (1,'x') 0`. -/
example : Lexes [100, 101, 102, 32, 120] [1, 14, 1, 120, 0] :=
  Lexes.cons (e := [1]) (r := [32, 120]) (by decide)
    (Lexes.cons (e := []) (r := [120]) (by decide)
      (Lexes.cons (e := [14, 1, 120, 0]) (r := []) (by decide) Lexes.nil))

end LexSpec

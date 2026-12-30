/- Nano/Lexer/DsSound: the match desugaring stage `C.t10` (Nano/Lexer/Dsg.lean) meets its specification
`DsSpec.ds` (Nano/Lexer/DsSpec.lean): the parts `t20_sound` (match desugaring), `t19_sound` / `t16_sound` (scope frame);
`t50_sound` (frame, pipeline pass, condition stage, match: `DsSpec.dsM`) is in Nano/Lexer/PipeSound.lean, `t10_sound` in WildSound.lean. -/
import Nano.Lexer.Dsg
import Nano.Lexer.DsSpec
import Nano.Base.BufLemmas
namespace DsSpec
open C

/-! ### buffers below 2^24 words -/

theorem bsize_toNat {t : Buf} (h : t.length < 16777216) : (bsize t).toNat = t.length := by
  simp [bsize]; omega

theorem lt_bsize {t : Buf} {p : UInt64} (h : t.length < 16777216) : p < bsize t ↔ p.toNat < t.length := by
  rw [UInt64.lt_iff_toNat_lt, bsize_toNat h]

theorem addU {p k : UInt64} (hp : p.toNat < 16777216) (hk : k.toNat < 16777216) : (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add]; omega

theorem add1 {p : UInt64} (hp : p.toNat < 16777216) : (p + 1).toNat = p.toNat + 1 := addU (k := 1) hp (by decide)
theorem add2 {p : UInt64} (hp : p.toNat < 16777216) : (p + 2).toNat = p.toNat + 2 := addU (k := 2) hp (by decide)
theorem add8 {p : UInt64} (hp : p.toNat < 16777216) : (p + 8).toNat = p.toNat + 8 := addU (k := 8) hp (by decide)
theorem add9 {p : UInt64} (hp : p.toNat < 16777216) : (p + 9).toNat = p.toNat + 9 := addU (k := 9) hp (by decide)
theorem add10 {p : UInt64} (hp : p.toNat < 16777216) : (p + 10).toNat = p.toNat + 10 := addU (k := 10) hp (by decide)

theorem drop_cons' {x : List UInt64} {n : Nat} (h : n < x.length) : x.drop n = x.getD n 0 :: x.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [List.getD_eq_getElem?_getD, h]

theorem getD_none {x : List UInt64} {n : Nat} (h : x.length ≤ n) : x.getD n 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- the words `[i, e)` -/
def slice (t : Buf) (i e : Nat) : List UInt64 := (t.drop i).take (e - i)

theorem slice_app {t : Buf} {i e : Nat} (h1 : i ≤ e) : t.drop i = slice t i e ++ t.drop e := by
  unfold slice
  have : t.drop e = (t.drop i).drop (e - i) := by rw [List.drop_drop]; congr 1; omega
  rw [this, List.take_append_drop]

theorem slice_len {t : Buf} {i e : Nat} (h1 : i ≤ e) (h2 : e ≤ t.length) : (slice t i e).length = e - i := by
  unfold slice; simp; omega

/-! ### identifiers and tokens (t1, t0) -/

theorem t1_sound : ∀ (n : Nat) (t : Buf) (j : UInt64), t.length < 16777216 → j.toNat ≤ t.length → t1 n t j ≠ 0 →
    j.toNat < (t1 n t j).toNat ∧ (t1 n t j).toNat ≤ t.length ∧
    identTok (t.drop j.toNat) = some (slice t j.toNat (t1 n t j).toNat, t.drop (t1 n t j).toNat)
  | 0, t, j, _, _, h => by simp [t1] at h
  | n + 1, t, j, ht, hj, h => by
    have hlt : j < bsize t := by
      cases Decidable.em (j < bsize t) with
      | inl h' => exact h'
      | inr hc => simp only [t1, ite_eq_right hc] at h; exact absurd rfl h
    have hl : j.toNat < t.length := (lt_bsize ht).1 hlt
    have hs : t1 (n + 1) t j = if bget t j == 0 then j + 1 else if bget t j == 1 then
        (if j + 1 < bsize t then t1 n t (j + 2) else 0) else 0 := by simp only [t1, ite_eq_left hlt]
    rw [hs] at h ⊢
    rw [drop_cons' hl, BufL.bget_eq_getD] at *
    by_cases h0 : t.getD j.toNat 0 = 0
    · simp only [h0, beq_self_eq_true, ite_true]
      rw [add1 (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      simp only [identTok, slice]
      rw [drop_cons' hl, h0]; simp
    · have h0' : (t.getD j.toNat 0 == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ite_false] at h ⊢
      by_cases h1 : t.getD j.toNat 0 = 1
      · simp only [h1, beq_self_eq_true, ite_true] at h ⊢
        by_cases hlt1 : j + 1 < bsize t
        · rw [ite_eq_left hlt1] at h ⊢
          have hl1 : j.toNat + 1 < t.length := by rw [← add1 (by omega)]; exact (lt_bsize ht).1 hlt1
          have IH := t1_sound n t (j + 2) ht (by rw [add2 (by omega)]; omega) h
          rw [add2 (by omega)] at IH
          obtain ⟨a1, a2, a3⟩ := IH
          refine ⟨by omega, a2, ?_⟩
          rw [drop_cons' hl1]
          simp only [identTok]
          rw [show j.toNat + 1 + 1 = j.toNat + 2 by omega, a3]
          simp only [Option.map_some]
          congr 2
          unfold slice
          rw [drop_cons' hl, drop_cons' hl1, h1]
          rw [show (t1 n t (j + 2)).toNat - j.toNat = ((t1 n t (j + 2)).toNat - (j.toNat + 2)) + 1 + 1 by omega]
          simp [show j.toNat + 1 + 1 = j.toNat + 2 by omega]
        · rw [ite_eq_right hlt1] at h; exact absurd rfl h
      · have h1' : (t.getD j.toNat 0 == 1) = false := by simpa using h1
        simp only [h1', Bool.false_eq_true, ite_false] at h; exact absurd rfl h

theorem t0_sound (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hi : i.toNat < t.length) (h : t0 t i ≠ 0) :
    i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧
    splitTok (t.drop i.toNat) = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) := by
  have hd := drop_cons' hi
  unfold t0 at h ⊢
  rw [BufL.bget_eq_getD] at h ⊢
  generalize hk : t.getD i.toNat 0 = k at hd h ⊢
  rw [hd]
  by_cases k5 : k = 5
  · subst k5
    simp only [beq_self_eq_true, ite_true] at h ⊢
    by_cases h8 : i + 8 < bsize t
    · rw [ite_eq_left h8]
      have h8' : i.toNat + 8 < t.length := by
        have := (lt_bsize ht).1 h8; rw [add8 (by omega)] at this; exact this
      have e9 : (i + 9).toNat = i.toNat + 9 := add9 (by omega)
      rw [e9]
      refine ⟨by omega, by omega, ?_⟩
      simp only [splitTok, ite_true, List.length_drop]
      rw [ite_eq_left (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · simp only [slice, show i.toNat + 9 - i.toNat = 8 + 1 by omega]
        rw [hd]; simp
      · rw [List.drop_drop]
    · rw [ite_eq_right h8] at h; exact absurd rfl h
  · have k5' : (k == 5) = false := by simpa using k5
    simp only [k5', Bool.false_eq_true, ite_false] at h ⊢
    by_cases k14 : k = 14
    · subst k14
      simp only [beq_self_eq_true, ite_true] at h ⊢
      have hi1 := add1 (p := i) (by omega)
      obtain ⟨a1, a2, a3⟩ := t1_sound _ t (i + 1) ht (by omega) h
      rw [hi1] at a1 a3
      refine ⟨by omega, a2, ?_⟩
      simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, a3, Option.map_some]
      congr 2
      simp only [slice]
      rw [hd, show (t1 16777216 t (i + 1)).toNat - i.toNat = ((t1 16777216 t (i + 1)).toNat - (i.toNat + 1)) + 1 by omega]
      simp
    · have k14' : (k == 14) = false := by simpa using k14
      simp only [k14', Bool.false_eq_true, ite_false]
      rw [add1 (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      simp only [splitTok, k5, k14, ite_false]
      simp only [slice, show i.toNat + 1 - i.toNat = 1 by omega]
      rw [hd]; simp

/-! ### the word tests (t2 `match`, t3 `with`, t4 `_`) -/

/-- the `k` words from `i`, read one by one -/
theorem take_getD : ∀ (k : Nat) (t : Buf) (i : Nat), i + k ≤ t.length →
    (t.drop i).take k = (List.range k).map (fun j => t.getD (i + j) 0)
  | 0, t, i, _ => by simp
  | k + 1, t, i, h => by
    rw [drop_cons' (by omega), List.take_succ_cons, take_getD k t (i + 1) (by omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left; intro j _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

def ch12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : UInt64) : UInt64 := if b0 == 14 then if b1 == 1 then if b2 == 109 then if b3 == 1 then if b4 == 97 then if b5 == 1 then if b6 == 116 then if b7 == 1 then if b8 == 99 then if b9 == 1 then if b10 == 104 then if b11 == 0 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0

theorem ch12_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : UInt64) : ch12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 = if [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] = MATCH then 1 else 0 := by
  unfold ch12
  simp only [MATCH, List.cons.injEq, and_true]
  by_cases h0 : b0 = 14
  · subst h0
    by_cases h1 : b1 = 1
    · subst h1
      by_cases h2 : b2 = 109
      · subst h2
        by_cases h3 : b3 = 1
        · subst h3
          by_cases h4 : b4 = 97
          · subst h4
            by_cases h5 : b5 = 1
            · subst h5
              by_cases h6 : b6 = 116
              · subst h6
                by_cases h7 : b7 = 1
                · subst h7
                  by_cases h8 : b8 = 99
                  · subst h8
                    by_cases h9 : b9 = 1
                    · subst h9
                      by_cases h10 : b10 = 104
                      · subst h10
                        by_cases h11 : b11 = 0
                        · subst h11
                          simp
                        · simp [h11]
                      · simp [h10]
                    · simp [h9]
                  · simp [h8]
                · simp [h7]
              · simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp [h0]
theorem t2_def (t : Buf) (i e : UInt64) : t2 t i e = if e == i + 12 then ch12 (bget t i) (bget t (i + 1)) (bget t (i + 2)) (bget t (i + 3)) (bget t (i + 4)) (bget t (i + 5)) (bget t (i + 6)) (bget t (i + 7)) (bget t (i + 8)) (bget t (i + 9)) (bget t (i + 10)) (bget t (i + 11)) else 0 := rfl

def ch10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : UInt64) : UInt64 := if b0 == 14 then if b1 == 1 then if b2 == 119 then if b3 == 1 then if b4 == 105 then if b5 == 1 then if b6 == 116 then if b7 == 1 then if b8 == 104 then if b9 == 0 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0

theorem ch10_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : UInt64) : ch10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = if [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = WITH then 1 else 0 := by
  unfold ch10
  simp only [WITH, List.cons.injEq, and_true]
  by_cases h0 : b0 = 14
  · subst h0
    by_cases h1 : b1 = 1
    · subst h1
      by_cases h2 : b2 = 119
      · subst h2
        by_cases h3 : b3 = 1
        · subst h3
          by_cases h4 : b4 = 105
          · subst h4
            by_cases h5 : b5 = 1
            · subst h5
              by_cases h6 : b6 = 116
              · subst h6
                by_cases h7 : b7 = 1
                · subst h7
                  by_cases h8 : b8 = 104
                  · subst h8
                    by_cases h9 : b9 = 0
                    · subst h9
                      simp
                    · simp [h9]
                  · simp [h8]
                · simp [h7]
              · simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp [h0]
theorem t3_def (t : Buf) (i e : UInt64) : t3 t i e = if e == i + 10 then ch10 (bget t i) (bget t (i + 1)) (bget t (i + 2)) (bget t (i + 3)) (bget t (i + 4)) (bget t (i + 5)) (bget t (i + 6)) (bget t (i + 7)) (bget t (i + 8)) (bget t (i + 9)) else 0 := rfl

def ch4 (b0 b1 b2 b3 : UInt64) : UInt64 := if b0 == 14 then if b1 == 1 then if b2 == 95 then if b3 == 0 then 1 else 0 else 0 else 0 else 0

theorem ch4_eq (b0 b1 b2 b3 : UInt64) : ch4 b0 b1 b2 b3 = if [b0, b1, b2, b3] = WILD then 1 else 0 := by
  unfold ch4
  simp only [WILD, List.cons.injEq, and_true]
  by_cases h0 : b0 = 14
  · subst h0
    by_cases h1 : b1 = 1
    · subst h1
      by_cases h2 : b2 = 95
      · subst h2
        by_cases h3 : b3 = 0
        · subst h3
          simp
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp [h0]
theorem t4_def (t : Buf) (i e : UInt64) : t4 t i e = if e == i + 4 then ch4 (bget t i) (bget t (i + 1)) (bget t (i + 2)) (bget t (i + 3)) else 0 := rfl

theorem t2_eq (t : Buf) (i e : UInt64) (ht : t.length < 16777216) (hie : i.toNat < e.toNat) (he : e.toNat ≤ t.length) :
    t2 t i e = if slice t i.toNat e.toNat = MATCH then 1 else 0 := by
  rw [t2_def]
  by_cases h : e = i + 12
  · subst h
    have en : (i + 12).toNat = i.toNat + 12 := by rw [addU (k := 12) (by omega) (by decide)]; rfl
    simp only [beq_self_eq_true, ite_true, ch12_eq]
    have r1 : bget t (i + 1) = t.getD (i.toNat + 1) 0 := by rw [BufL.bget_eq_getD, addU (k := 1) (by omega) (by decide)]; rfl
    have r2 : bget t (i + 2) = t.getD (i.toNat + 2) 0 := by rw [BufL.bget_eq_getD, addU (k := 2) (by omega) (by decide)]; rfl
    have r3 : bget t (i + 3) = t.getD (i.toNat + 3) 0 := by rw [BufL.bget_eq_getD, addU (k := 3) (by omega) (by decide)]; rfl
    have r4 : bget t (i + 4) = t.getD (i.toNat + 4) 0 := by rw [BufL.bget_eq_getD, addU (k := 4) (by omega) (by decide)]; rfl
    have r5 : bget t (i + 5) = t.getD (i.toNat + 5) 0 := by rw [BufL.bget_eq_getD, addU (k := 5) (by omega) (by decide)]; rfl
    have r6 : bget t (i + 6) = t.getD (i.toNat + 6) 0 := by rw [BufL.bget_eq_getD, addU (k := 6) (by omega) (by decide)]; rfl
    have r7 : bget t (i + 7) = t.getD (i.toNat + 7) 0 := by rw [BufL.bget_eq_getD, addU (k := 7) (by omega) (by decide)]; rfl
    have r8 : bget t (i + 8) = t.getD (i.toNat + 8) 0 := by rw [BufL.bget_eq_getD, addU (k := 8) (by omega) (by decide)]; rfl
    have r9 : bget t (i + 9) = t.getD (i.toNat + 9) 0 := by rw [BufL.bget_eq_getD, addU (k := 9) (by omega) (by decide)]; rfl
    have r10 : bget t (i + 10) = t.getD (i.toNat + 10) 0 := by rw [BufL.bget_eq_getD, addU (k := 10) (by omega) (by decide)]; rfl
    have r11 : bget t (i + 11) = t.getD (i.toNat + 11) 0 := by rw [BufL.bget_eq_getD, addU (k := 11) (by omega) (by decide)]; rfl
    have hs : slice t i.toNat (i + 12).toNat = [t.getD i.toNat 0, t.getD (i.toNat + 1) 0, t.getD (i.toNat + 2) 0, t.getD (i.toNat + 3) 0, t.getD (i.toNat + 4) 0, t.getD (i.toNat + 5) 0, t.getD (i.toNat + 6) 0, t.getD (i.toNat + 7) 0, t.getD (i.toNat + 8) 0, t.getD (i.toNat + 9) 0, t.getD (i.toNat + 10) 0, t.getD (i.toNat + 11) 0] := by
      rw [en]; simp only [slice, show i.toNat + 12 - i.toNat = 12 by omega]
      rw [take_getD 12 t i.toNat (by rw [en] at he; exact he)]
      simp [List.range_succ]
    rw [hs, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, BufL.bget_eq_getD]
  · have h' : (e == i + 12) = false := by simpa using h
    rw [ite_eq_right (by simp [h'])]
    rw [ite_eq_right]
    intro hs
    have := congrArg List.length hs
    rw [slice_len (by omega) he] at this
    simp [MATCH] at this
    apply h; apply UInt64.toNat_inj.1
    rw [addU (k := 12) (by omega) (by decide)]; simp; omega

theorem t3_eq (t : Buf) (i e : UInt64) (ht : t.length < 16777216) (hie : i.toNat < e.toNat) (he : e.toNat ≤ t.length) :
    t3 t i e = if slice t i.toNat e.toNat = WITH then 1 else 0 := by
  rw [t3_def]
  by_cases h : e = i + 10
  · subst h
    have en : (i + 10).toNat = i.toNat + 10 := by rw [addU (k := 10) (by omega) (by decide)]; rfl
    simp only [beq_self_eq_true, ite_true, ch10_eq]
    have r1 : bget t (i + 1) = t.getD (i.toNat + 1) 0 := by rw [BufL.bget_eq_getD, addU (k := 1) (by omega) (by decide)]; rfl
    have r2 : bget t (i + 2) = t.getD (i.toNat + 2) 0 := by rw [BufL.bget_eq_getD, addU (k := 2) (by omega) (by decide)]; rfl
    have r3 : bget t (i + 3) = t.getD (i.toNat + 3) 0 := by rw [BufL.bget_eq_getD, addU (k := 3) (by omega) (by decide)]; rfl
    have r4 : bget t (i + 4) = t.getD (i.toNat + 4) 0 := by rw [BufL.bget_eq_getD, addU (k := 4) (by omega) (by decide)]; rfl
    have r5 : bget t (i + 5) = t.getD (i.toNat + 5) 0 := by rw [BufL.bget_eq_getD, addU (k := 5) (by omega) (by decide)]; rfl
    have r6 : bget t (i + 6) = t.getD (i.toNat + 6) 0 := by rw [BufL.bget_eq_getD, addU (k := 6) (by omega) (by decide)]; rfl
    have r7 : bget t (i + 7) = t.getD (i.toNat + 7) 0 := by rw [BufL.bget_eq_getD, addU (k := 7) (by omega) (by decide)]; rfl
    have r8 : bget t (i + 8) = t.getD (i.toNat + 8) 0 := by rw [BufL.bget_eq_getD, addU (k := 8) (by omega) (by decide)]; rfl
    have r9 : bget t (i + 9) = t.getD (i.toNat + 9) 0 := by rw [BufL.bget_eq_getD, addU (k := 9) (by omega) (by decide)]; rfl
    have hs : slice t i.toNat (i + 10).toNat = [t.getD i.toNat 0, t.getD (i.toNat + 1) 0, t.getD (i.toNat + 2) 0, t.getD (i.toNat + 3) 0, t.getD (i.toNat + 4) 0, t.getD (i.toNat + 5) 0, t.getD (i.toNat + 6) 0, t.getD (i.toNat + 7) 0, t.getD (i.toNat + 8) 0, t.getD (i.toNat + 9) 0] := by
      rw [en]; simp only [slice, show i.toNat + 10 - i.toNat = 10 by omega]
      rw [take_getD 10 t i.toNat (by rw [en] at he; exact he)]
      simp [List.range_succ]
    rw [hs, r1, r2, r3, r4, r5, r6, r7, r8, r9, BufL.bget_eq_getD]
  · have h' : (e == i + 10) = false := by simpa using h
    rw [ite_eq_right (by simp [h'])]
    rw [ite_eq_right]
    intro hs
    have := congrArg List.length hs
    rw [slice_len (by omega) he] at this
    simp [WITH] at this
    apply h; apply UInt64.toNat_inj.1
    rw [addU (k := 10) (by omega) (by decide)]; simp; omega

theorem t4_eq (t : Buf) (i e : UInt64) (ht : t.length < 16777216) (hie : i.toNat < e.toNat) (he : e.toNat ≤ t.length) :
    t4 t i e = if slice t i.toNat e.toNat = WILD then 1 else 0 := by
  rw [t4_def]
  by_cases h : e = i + 4
  · subst h
    have en : (i + 4).toNat = i.toNat + 4 := by rw [addU (k := 4) (by omega) (by decide)]; rfl
    simp only [beq_self_eq_true, ite_true, ch4_eq]
    have r1 : bget t (i + 1) = t.getD (i.toNat + 1) 0 := by rw [BufL.bget_eq_getD, addU (k := 1) (by omega) (by decide)]; rfl
    have r2 : bget t (i + 2) = t.getD (i.toNat + 2) 0 := by rw [BufL.bget_eq_getD, addU (k := 2) (by omega) (by decide)]; rfl
    have r3 : bget t (i + 3) = t.getD (i.toNat + 3) 0 := by rw [BufL.bget_eq_getD, addU (k := 3) (by omega) (by decide)]; rfl
    have hs : slice t i.toNat (i + 4).toNat = [t.getD i.toNat 0, t.getD (i.toNat + 1) 0, t.getD (i.toNat + 2) 0, t.getD (i.toNat + 3) 0] := by
      rw [en]; simp only [slice, show i.toNat + 4 - i.toNat = 4 by omega]
      rw [take_getD 4 t i.toNat (by rw [en] at he; exact he)]
      simp [List.range_succ]
    rw [hs, r1, r2, r3, BufL.bget_eq_getD]
  · have h' : (e == i + 4) = false := by simpa using h
    rw [ite_eq_right (by simp [h'])]
    rw [ite_eq_right]
    intro hs
    have := congrArg List.length hs
    rw [slice_len (by omega) he] at this
    simp [WILD] at this
    apply h; apply UInt64.toNat_inj.1
    rw [addU (k := 4) (by omega) (by decide)]; simp; omega

end DsSpec

namespace DsSpec
open C

/-! ### emitting (t5, t6) and the packed arm result -/

theorem t5_eq (o : Buf) : t5 o = o ++ MU := by simp [t5, bpush, MU]

theorem t6_eq : ∀ (n : Nat) (t : Buf) (a b : UInt64) (o : Buf), t.length < 16777216 → b.toNat ≤ t.length →
    a.toNat ≤ b.toNat → b.toNat - a.toNat ≤ n → t6 n t a b o = o ++ slice t a.toNat b.toNat
  | 0, t, a, b, o, _, _, hab, hn => by
    have : b.toNat = a.toNat := by omega
    simp [t6, slice, this]
  | n + 1, t, a, b, o, ht, hb, hab, hn => by
    simp only [t6]
    by_cases hlt : a < b
    · have hl : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.1 hlt
      rw [ite_eq_left hlt, t6_eq n t (a + 1) b _ ht hb (by rw [add1 (by omega)]; omega) (by rw [add1 (by omega)]; omega)]
      rw [add1 (by omega)]
      simp only [slice, bpush, BufL.bget_eq_getD, List.append_assoc, List.singleton_append]
      congr 1
      have hd := drop_cons' (x := t) (n := a.toNat) (by omega)
      rw [show b.toNat - a.toNat = (b.toNat - (a.toNat + 1)) + 1 by omega, hd]
      simp
    · have : b.toNat = a.toNat := by have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
      rw [ite_eq_right hlt]; simp [slice, this]

theorem qdec (x c : UInt64) (hx : x.toNat < 16777216) (hc : c.toNat < 4) :
    (x * 4 + c) >>> 2 = x ∧ (x * 4 + c) &&& 3 = c := by
  have hm : (x * 4 + c).toNat = x.toNat * 4 + c.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  constructor
  · apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftRight, hm]; simp [Nat.shiftRight_eq_div_pow]; omega
  · apply UInt64.toNat_inj.1
    rw [UInt64.toNat_and, hm]
    have : (3 : UInt64).toNat = 2 ^ 2 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega

/-! ### the first word of a token -/

theorem slice_head (t : Buf) (i e : Nat) (h1 : i < e) (h2 : e ≤ t.length) :
    (slice t i e).head? = some (t.getD i 0) := by
  simp only [slice]; rw [drop_cons' (by omega), show e - i = (e - (i + 1)) + 1 by omega]; simp

theorem t0_one (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hi : i.toNat < t.length)
    (h5 : bget t i ≠ 5) (h14 : bget t i ≠ 14) : (t0 t i).toNat = i.toNat + 1 ∧ slice t i.toNat (t0 t i).toNat = [bget t i] := by
  have e1 : t0 t i = i + 1 := by
    simp only [t0]; rw [ite_eq_right (by simpa using h5), ite_eq_right (by simpa using h14)]
  rw [e1, add1 (by omega)]
  refine ⟨rfl, ?_⟩
  simp only [slice, show i.toNat + 1 - i.toNat = 1 by omega]
  rw [drop_cons' hi]; simp [BufL.bget_eq_getD]

/-- a token is a given one-word token exactly when its first word is that word (not 5, not 14) -/
theorem tok_single (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hi : i.toNat < t.length) (hne : t0 t i ≠ 0)
    (x : UInt64) (hx5 : x ≠ 5) (hx14 : x ≠ 14) : slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x := by
  obtain ⟨a1, a2, -⟩ := t0_sound t i ht hi hne
  constructor
  · intro h
    have := slice_head t i.toNat (t0 t i).toNat a1 a2
    rw [h] at this; simp at this; rw [BufL.bget_eq_getD]; exact this.symm
  · intro h
    have h5 : bget t i ≠ 5 := by rw [h]; exact hx5
    have h14 : bget t i ≠ 14 := by rw [h]; exact hx14
    rw [(t0_one t i ht hi h5 h14).2, h]

end DsSpec

namespace DsSpec
open C

theorem bget_pos {t : Buf} {p v : UInt64} (h : bget t p = v) (hv : v ≠ 0) : p.toNat < t.length := by
  rw [BufL.bget_eq_getD] at h
  by_cases hp : p.toNat < t.length
  · exact hp
  · rw [getD_none (by omega)] at h; exact absurd h.symm hv

theorem drop_bget {t : Buf} {p v : UInt64} (h : bget t p = v) (hv : v ≠ 0) : t.drop p.toNat = v :: t.drop (p.toNat + 1) := by
  rw [drop_cons' (bget_pos h hv), ← BufL.bget_eq_getD, h]

theorem beq_t {a b : UInt64} : (a == b) = true ↔ a = b := by simp

set_option maxHeartbeats 1000000 in
/-- the pair pattern `(x, y) =>` -/
theorem t8_sound (t : Buf) (j : UInt64) (o : Buf) (ht : t.length < 16777216) (hj : j.toNat < t.length)
    (hj6 : bget t j = 6) (q : UInt64) (o1 : Buf) (h : t8 t j o = (q, o1)) (hq : q ≠ 0) :
    ∃ x y pos, pat (t.drop j.toNat) = some (Pat.pair x y, t.drop pos) ∧
      o1 = o ++ ([2, 6] ++ x ++ [15] ++ y ++ [7, 9] ++ MU ++ [13]) ∧ j.toNat < pos ∧ pos ≤ t.length ∧
      q = pos.toUInt64 * 4 + 2 ∧ (x ≠ MATCH ∧ x ≠ WITH ∧ y ≠ MATCH ∧ y ≠ WITH) := by
  have hp : pat (t.drop j.toNat) = ((splitTok (t.drop (j.toNat + 1))).bind fun (x, r1) =>
        if x.head? = some 14 then
          match r1 with
          | 15 :: r2 => (splitTok r2).bind fun (y, r3) =>
              if y.head? = some 14 then (match r3 with | 7 :: 19 :: r4 => some (Pat.pair x y, r4) | _ => none) else none
          | _ => none
        else none) := by
    have hs : splitTok (t.drop j.toNat) = some ([6], t.drop (j.toNat + 1)) := by
      rw [drop_bget hj6 (by decide)]; simp [splitTok]
    unfold pat; rw [hs]; simp only [Option.bind_some]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial]
    rfl
  rw [hp]
  unfold t8 at h
  simp only at h
  have c1 : bget t (j + 1) = 14 := by
    cases Decidable.em (bget t (j + 1) = 14) with
    | inl e' => exact e'
    | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c1)] at h
  have hj1 := add1 (p := j) (by omega)
  have l1 := bget_pos c1 (by decide); rw [hj1] at l1
  by_cases c2 : t0 t (j + 1) = 0
  · rw [ite_eq_left (by simpa using c2)] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c2)] at h
  obtain ⟨x1, x2, x3⟩ := t0_sound t (j + 1) ht (by omega) c2
  rw [hj1] at x1 x3
  generalize hX : t0 t (j + 1) = X at *
  have hxh : (slice t (j.toNat + 1) X.toNat).head? = some 14 := by
    rw [slice_head _ _ _ x1 x2, ← hj1, ← BufL.bget_eq_getD, c1]
  have c3 : bget t X = 15 := by
    cases Decidable.em (bget t X = 15) with
    | inl e' => exact e'
    | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c3)] at h
  have d3 := drop_bget c3 (by decide)
  have hX1 := add1 (p := X) (by omega)
  have c4 : bget t (X + 1) = 14 := by
    cases Decidable.em (bget t (X + 1) = 14) with
    | inl e' => exact e'
    | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c4)] at h
  have l4 := bget_pos c4 (by decide); rw [hX1] at l4
  by_cases c5 : t0 t (X + 1) = 0
  · rw [ite_eq_left (by simpa using c5)] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c5)] at h
  obtain ⟨y1, y2, y3⟩ := t0_sound t (X + 1) ht (by omega) c5
  rw [hX1] at y1 y3
  generalize hY : t0 t (X + 1) = Y at *
  have hyh : (slice t (X.toNat + 1) Y.toNat).head? = some 14 := by
    rw [slice_head _ _ _ y1 y2, ← hX1, ← BufL.bget_eq_getD, c4]
  have c6 : bget t Y = 7 := by
    cases Decidable.em (bget t Y = 7) with
    | inl e' => exact e'
    | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c6)] at h
  have d6 := drop_bget c6 (by decide)
  have hY1 := add1 (p := Y) (by omega)
  have c7 : bget t (Y + 1) = 19 := by
    cases Decidable.em (bget t (Y + 1) = 19) with
    | inl e' => exact e'
    | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c7)] at h
  have d7 := drop_bget c7 (by decide); rw [hY1] at d7
  rw [t2_eq t (j + 1) X ht (by rw [hj1]; exact x1) x2, t3_eq t (j + 1) X ht (by rw [hj1]; exact x1) x2,
    t2_eq t (X + 1) Y ht (by rw [hX1]; exact y1) y2, t3_eq t (X + 1) Y ht (by rw [hX1]; exact y1) y2, hj1, hX1] at h
  have n1 : slice t (j.toNat + 1) X.toNat ≠ MATCH := by
    intro e'; rw [ite_eq_left (by rw [ite_eq_left e']; rfl)] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by rw [ite_eq_right n1]; decide)] at h
  have n2 : slice t (j.toNat + 1) X.toNat ≠ WITH := by
    intro e'; rw [ite_eq_left (by rw [ite_eq_left e']; rfl)] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by rw [ite_eq_right n2]; decide)] at h
  have n3 : slice t (X.toNat + 1) Y.toNat ≠ MATCH := by
    intro e'; rw [ite_eq_left (by rw [ite_eq_left e']; rfl)] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by rw [ite_eq_right n3]; decide)] at h
  have n4 : slice t (X.toNat + 1) Y.toNat ≠ WITH := by
    intro e'; rw [ite_eq_left (by rw [ite_eq_left e']; rfl)] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by rw [ite_eq_right n4]; decide)] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨slice t (j.toNat + 1) X.toNat, slice t (X.toNat + 1) Y.toNat, Y.toNat + 2, ?_, ?_, by omega, ?_, ?_, ⟨n1, n2, n3, n4⟩⟩
  · rw [x3]
    simp only [Option.bind_some, hxh, ite_true]
    rw [d3]
    simp only
    rw [y3]
    simp only [Option.bind_some, hyh, ite_true]
    rw [d6, d7]
    simp only [show Y.toNat + 1 + 1 = Y.toNat + 2 by omega]
  · rw [t5_eq, t6_eq _ t _ _ _ ht y2 (by omega) (by omega), t6_eq _ t _ _ _ ht x2 (by rw [hj1]; omega) (by rw [hj1]; omega)]
    rw [hj1, hX1]
    simp [bpush]
  · have : Y.toNat + 2 ≤ t.length := by have := bget_pos c7 (by decide); rw [hY1] at this; omega
    exact this
  · have hy2 := add2 (p := Y) (by omega)
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, UInt64.toNat_mul, hy2, UInt64.toNat_add, UInt64.toNat_mul]
    simp

end DsSpec

namespace DsSpec
open C

theorem qpack (pos : Nat) (c : UInt64) (hp : pos < 16777216) (hc : c.toNat < 4) :
    (pos.toUInt64 * 4 + c) >>> 2 = pos.toUInt64 ∧ (pos.toUInt64 * 4 + c) &&& 3 = c :=
  qdec _ c (by simp; omega) hc

theorem pos_pack (e : UInt64) (k : UInt64) (he : e.toNat + 1 < 16777216) :
    (e + 1) * 4 + k = (e.toNat + 1).toUInt64 * 4 + k := by
  have : e + 1 = (e.toNat + 1).toUInt64 := by
    apply UInt64.toNat_inj.1; rw [add1 (by omega)]; first | omega | (simp; omega) | simp
  rw [this]

/-! ### names with a dot (t328, t329), constructors of an arm (t348) -/

theorem hasDot_ident : ∀ (n : Nat) (l w r : List UInt64), l.length ≤ n → identTok l = some (w, r) → hasDot l = hasDot w
  | 0, l, w, r, hl, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [identTok] at h
  | n + 1, l, w, r, hl, h => by
    unfold identTok at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨⟨w', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [List.length_cons] at hl
      simp only [hasDot, hasDot_ident n _ _ _ (by omega) h1]
    · cases h

theorem t328_eq : ∀ (n : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < n →
    ((t328 n t i == 1) = true ↔ hasDot (t.drop i.toNat) = true)
  | 0, _, _, _, _, h => by omega
  | n + 1, t, i, ht, hi, hn => by
    simp only [t328]
    by_cases h1 : bget t i = 1
    · have hl := bget_pos h1 (by decide)
      have i1 := add1 (p := i) (by omega)
      rw [ite_eq_left (by simpa using h1), drop_cons' hl, ← BufL.bget_eq_getD, h1]
      by_cases hl1 : i.toNat + 1 < t.length
      · have i2 : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
        rw [drop_cons' hl1, ← i1, ← BufL.bget_eq_getD]
        simp only [hasDot]
        by_cases h46 : bget t (i + 1) = 46
        · simp [h46]
        · rw [ite_eq_right (by simpa using h46), show (bget t (i + 1) == 46) = false by simpa using h46, Bool.false_or, i1, ← i2]
          exact t328_eq n t (i + 2) ht (by omega) (by omega)
      · rw [List.drop_eq_nil_of_le (by omega)]
        have b0 : ∀ k : UInt64, t.length ≤ k.toNat → bget t k = 0 := fun k hk => by
          rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl
        have i2 : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
        rw [b0 (i + 1) (by omega), ite_eq_right (by decide)]
        cases n with
        | zero => simp [t328, hasDot]
        | succ n => simp only [t328, b0 (i + 2) (by omega)]; simp [hasDot]
    · rw [ite_eq_right (by simpa using h1)]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h
        by_cases hl : i.toNat < t.length
        · rw [drop_cons' hl, ← BufL.bget_eq_getD] at h
          unfold hasDot at h; split at h
          · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 h1
          · cases h
        · rw [List.drop_eq_nil_of_le (by omega)] at h; simp [hasDot] at h

/-- `t329`: the token at `j` is a name with a dot -/
theorem t329_eq (t : Buf) (j : UInt64) (ht : t.length < 16777216) (hj : j.toNat < t.length) (h0 : t0 t j ≠ 0) :
    (t329 t j == 1) = true ↔ (bget t j = 14 ∧ hasDot (slice t j.toNat (t0 t j).toNat).tail = true) := by
  unfold t329
  by_cases h14 : bget t j = 14
  · obtain ⟨-, -, e3⟩ := t0_sound t j ht hj h0
    have j1 := add1 (p := j) (by omega)
    rw [ite_eq_left (by simpa using h14), t328_eq _ t (j + 1) ht (by omega) (by omega), j1]
    rw [drop_cons' hj, ← BufL.bget_eq_getD, h14] at e3
    simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at e3
    obtain ⟨w, r, b1, b2, -⟩ := e3
    rw [hasDot_ident _ _ _ _ (Nat.le_refl _) b1, ← b2]; simp [h14]
  · rw [ite_eq_right (by simpa using h14)]; simp [h14]

theorem ctrs_mono : ∀ (f : Nat) (l : List UInt64) (x : List UInt64 × List UInt64), ctrs f l = some x → ∀ (k : Nat), ctrs (f + k) l = some x
  | 0, _, _, h, _ => by simp [ctrs] at h
  | f + 1, l, x, h, k => by
    rw [show f + 1 + k = (f + k) + 1 by omega]
    simp only [ctrs] at h ⊢
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hs]; simp only [Option.bind_some] at h ⊢
    split at h
    · rename_i c; rw [ite_eq_left c]
      split at h
      · exact h
      · obtain ⟨⟨ws, r2⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        rw [ctrs_mono f _ _ hl k]; exact congrArg some he
      · cases h
    · cases h

/-- the constructors of an arm from `j` on -/
theorem t348_sound : ∀ (n : Nat) (t : Buf) (j : UInt64) (o : Buf), t.length < 16777216 → j.toNat ≤ t.length →
    ∀ (q : UInt64) (o1 : Buf), t348 n t j o = (q, o1) → q ≠ 0 →
    ∃ ws pos, ctrs (t.length - j.toNat) (t.drop j.toNat) = some (ws, t.drop pos) ∧ o1 = o ++ ws ++ [33] ∧ j.toNat < pos ∧
      pos ≤ t.length ∧ q = pos.toUInt64 * 4
  | 0, _, _, _, _, _, q, o1, h, hq => by simp only [t348, Prod.mk.injEq] at h; exact absurd h.1.symm hq
  | n + 1, t, j, o, ht, hj, q, o1, h, hq => by
    simp only [t348] at h
    have c1 : t0 t j ≠ 0 := by
      intro e'; rw [e'] at h; simp at h; exact hq h.1.symm
    rw [ite_eq_right (show ¬ (t0 t j == 0) = true by simpa using c1)] at h
    have c2 : (t329 t j == 1) = true := by
      by_cases e' : (t329 t j == 1) = true
      · exact e'
      · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left c2] at h
    have k14 : bget t j = 14 := by
      by_cases e' : bget t j = 14
      · exact e'
      · unfold t329 at c2; rw [ite_eq_right (by simpa using e')] at c2; exact absurd c2 (by decide)
    have hjl := bget_pos k14 (by decide)
    have c3 := (t329_eq t j ht hjl c1).1 c2
    obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
    generalize hE : t0 t j = E at *
    have hhead := slice_head t j.toNat E.toNat e1 e2
    rw [← BufL.bget_eq_getD, k14] at hhead
    obtain ⟨F, hF⟩ : ∃ F, t.length - j.toNat = F + 1 := ⟨t.length - j.toNat - 1, by omega⟩
    rw [hF]; simp only [ctrs]; rw [e3]; simp only [Option.bind_some]; rw [ite_eq_left ⟨hhead, c3.2⟩]
    rw [t6_eq _ t _ _ _ ht e2 (by omega) (by omega)] at h
    by_cases c19 : bget t E = 19
    · rw [ite_eq_left (by simpa using c19)] at h
      rw [drop_bget c19 (by decide)]
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have l2 := bget_pos c19 (by decide)
      refine ⟨_, E.toNat + 1, rfl, by simp [bpush], by omega, by omega, ?_⟩
      have := pos_pack E 0 (by omega); simpa using this
    · rw [ite_eq_right (by simpa using c19)] at h
      have c18 : bget t E = 18 := by
        by_cases e' : bget t E = 18
        · exact e'
        · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
      rw [ite_eq_left (by simpa using c18)] at h
      rw [drop_bget c18 (by decide)]
      have l2 := bget_pos c18 (by decide)
      have hE1 := add1 (p := E) (by omega)
      obtain ⟨ws, pos, s1, s2, s3, s4, s5⟩ := t348_sound n t (E + 1) _ ht (by omega) q o1 h hq
      rw [hE1] at s1 s3
      have hm := ctrs_mono _ _ _ s1 (F - (t.length - (E.toNat + 1)))
      rw [show t.length - (E.toNat + 1) + (F - (t.length - (E.toNat + 1))) = F by omega] at hm
      simp only [hm, Option.map_some]
      exact ⟨_, pos, rfl, by rw [s2]; simp [bpush], by omega, s4, s5⟩

/-! ### or-patterns of literals (t60) -/

/-- more fuel reads the same literals -/
theorem lits_mono : ∀ (f : Nat) (l : List UInt64) (x : List (List UInt64) × List UInt64), lits f l = some x →
    ∀ (k : Nat), lits (f + k) l = some x
  | 0, _, _, h, _ => by simp [lits] at h
  | f + 1, l, x, h, k => by
    rw [show f + 1 + k = (f + k) + 1 by omega]
    simp only [lits] at h ⊢
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hs]; simp only [Option.bind_some] at h ⊢
    by_cases c5 : a.head? = some 5
    · rw [ite_eq_left c5] at h ⊢
      split at h
      · exact h
      · obtain ⟨⟨ws, r2⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        rw [lits_mono f _ _ hl k]; exact congrArg some he
      · cases h
    · rw [ite_eq_right c5] at h; cases h

/-- an or-pattern: a literal not followed by `=>`, then `lits` from that literal -/
theorem pat_or_eq {ts a r : List UInt64} (hs : splitTok ts = some (a, r)) (h5 : a.head? = some 5)
    (h19 : r.head? ≠ some 19) {ws : List (List UInt64)} {r2 : List UInt64} (hl : lits ts.length ts = some (ws, r2)) :
    pat ts = some (.or ws, r2) := by
  unfold pat; rw [hs]; simp only [Option.bind_some]; rw [ite_eq_left h5]
  split
  · exact absurd rfl h19
  · rw [hl]; rfl

/-- the literals of an or-pattern from `j` on and their code -/
theorem t60_sound : ∀ (n : Nat) (t : Buf) (j : UInt64) (o : Buf), t.length < 16777216 →
    ∀ (q : UInt64) (o1 : Buf), t60 n t j o = (q, o1) → q ≠ 0 →
    ∃ ws pos, lits (t.length - j.toNat) (t.drop j.toNat) = some (ws, t.drop pos) ∧ ws ≠ [] ∧
      o1 = o ++ orCode ws ++ [7, 23] ++ MU ++ [33] ∧ j.toNat < pos ∧ pos ≤ t.length ∧ q = pos.toUInt64 * 4 + 1
  | 0, _, _, _, _, q, o1, h, hq => by
    simp only [t60, Prod.mk.injEq] at h; exact absurd h.1.symm hq
  | n + 1, t, j, o, ht, q, o1, h, hq => by
    simp only [t60] at h
    have c0 : j < bsize t := by
      by_cases e' : j < bsize t
      · exact e'
      · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left c0] at h
    have hjl : j.toNat < t.length := (lt_bsize ht).1 c0
    have c1 : t0 t j ≠ 0 := by
      intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_right (by simpa using c1)] at h
    obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
    generalize hE : t0 t j = E at *
    have hhead := slice_head t j.toNat E.toNat e1 e2
    rw [← BufL.bget_eq_getD] at hhead
    have k5 : bget t j = 5 := by
      by_cases e' : bget t j = 5
      · exact e'
      · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left (by simpa using k5)] at h
    rw [k5] at hhead
    obtain ⟨F, hF⟩ : ∃ F, t.length - j.toNat = F + 1 := ⟨t.length - j.toNat - 1, by omega⟩
    rw [hF]; simp only [lits]; rw [e3]; simp only [Option.bind_some]; rw [ite_eq_left hhead]
    by_cases c19 : bget t E = 19
    · rw [ite_eq_left (by simpa using c19)] at h
      rw [drop_bget c19 (by decide)]
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have l2 := bget_pos c19 (by decide)
      refine ⟨[slice t j.toNat E.toNat], E.toNat + 1, rfl, by simp, ?_, by omega, by omega, ?_⟩
      · rw [t5_eq, t6_eq _ t _ _ _ ht e2 (by omega) (by omega)]; simp [bpush, orCode]
      · rw [pos_pack E 1 (by omega)]
    · rw [ite_eq_right (by simpa using c19)] at h
      have c18 : bget t E = 18 := by
        by_cases e' : bget t E = 18
        · exact e'
        · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
      rw [ite_eq_left (by simpa using c18)] at h
      rw [drop_bget c18 (by decide)]
      have l2 := bget_pos c18 (by decide)
      have hE1 := add1 (p := E) (by omega)
      obtain ⟨ws, pos, s1, s0, s2, s3, s4, s5⟩ := t60_sound n t (E + 1) _ ht q o1 h hq
      rw [hE1] at s1 s3
      have hm := lits_mono _ _ _ s1 (F - (t.length - (E.toNat + 1)))
      rw [show t.length - (E.toNat + 1) + (F - (t.length - (E.toNat + 1))) = F by omega] at hm
      simp only [hm, Option.map_some]
      refine ⟨_, pos, rfl, by simp, ?_, by omega, s4, s5⟩
      rw [s2, t5_eq, t6_eq _ t _ _ _ ht e2 (by omega) (by omega), t5_eq]
      cases ws with
      | nil => exact absurd rfl s0
      | cons w2 ws => simp [bpush, orCode]

/-! ### two-scrutinee arms (t64) -/

theorem t65_eq (o : Buf) : t65 o = o ++ MU2 := by simp [t65, bpush, MU2]
theorem t66_eq (o : Buf) : t66 o = o ++ ZERO := by simp [t66, bpush, ZERO]
theorem t90_eq (o : Buf) : t90 o = o ++ ONE := by simp [t90, bpush, ONE]
theorem t91_eq (o : Buf) : t91 o = o ++ ([33] ++ ONE ++ [34] ++ ZERO ++ [7, 34] ++ ZERO ++ [7, 23] ++ ONE ++ [33]) := by
  simp [t91, t90_eq, t66_eq, bpush]

/-- one pattern of a two-scrutinee arm at `j` -/
theorem pat1_at (t : Buf) (j : UInt64) (ht : t.length < 16777216) (hjl : j.toNat < t.length) (c1 : t0 t j ≠ 0) :
    pat1 (t.drop j.toNat) = if bget t j = 5 then some (some (slice t j.toNat (t0 t j).toNat), t.drop (t0 t j).toNat)
      else if t4 t j (t0 t j) = 1 then some (none, t.drop (t0 t j).toNat) else none := by
  obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
  have hhead := slice_head t j.toNat (t0 t j).toNat e1 e2
  rw [← BufL.bget_eq_getD] at hhead
  unfold pat1; rw [e3]; simp only [Option.bind_some]
  rw [t4_eq t j _ ht e1 e2, hhead]
  by_cases k5 : bget t j = 5
  · rw [ite_eq_left k5, ite_eq_left (by rw [k5])]
  · rw [ite_eq_right k5, ite_eq_right (by simpa using k5)]
    by_cases kw : slice t j.toNat (t0 t j).toNat = WILD
    · rw [ite_eq_left kw, ite_eq_left (by rw [ite_eq_left kw])]
    · rw [ite_eq_right kw, ite_eq_right (by rw [ite_eq_right kw]; decide)]

set_option maxHeartbeats 2000000 in
/-- one arm of a two-scrutinee match: the patterns after `|` and their code -/
theorem t64_sound (t : Buf) (j f : UInt64) (o : Buf) (ht : t.length < 16777216)
    (q : UInt64) (o1 : Buf) (h : t64 t j f o = (q, o1)) (hq : q ≠ 0) :
    ∃ p p2 pos, pat2 (t.drop j.toNat) = some (p, p2, t.drop pos) ∧ o1 = o ++ (armCode2 (f == 1) p p2).1 ∧
      j.toNat < pos ∧ pos ≤ t.length ∧ q = pos.toUInt64 * 4 + (cell2 (armCode2 (f == 1) p p2).2).toUInt64 := by
  unfold t64 at h
  simp only at h
  have c0 : j < bsize t := by
    by_cases e' : j < bsize t
    · exact e'
    · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left c0] at h
  have hjl : j.toNat < t.length := (lt_bsize ht).1 c0
  have c1 : t0 t j ≠ 0 := by
    intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c1)] at h
  obtain ⟨e1, e2, -⟩ := t0_sound t j ht hjl c1
  have hp1 := pat1_at t j ht hjl c1
  generalize hE : t0 t j = E at *
  have c15 : bget t E = 15 := by
    by_cases e' : bget t E = 15
    · exact e'
    · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c15)] at h
  have d15 := drop_bget c15 (by decide)
  have l15 := bget_pos c15 (by decide)
  have hE1 := add1 (p := E) (by omega)
  have c0' : E + 1 < bsize t := by
    by_cases e' : E + 1 < bsize t
    · exact e'
    · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left c0'] at h
  have hel : (E + 1).toNat < t.length := (lt_bsize ht).1 c0'
  have c1' : t0 t (E + 1) ≠ 0 := by
    intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c1')] at h
  obtain ⟨g1, g2, -⟩ := t0_sound t (E + 1) ht hel c1'
  have hp2 := pat1_at t (E + 1) ht hel c1'
  rw [hE1] at g1 hp2 hel
  generalize hG : t0 t (E + 1) = G at *
  have c19 : bget t G = 19 := by
    by_cases e' : bget t G = 19
    · exact e'
    · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c19)] at h
  have d19 := drop_bget c19 (by decide)
  have l19 := bget_pos c19 (by decide)
  have hP : (if f == 1 then o else bpush o 34) = o ++ (if (f == 1) = true then [] else [34]) := by
    split <;> simp [bpush]
  unfold pat2; rw [hp1]
  by_cases k5 : bget t j = 5
  · rw [ite_eq_left (by simpa using k5)] at h
    rw [ite_eq_left k5]; simp only [Option.bind_some]; rw [d15]; simp only; rw [hp2]
    by_cases k5' : bget t (E + 1) = 5
    · rw [ite_eq_left (by simpa using k5')] at h
      rw [ite_eq_left k5']; simp only [Option.bind_some]; rw [d19]
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, _, G.toNat + 1, rfl, ?_, by omega, by omega, ?_⟩
      · rw [t91_eq, t6_eq _ t _ _ _ ht g2 (by omega) (by omega), t65_eq, t6_eq _ t _ _ _ ht e2 (by omega) (by omega), t5_eq,
          hP, hE1]
        simp [bpush, armCode2]
      · rw [pos_pack G 3 (by omega)]; rfl
    · rw [ite_eq_right (by simpa using k5')] at h
      rw [ite_eq_right k5']
      by_cases kw : t4 t (E + 1) G = 1
      · rw [ite_eq_left (by simpa using kw)] at h
        rw [ite_eq_left kw]; simp only [Option.bind_some]; rw [d19]
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, _, G.toNat + 1, rfl, ?_, by omega, by omega, ?_⟩
        · rw [t6_eq _ t _ _ _ ht e2 (by omega) (by omega), t5_eq, hP]; simp [bpush, armCode2]
        · rw [pos_pack G 3 (by omega)]; rfl
      · rw [ite_eq_right (by simpa using kw)] at h; cases h; exact absurd rfl hq
  · rw [ite_eq_right (by simpa using k5)] at h
    rw [ite_eq_right k5]
    by_cases kv : t4 t j E = 1
    · rw [ite_eq_left (by simpa using kv)] at h
      rw [ite_eq_left kv]; simp only [Option.bind_some]; rw [d15]; simp only; rw [hp2]
      by_cases k5' : bget t (E + 1) = 5
      · rw [ite_eq_left (by simpa using k5')] at h
        rw [ite_eq_left k5']; simp only [Option.bind_some]; rw [d19]
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, _, G.toNat + 1, rfl, ?_, by omega, by omega, ?_⟩
        · rw [t6_eq _ t _ _ _ ht g2 (by omega) (by omega), t65_eq, hP, hE1]; simp [bpush, armCode2]
        · rw [pos_pack G 3 (by omega)]; rfl
      · rw [ite_eq_right (by simpa using k5')] at h
        rw [ite_eq_right k5']
        by_cases kw : t4 t (E + 1) G = 1
        · rw [ite_eq_left (by simpa using kw)] at h
          rw [ite_eq_left kw]; simp only [Option.bind_some]; rw [d19]
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨_, _, G.toNat + 1, rfl, ?_, by omega, by omega, ?_⟩
          · rw [hP]; simp [armCode2]
          · rw [pos_pack G 2 (by omega)]; rfl
        · rw [ite_eq_right (by simpa using kw)] at h; cases h; exact absurd rfl hq
    · rw [ite_eq_right (by simpa using kv)] at h; cases h; exact absurd rfl hq

set_option maxHeartbeats 2000000 in
/-- one match arm: the pattern after `|` and its code -/
theorem t7_sound (t : Buf) (j f : UInt64) (o : Buf) (ht : t.length < 16777216)
    (q : UInt64) (o1 : Buf) (h : t7 t j f o = (q, o1)) (hq : q ≠ 0) :
    ∃ p pos w c, pat (t.drop j.toNat) = some (p, t.drop pos) ∧ armCode (f == 1) p = some (w, c) ∧ o1 = o ++ w ∧
      j.toNat < pos ∧ pos ≤ t.length ∧ q = pos.toUInt64 * 4 + (cell c).toUInt64 := by
  unfold t7 at h
  simp only at h
  have c0 : j < bsize t := by
    cases Decidable.em (j < bsize t) with
    | inl e' => exact e'
    | inr e' => rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left c0] at h
  have hjl : j.toNat < t.length := (lt_bsize ht).1 c0
  have c1 : t0 t j ≠ 0 := by
    intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c1)] at h
  obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
  generalize hE : t0 t j = E at *
  have hhead := slice_head t j.toNat E.toNat e1 e2
  rw [← BufL.bget_eq_getD] at hhead
  generalize hA : slice t j.toNat E.toNat = A at *
  unfold pat
  rw [e3]
  simp only [Option.bind_some]
  -- the prefix of a later arm
  have hP : (if f == 1 then o else bpush o 34) = o ++ (if (f == 1) = true then [] else [34]) := by
    split <;> simp [bpush]
  by_cases k5 : bget t j = 5
  · rw [ite_eq_left (by simpa using k5)] at h
    rw [k5] at hhead
    rw [ite_eq_left hhead]
    by_cases c2 : bget t E = 19
    · rw [ite_eq_left (by simpa using c2)] at h
      rw [drop_bget c2 (by decide)]
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have l2 := bget_pos c2 (by decide)
      refine ⟨_, E.toNat + 1, _, false, rfl, rfl, ?_, by omega, by omega, ?_⟩
      · rw [t6_eq _ t _ _ _ ht e2 (by omega) (by omega), t5_eq, hP, hA]; simp [bpush]
      · rw [pos_pack E 1 (by omega)]; rfl
    · -- an or-pattern
      rw [ite_eq_right (by simpa using c2)] at h
      obtain ⟨ws, pos, s1, -, s2, s3, s4, s5⟩ := t60_sound _ t j _ ht q o1 h hq
      have h19 : (t.drop E.toNat).head? ≠ some 19 := by
        intro e'; apply c2
        by_cases hEl : E.toNat < t.length
        · rw [drop_cons' hEl] at e'; simp only [List.head?_cons, Option.some.injEq] at e'
          rw [BufL.bget_eq_getD]; exact e'
        · rw [List.drop_eq_nil_of_le (by omega)] at e'; cases e'
      have hpo := pat_or_eq e3 hhead h19 (ws := ws) (r2 := t.drop pos) (by rw [List.length_drop]; exact s1)
      unfold pat at hpo; rw [e3] at hpo; simp only [Option.bind_some] at hpo; rw [ite_eq_left hhead] at hpo
      refine ⟨.or ws, pos, _, false, hpo, rfl, ?_, s3, s4, ?_⟩
      · rw [s2, hP]; simp [bpush]
      · rw [s5]; rfl
  rw [ite_eq_right (by simpa using k5)] at h
  have nh5 : ¬ A.head? = some 5 := by rw [hhead]; simpa using k5
  rw [ite_eq_right nh5]
  rw [t4_eq t j E ht e1 e2, hA] at h
  by_cases kw : A = WILD
  · rw [ite_eq_left kw] at h ⊢
    simp only [beq_self_eq_true, ite_true] at h
    have c2 : bget t E = 19 := by
      cases Decidable.em (bget t E = 19) with
      | inl e' => exact e'
      | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left (by simpa using c2)] at h
    rw [drop_bget c2 (by decide)]
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have l2 := bget_pos c2 (by decide)
    refine ⟨_, E.toNat + 1, _, true, rfl, rfl, ?_, by omega, by omega, ?_⟩
    · rw [hP]
    · rw [pos_pack E 2 (by omega)]; rfl
  rw [ite_eq_right kw] at h ⊢
  rw [ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h
  by_cases k14 : bget t j = 14
  · rw [ite_eq_left (by simpa using k14)] at h
    rw [k14] at hhead
    rw [ite_eq_left hhead]
    have c2 : bget t E = 19 := by
      cases Decidable.em (bget t E = 19) with
      | inl e' => exact e'
      | inr e' => rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left (by simpa using c2)] at h
    rw [drop_bget c2 (by decide)]
    rw [t2_eq t j E ht e1 e2, t3_eq t j E ht e1 e2, hA] at h
    have n1 : A ≠ MATCH := by
      intro e'; rw [ite_eq_left (by rw [ite_eq_left e']; rfl)] at h; cases h; exact absurd rfl hq
    rw [ite_eq_right (by rw [ite_eq_right n1]; decide)] at h
    have n2 : A ≠ WITH := by
      intro e'; rw [ite_eq_left (by rw [ite_eq_left e']; rfl)] at h; cases h; exact absurd rfl hq
    rw [ite_eq_right (by rw [ite_eq_right n2]; decide)] at h
    have n3 : ¬ (t329 t j == 1) = true := by
      intro e'; rw [ite_eq_left e'] at h; cases h; exact absurd rfl hq
    rw [ite_eq_right n3] at h
    rw [ite_eq_right (fun e' => n3 ((t329_eq t j ht hjl (by rw [hE]; exact c1)).2 ⟨k14, by rw [hE, hA]; exact e'⟩))]
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have l2 := bget_pos c2 (by decide)
    refine ⟨_, E.toNat + 1, _, true, rfl, by rw [armCode, ite_eq_right (by simp [n1, n2])], ?_, by omega, by omega, ?_⟩
    · rw [t5_eq, t6_eq _ t _ _ _ ht e2 (by omega) (by omega), hP, hA]; simp [bpush]
    · rw [pos_pack E 2 (by omega)]; rfl
  rw [ite_eq_right (by simpa using k14)] at h
  have nh14 : ¬ A.head? = some 14 := by rw [hhead]; simpa using k14
  rw [ite_eq_right nh14]
  by_cases k6 : bget t j = 6
  · rw [ite_eq_left (by simpa using k6)] at h
    have hA6 : A = [6] := by
      rw [← hA, ← hE]; exact (tok_single t j ht hjl (by rw [hE]; exact c1) 6 (by decide) (by decide)).2 k6
    rw [ite_eq_left hA6]
    have hE1 : E.toNat = j.toNat + 1 := by
      rw [← hE]; exact (t0_one t j ht hjl (by rw [k6]; decide) (by rw [k6]; decide)).1
    rw [hE1]
    by_cases f1 : f = 1
    · subst f1
      simp only [beq_self_eq_true, ite_true] at h
      obtain ⟨x, y, pos, s1, s2, s3, s4, s5, s6⟩ := t8_sound t j o ht hjl k6 q o1 h hq
      refine ⟨Pat.pair x y, pos, _, true, ?_, by simp [armCode, s6.1, s6.2.1, s6.2.2.1, s6.2.2.2], s2, by omega, s4, ?_⟩
      · rw [← s1]; unfold pat; rw [e3, ← hE1]; simp only [Option.bind_some]
        rw [ite_eq_right nh5, ite_eq_right kw, ite_eq_right nh14, ite_eq_left hA6]
      rw [s5]; rfl
    · rw [ite_eq_right (by simpa using f1)] at h; cases h; exact absurd rfl hq
  · rw [ite_eq_right (by simpa using k6)] at h; cases h; exact absurd rfl hq

end DsSpec

namespace DsSpec
open C

/-! ### the no-match shortcut (t11) -/

theorem identTok_app : ∀ (n : Nat) (l : List UInt64) {w r : List UInt64}, l.length ≤ n → identTok l = some (w, r) → l = w ++ r
  | 0, l, w, r, hl, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [identTok] at h
  | n + 1, l, w, r, hl, h => by
    unfold identTok at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨⟨w', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [List.length_cons] at hl
      have e := identTok_app n _ (by omega) h1
      rw [e]; rfl
    · cases h

theorem splitTok_app {l a r : List UInt64} (h : splitTok l = some (a, r)) : l = a ++ r := by
  match l, h with
  | k :: l', h =>
    simp only [splitTok] at h
    by_cases h5 : k = 5
    · rw [ite_eq_left h5] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        subst h5; simp
      · cases h
    · rw [ite_eq_right h5] at h
      by_cases h14 : k = 14
      · rw [ite_eq_left h14] at h
        obtain ⟨⟨w, r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        subst h14; rw [identTok_app _ l' (Nat.le_refl _) h1]; rfl
      · rw [ite_eq_right h14] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem t11_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t11 n t i = 1 → noMatch f (t.drop i.toNat) = true
  | 0, _, _, _, _, _, _, h => by simp [t11] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t11] at h
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt] at h
      have hl := (lt_bsize ht).1 hlt
      have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
      rw [ite_eq_right (by simpa using c1)] at h
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      rw [t2_eq t i _ ht e1 e2, t3_eq t i _ ht e1 e2] at h
      have nm : slice t i.toNat (t0 t i).toNat ≠ MATCH := by
        intro e'; rw [ite_eq_left e'] at h; simp at h
      rw [ite_eq_right nm] at h
      have nw : slice t i.toNat (t0 t i).toNat ≠ WITH := by
        intro e'; rw [ite_eq_left e'] at h; simp at h
      rw [ite_eq_right nw] at h
      simp only [show ¬ ((0 : UInt64) == 1) = true by decide, Bool.false_eq_true, ite_false] at h
      have IH := t11_sound n f t (t0 t i) ht e2 (by omega) h
      rw [drop_cons' hl]
      rw [drop_cons' hl] at e3
      simp only [noMatch, e3, IH, Bool.and_true]
      simp [nm, nw]
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noMatch]

/-- on a text without `match`, a successful run of `go` (all cells 0) copies it -/
theorem go_noMatch : ∀ (f g : Nat) (ts : List UInt64) (cs : List Nat) (out : List UInt64), noMatch g ts = true →
    (∀ c ∈ cs, c = 0) → go f ts cs false = some out → out = ts
  | 0, _, _, _, _, _, _, h => by simp [go] at h
  | f + 1, g, [], cs, out, _, _, h => by
    simp only [go] at h; split at h
    · cases h; rfl
    · cases h
  | f + 1, 0, _ :: _, _, _, hn, _, _ => by simp [noMatch] at hn
  | f + 1, g + 1, x :: xs, cs, out, hn, hc, h => by
    simp only [noMatch] at hn
    split at hn
    · cases hn
    rename_i a r hs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
    obtain ⟨⟨hm, hw⟩, hr⟩ := hn
    have hts := splitTok_app hs
    have hh1 : cs.head? ≠ some 1 := by
      intro e'; have := hc 1 (List.mem_of_mem_head? e'); cases this
    have hh2 : cs.head? ≠ some 2 := by
      intro e'; have := hc 2 (List.mem_of_mem_head? e'); cases this
    have hh3 : cs.head? ≠ some 3 := by
      intro e'; have := hc 3 (List.mem_of_mem_head? e'); cases this
    have hh6 : cs.head? ≠ some 6 := by
      intro e'; have := hc 6 (List.mem_of_mem_head? e'); cases this
    simp only [go, hs, Option.bind_some, Bool.false_eq_true, ite_false, hm] at h
    rw [ite_eq_right hw] at h
    by_cases h18 : a = [18]
    · rw [ite_eq_left h18, ite_eq_right hh1, ite_eq_right hh3, ite_eq_right hh2, ite_eq_right hh6] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [go_noMatch f g r cs o' hr hc h1, hts, h18]; rfl
    rw [ite_eq_right h18] at h
    by_cases h6 : a = [6]
    · rw [ite_eq_left h6] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have hc' : ∀ c ∈ (0 :: cs), c = 0 := by
        intro c hm'; rcases List.mem_cons.1 hm' with e' | e'
        · exact e'
        · exact hc c e'
      rw [go_noMatch f g r _ o' hr hc' h1, hts, h6]; rfl
    rw [ite_eq_right h6] at h
    by_cases h7 : a = [7]
    · rw [ite_eq_left h7] at h
      split at h
      · cases h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have hc' : ∀ c ∈ cs.tail, c = 0 := fun c hm' => hc c (List.mem_of_mem_tail hm')
      rw [go_noMatch f g r _ o' hr hc' h1, hts, h7]; rfl
    rw [ite_eq_right h7] at h
    by_cases h1 : a = [1]
    · rw [ite_eq_left h1] at h
      split at h
      · obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
        have hc' : ∀ c ∈ [0], c = 0 := by simp
        rw [go_noMatch f g r _ o' hr hc' h2, hts, h1]; rfl
      · cases h
    rw [ite_eq_right h1] at h
    obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [go_noMatch f g r cs o' hr hc h2, hts]

end DsSpec

namespace DsSpec
open C

/-! ### the match cells: `s[d - k]` is the cell of depth `d - k` = `cs[k]` -/

def Rep (s : Buf) (d : UInt64) (cs : List Nat) : Prop :=
  cs.length = d.toNat + 1 ∧ d.toNat < s.length ∧ ∀ k, k ≤ d.toNat → cs.getD k 0 = (s.getD (d.toNat - k) 0).toNat

theorem rep_head {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) : cs.head? = some (bget s d).toNat := by
  obtain ⟨h1, -, h3⟩ := h
  have := h3 0 (by omega)
  cases cs with
  | nil => simp at h1
  | cons c cs => simp at this ⊢; rw [this, BufL.bget_eq_getD, List.getD_eq_getElem?_getD]

theorem rep_set {s : Buf} {d v : UInt64} {cs : List Nat} (h : Rep s d cs) : Rep (bset s d v) d (v.toNat :: cs.tail) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by cases cs <;> simp_all, by simp [bset]; omega, fun k hk => ?_⟩
  simp only [bset]
  cases k with
  | zero => simp [h2]
  | succ k =>
    have := h3 (k + 1) hk
    cases cs with
    | nil => simp at h1
    | cons c cs =>
      simp only [List.getD_cons_succ, List.tail_cons] at this ⊢
      rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]

theorem rep_pop {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hd : d ≠ 0) :
    Rep (bset s d 0) (d - 1) cs.tail := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd' : d.toNat ≠ 0 := fun e => hd (UInt64.toNat_inj.1 (by simpa using e))
  have hs : (d - 1).toNat = d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]; · simp
    · rw [UInt64.le_iff_toNat_le]; simp; omega
  unfold Rep; rw [hs]
  refine ⟨by cases cs <;> simp_all; omega, by simp [bset]; omega, fun k hk => ?_⟩
  have := h3 (k + 1) (by omega)
  cases cs with
  | nil => simp at h1
  | cons c cs =>
    simp only [List.getD_cons_succ, List.tail_cons] at this ⊢
    rw [this, show d.toNat - (k + 1) = d.toNat - 1 - k by omega]
    simp only [bset, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega)]

theorem rep_push {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hd : d.toNat + 1 < 16777216)
    (hs : s.length < 16777216) :
    Rep (if d + 1 < bsize s then bset s (d + 1) 0 else bpush s 0) (d + 1) (0 :: cs) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := add1 (p := d) (by omega)
  have key : ∀ s' : Buf, s'.length > d.toNat + 1 → (∀ j, j ≤ d.toNat → s'.getD j 0 = s.getD j 0) →
      s'.getD (d.toNat + 1) 0 = 0 → Rep s' (d + 1) (0 :: cs) := by
    intro s' l1 l2 l3
    rw [Rep, e1]
    refine ⟨by simp; omega, l1, fun k hk => ?_⟩
    cases k with
    | zero => simp only [List.getD_cons_zero, Nat.sub_zero]; rw [l3]; rfl
    | succ k =>
      simp only [List.getD_cons_succ]
      rw [h3 k (by omega), show d.toNat + 1 - (k + 1) = d.toNat - k by omega, l2 _ (by omega)]
  split
  · rename_i hlt
    have hlt' : d.toNat + 1 < s.length := by rw [← e1]; exact (lt_bsize hs).1 hlt
    apply key
    · simp [bset]; omega
    · intro j hj; simp only [bset, List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]
    · simp only [bset, List.getD_eq_getElem?_getD, e1]; rw [List.getElem?_set_self (by omega)]; rfl
  · rename_i hlt
    have hle : s.length ≤ d.toNat + 1 := by
      have := (not_congr (lt_bsize (p := d + 1) hs)).1 hlt; rw [e1] at this; omega
    have hseq : s.length = d.toNat + 1 := by omega
    apply key
    · simp [bpush]; omega
    · intro j hj; simp only [bpush, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
    · simp only [bpush, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega)]; simp [hseq]

theorem rep_len1 {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) : cs.length = 1 ↔ d = 0 := by
  rw [h.1]; constructor
  · intro e; apply UInt64.toNat_inj.1; simp; omega
  · intro e; subst e; simp

theorem rep_zero {s : Buf} {cs : List Nat} (h : Rep s 0 cs) : Rep (bset s 0 0) 0 [0] := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp, by simp [bset] at h2 ⊢; omega, fun k hk => ?_⟩
  simp at hk; subst hk; simp [bset, show 0 < s.length by simpa using h2]

end DsSpec

namespace DsSpec
open C

/-! ### a constructor with names (t369, t370, t371) -/
theorem ite_or {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : (if c then a else b) = x) : (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases e : c
  · exact .inl ⟨e, by rwa [ite_eq_left e] at h⟩
  · exact .inr ⟨e, by rwa [ite_eq_right e] at h⟩
theorem cnames_mono : ∀ (f : Nat) (l : List UInt64) (x : List (List UInt64) × List UInt64), cnames f l = some x → ∀ (k : Nat), cnames (f + k) l = some x
  | 0, _, _, h, _ => by simp [cnames] at h
  | f + 1, l, x, h, k => by
    rw [show f + 1 + k = (f + k) + 1 by omega]
    simp only [cnames] at h ⊢
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hs]; simp only [Option.bind_some] at h ⊢
    split at h
    · rename_i c; rw [ite_eq_left c]; exact h
    · rename_i c; rw [ite_eq_right c]
      split at h
      · rename_i c2; rw [ite_eq_left c2]
        obtain ⟨⟨ws, r2⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        rw [cnames_mono f _ _ hl k]; exact congrArg some he
      · cases h

/-- the names after a constructor, and the `let`s for them -/
theorem t369_sound : ∀ (n : Nat) (t : Buf) (j k : UInt64) (o : Buf), t.length < 16777216 → j.toNat ≤ t.length → k.toNat ≤ 10 →
    ∀ (q : UInt64) (o1 : Buf), t369 n t j k o = (q, o1) → q ≠ 0 →
    ∃ ns, cnames (t.length - j.toNat) (t.drop j.toNat) = some (ns, t.drop q.toNat) ∧ o1 = o ++ List.replicate ns.length 8 ∧ j.toNat < q.toNat ∧
      q.toNat ≤ t.length ∧ ns.length + k.toNat ≤ 10 ∧
      ∀ (m : Nat) (x y : UInt64) (o' : Buf), t.length - j.toNat ≤ m → x.toNat ≤ y.toNat → y.toNat ≤ t.length →
        t371 m t j k x y o' = o' ++ clets (14 :: slice t x.toNat y.toNat ++ [0]) k.toNat ns
  | 0, _, _, _, _, _, _, _, q, o1, h, hq => by simp only [t369, Prod.mk.injEq] at h; exact absurd h.1.symm hq
  | n + 1, t, j, k, o, ht, hj, hk, q, o1, h, hq => by
    simp only [t369] at h
    by_cases c19 : bget t j = 19
    · rw [ite_eq_left (by simpa using c19)] at h
      have hl := bget_pos c19 (by decide)
      have hj1 := add1 (p := j) (by omega)
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨F, hF⟩ : ∃ F, t.length - j.toNat = F + 1 := ⟨t.length - j.toNat - 1, by omega⟩
      refine ⟨[], ?_, by simp, by omega, by omega, by simpa using hk, ?_⟩
      · rw [hF, drop_bget c19 (by decide), hj1]; simp [cnames, splitTok]
      · intro m x y o' hm _ _
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [t371]; rw [ite_eq_right (by simp [c19])]; simp [clets]
    rw [ite_eq_right (by simpa using c19)] at h
    rcases ite_or h with ⟨c, h⟩ | ⟨-, h⟩
    case inr => cases h; exact absurd rfl hq
    have k14 : bget t j = 14 := by
      by_cases e' : bget t j = 14
      · exact e'
      · rw [ite_eq_right (by simpa using e')] at c; exact absurd c (by decide)
    rw [ite_eq_left (show (bget t j == 14) = true by simpa using k14)] at c
    have c1 : t0 t j ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at c; exact absurd c (by decide)
    rw [ite_eq_right (by simpa using c1)] at c
    have c2 : ¬ (t329 t j == 1) = true := by intro e'; rw [ite_eq_left e'] at c; exact absurd c (by decide)
    rw [ite_eq_right c2] at c
    have c3 : k.toNat < 10 := by
      by_cases e' : k < 10
      · simpa using UInt64.lt_iff_toNat_lt.1 e'
      · rw [ite_eq_right e'] at c; exact absurd c (by decide)
    have hjl := bget_pos k14 (by decide)
    obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
    have hd : hasDot (slice t j.toNat (t0 t j).toNat).tail = false := by
      by_cases e' : hasDot (slice t j.toNat (t0 t j).toNat).tail = true
      · exact absurd ((t329_eq t j ht hjl c1).2 ⟨k14, e'⟩) c2
      · simpa using e'
    have hhead := slice_head t j.toNat (t0 t j).toNat e1 e2
    rw [← BufL.bget_eq_getD, k14] at hhead
    have hk1 := add1 (p := k) (by omega)
    obtain ⟨ns, a1, a2, a3, a4, a5, a6⟩ := t369_sound n t (t0 t j) (k + 1) _ ht e2 (by omega) q o1 h hq
    rw [hk1] at a5 a6
    obtain ⟨F, hF⟩ : ∃ F, t.length - j.toNat = F + 1 := ⟨t.length - j.toNat - 1, by omega⟩
    refine ⟨slice t j.toNat (t0 t j).toNat :: ns, ?_, ?_, by omega, a4, by simp; omega, ?_⟩
    · rw [hF]; simp only [cnames, e3, Option.bind_some]
      rw [ite_eq_right (by intro e'; rw [e'] at hhead; exact absurd hhead (by decide)), ite_eq_left ⟨hhead, hd⟩]
      have := cnames_mono _ _ _ a1 (F - (t.length - (t0 t j).toNat))
      rw [show t.length - (t0 t j).toNat + (F - (t.length - (t0 t j).toNat)) = F by omega] at this
      rw [this]; rfl
    · rw [a2]; simp [bpush, List.replicate_succ]
    · intro m x y o' hm hxy hy
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [t371]; rw [ite_eq_left (by simpa using k14), a6 m x y _ (by omega) hxy hy, t4_eq t j _ ht e1 e2]
      simp only [clets]
      by_cases hw : slice t j.toNat (t0 t j).toNat = WILD
      · simp [hw]
      · simp only [hw, ite_false]
        rw [ite_eq_right (by decide), t6_eq _ t _ _ _ ht e2 (by omega) (by omega), t6_eq _ t _ _ _ ht hy hxy (by omega)]
        have hk' : UInt64.ofNat k.toNat = k := by simp
        have hd' : (14 :: slice t x.toNat y.toNat ++ [0] : List UInt64).dropLast = 14 :: slice t x.toNat y.toNat := by rw [List.dropLast_append_of_ne_nil (by simp)]; simp
        rw [DotSpec.fldN, hd', hk']; simp [bpush, MU]

theorem identTok_last : ∀ (n : Nat) (l w r : List UInt64), l.length ≤ n → identTok l = some (w, r) → w = w.dropLast ++ [0]
  | 0, l, w, r, hl, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [identTok] at h
  | n + 1, l, w, r, hl, h => by
    unfold identTok at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨⟨w', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [List.length_cons] at hl
      have := identTok_last n _ _ _ (by omega) h1
      cases w' with
      | nil => simp at this
      | cons a l => simpa [List.dropLast] using this
    · cases h
theorem slice_dropLast {t : Buf} {i e : Nat} (h : i < e) (h2 : e ≤ t.length) : slice t i (e - 1) = (slice t i e).dropLast := by
  unfold slice; rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; simp; omega

/-- a pattern that starts with a name with a dot is a constructor, with names or without -/
theorem dotArm {n : Nat} {l r r2 a : List UInt64} {p : Pat} (h : (match splitTok r with
      | some (b, _) => if b.head? = some 14 then (cnames n r).map fun (ns, r2) => (Pat.con a ns, r2) else (ctrs n l).map fun (ws, r2) => (Pat.ctr ws, r2)
      | none => none) = some (p, r2)) :
    (∃ ns, p = .con a ns ∧ cnames n r = some (ns, r2)) ∨ (∃ ws, p = .ctr ws ∧ ctrs n l = some (ws, r2)) := by
  split at h
  · split at h <;> (obtain ⟨⟨x, y⟩, h1, he⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he)
    · exact .inl ⟨x, rfl, h1⟩
    · exact .inr ⟨x, rfl, h1⟩
  · cases h

/-- the last part of a name: the characters from `t370` on -/
theorem t370_eq : ∀ (n : Nat) (t : Buf) (i : UInt64) (w r : List UInt64), t.length < 16777216 → i.toNat ≤ t.length → identTok (t.drop i.toNat) = some (w, r) → w.length ≤ n →
    ∃ p : Nat, (t370 n t i).toNat = p ∧ i.toNat ≤ p ∧ p < i.toNat + w.length ∧ i.toNat + w.length ≤ t.length ∧ lastP w = 14 :: slice t p (i.toNat + w.length - 1) ++ [0]
  | n, t, i, w, r, ht, hi, h, hn => by
    have hh := hasDot_ident _ _ _ _ (Nat.le_refl _) h
    have hap := identTok_app _ _ (Nat.le_refl _) h
    have hle : i.toNat + w.length ≤ t.length := by have := congrArg List.length hap; simp at this; omega
    have hsl : slice t i.toNat (i.toNat + w.length) = w := by simp only [slice, hap]; simp
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero => have : w = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; unfold identTok at h; split at h <;> simp at h
      | succ n => exact ⟨n, rfl⟩
    have T := t328_eq 16777216 t i ht hi (by omega)
    rw [hh] at T
    simp only [t370]
    generalize hl : t.drop i.toNat = l at h hap
    unfold identTok at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_right (by rw [T]; simp [hasDot])]
      exact ⟨i.toNat, rfl, by omega, by simp, hle, by simp [lastP, slice]⟩
    · rename_i b r'
      obtain ⟨⟨w', r1⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      by_cases hd : hasDot (1 :: b :: w') = true
      · rw [ite_eq_left (T.2 hd)]
        simp only [List.length_cons] at hn hle ⊢
        have i2 := add2 (p := i) (by omega)
        obtain ⟨p, a1, a2, a3, a4, a5⟩ := t370_eq n t (i + 2) w' r1 ht (by omega) (by rw [i2, ← List.drop_drop, hl]; exact h1) (by omega)
        rw [i2] at a2 a3 a4 a5
        exact ⟨p, a1, by omega, by omega, hle, by simp only [lastP, hd, ite_true]; rw [a5, show i.toNat + 2 + w'.length - 1 = i.toNat + (w'.length + 1 + 1) - 1 by omega]⟩
      · rw [ite_eq_right (fun e => hd (T.1 e))]
        refine ⟨i.toNat, rfl, by omega, by simp, hle, ?_⟩
        simp only [lastP, hd, Bool.false_eq_true, ite_false]
        have hz : w' = w'.dropLast ++ [0] := identTok_last _ _ _ _ (Nat.le_refl _) h1
        have hs2 : slice t i.toNat (i.toNat + (1 :: b :: w').length - 1) = (1 :: b :: w').dropLast := by
          rw [slice_dropLast (by simp) hle, hsl]
        rw [hs2]
        cases w' with
        | nil => simp at hz
        | cons a l => simpa [List.dropLast] using hz
    · cases h


theorem bT {a b : UInt64} (h : a = b) : (a == b) = true := by simp [h]
theorem bF {a b : UInt64} (h : a ≠ b) : (a == b) = false := by simpa using h

theorem b01 : ((0 : UInt64) == 1) = false := by decide
theorem b11 : ((1 : UInt64) == 1) = true := by decide

theorem cell_lt (c : Bool) : (cell c).toUInt64.toNat = cell c ∧ (cell c).toUInt64.toNat < 4 := by
  cases c <;> simp [cell]

/-- an arm of a match on an enum, or the first arm of any match -/
theorem t327_sound (t : Buf) (j f : UInt64) (o : Buf) (ht : t.length < 16777216) (hj : j.toNat ≤ t.length)
    (q : UInt64) (o1 : Buf) (h : t327 t j f o = (q, o1)) (hq : q ≠ 0) :
    ∃ p pos w c, pat (t.drop j.toNat) = some (p, t.drop pos) ∧ (if (f == 1) = true then arm1 p else armE false p) = some (w, c) ∧
      o1 = o ++ w ∧ j.toNat < pos ∧ pos ≤ t.length ∧ (q >>> 2).toNat = pos ∧ (t349 q).toNat = c ∧ c < 7 := by
  unfold t327 at h
  have hp : ∀ pos : Nat, pos ≤ t.length → (pos.toUInt64).toNat = pos := fun pos h => by simp; omega
  by_cases c2 : (t329 t j == 1) = true
  · rw [ite_eq_left c2] at h
    have k14 : bget t j = 14 := by
      by_cases e' : bget t j = 14
      · exact e'
      · unfold t329 at c2; rw [ite_eq_right (by simpa using e')] at c2; exact absurd c2 (by decide)
    have hjl := bget_pos k14 (by decide)
    rcases ite_or h with ⟨c0, h⟩ | ⟨c0, h⟩
    · have c1 : t0 t j ≠ 0 := by intro e'; simp only [e'] at c0; exact absurd c0 (by simp)
      rw [ite_eq_right (by simpa using c1)] at c0
      have b14 : bget t (t0 t j) = 14 := by simpa using c0
      have c3 := (t329_eq t j ht hjl c1).1 c2
      obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
      have hhead := slice_head t j.toNat _ e1 e2
      rw [← BufL.bget_eq_getD, k14] at hhead
      generalize hT : t369 16777216 t (t0 t j) 1 (t6 16777216 t j (t0 t j) (t26 o (if (f == 1) = true then 109 else 110))) = T at h
      obtain ⟨q', o2⟩ := T
      simp only at h
      rcases ite_or h with ⟨-, h⟩ | ⟨c4, h⟩
      · cases h; exact absurd rfl hq
      have c4 : q' ≠ 0 := by simpa using c4
      simp only [Prod.mk.injEq] at h
      obtain ⟨ns, a1, a2, a3, a4, a5, a6⟩ := t369_sound _ t (t0 t j) 1 _ ht e2 (by decide) q' o2 hT c4
      simp only [show (1 : UInt64).toNat = 1 from rfl] at a5 a6
      -- the name of the constructor, and its last part
      have hj1 := add1 (p := j) (by omega)
      have e3' := e3
      rw [drop_cons' hjl, ← BufL.bget_eq_getD, k14] at e3'
      simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at e3'
      obtain ⟨w, r, b1, b2, b3⟩ := e3'
      rw [← hj1] at b1
      have wl : w.length + 1 = (t0 t j).toNat - j.toNat := by
        have := congrArg List.length b2; rw [slice_len (by omega) e2] at this; simpa using this
      obtain ⟨p, p1, p2, p3, p4, p5⟩ := t370_eq 16777216 t (j + 1) w r ht (by omega) b1 (by omega)
      have hE : (t0 t j - 1).toNat = j.toNat + 1 + w.length - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
      have hL := a6 16777216 (t370 16777216 t (j + 1)) (t0 t j - 1) (t26 o2 33) (by omega) (by omega) (by omega)
      rw [p1, hE] at hL; rw [hj1] at p5; rw [← p5, h.2] at hL
      -- the first token after it is a name
      have hb : ∃ x r', splitTok (t.drop (t0 t j).toNat) = some (x, r') ∧ x.head? = some 14 := by
        obtain ⟨F, hF⟩ : ∃ F, t.length - (t0 t j).toNat = F + 1 := ⟨t.length - (t0 t j).toNat - 1, by have := bget_pos b14 (by decide); omega⟩
        rw [hF] at a1; simp only [cnames] at a1
        obtain ⟨⟨x, r'⟩, hs, -⟩ := Option.bind_eq_some_iff.1 a1
        refine ⟨x, r', hs, ?_⟩
        have := splitTok_app hs
        rw [drop_bget b14 (by decide)] at this hs
        simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hs
        obtain ⟨_, _, -, h5, -⟩ := hs; rw [← h5]; rfl
      obtain ⟨x, r', hs, hx⟩ := hb
      have hq2 : q = q'.toNat.toUInt64 * 4 + 0 := by rw [← h.1]; simp
      obtain ⟨u1, u2⟩ := qpack q'.toNat 0 (by omega) (by decide)
      rw [← hq2] at u1 u2
      refine ⟨.con (slice t j.toNat (t0 t j).toNat) ns, q'.toNat, (if (f == 1) = true then [109] else [110]) ++ slice t j.toNat (t0 t j).toNat ++ List.replicate ns.length 8 ++ [33] ++ clets (lastP w) 1 ns,
        6, ?_, ?_, ?_, by omega, a4, ?_, ?_, by omega⟩
      · unfold pat; rw [e3]; simp only [Option.bind_some]
        rw [ite_eq_right (by rw [hhead]; decide), ite_eq_right (by
          intro e'; have := c3.2; rw [e'] at this; exact absurd this (by decide)), ite_eq_left hhead, ite_eq_left c3.2, hs]
        simp only [hx, ite_true]
        have := cnames_mono _ _ _ a1 (t.length - j.toNat - (t.length - (t0 t j).toNat))
        rw [show t.length - (t0 t j).toNat + (t.length - j.toNat - (t.length - (t0 t j).toNat)) = t.length - j.toNat by omega] at this
        rw [List.length_drop, this]; rfl
      · have e9 : ¬ 9 < ns.length := by omega
        have ew : (slice t j.toNat (t0 t j).toNat).tail = w := by rw [← b2]; rfl
        cases (f == 1) <;> simp only [arm1, armE, e9, ite_false, ew, Bool.false_eq_true, ite_true]
      · rw [hL, a2, t6_eq _ t _ _ _ ht e2 (by omega) (by omega)]
        cases (f == 1) <;> simp [bpush]
      · rw [u1]; exact hp _ a4
      · unfold t349; rw [u2]; rfl
    obtain ⟨ws, pos, s1, s2, s3, s4, s5⟩ := t348_sound _ t j _ ht hj q o1 h hq
    have c1 : t0 t j ≠ 0 := by
      intro e'; rw [t348, e'] at h; simp at h; exact hq h.1.symm
    have c3 := (t329_eq t j ht hjl c1).1 c2
    obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
    have hhead := slice_head t j.toNat _ e1 e2
    rw [← BufL.bget_eq_getD, k14] at hhead
    obtain ⟨p1, p2⟩ := qpack pos 0 (by omega) (by decide)
    have p1 : (pos.toUInt64 * 4) >>> 2 = pos.toUInt64 := by simpa using p1
    have p2 : (pos.toUInt64 * 4) &&& 3 = 0 := by simpa using p2
    refine ⟨.ctr ws, pos, (if (f == 1) = true then [109] else [110]) ++ ws ++ [33], 6, ?_, ?_, ?_, s3, s4, ?_, ?_, by omega⟩
    · unfold pat; rw [e3]; simp only [Option.bind_some]
      rw [ite_eq_right (by rw [hhead]; decide), ite_eq_right (by
        intro e'; have := c3.2; rw [e'] at this; exact absurd this (by decide)), ite_eq_left hhead, ite_eq_left c3.2,
        List.length_drop, s1]
      obtain ⟨F, hF⟩ : ∃ F, t.length - j.toNat = F + 1 := ⟨t.length - j.toNat - 1, by omega⟩
      rw [hF] at s1; simp only [ctrs, e3, Option.bind_some] at s1
      rw [ite_eq_left ⟨hhead, c3.2⟩] at s1
      split at s1
      · rename_i r' hr; rw [hr]; rfl
      · rename_i r' hr; rw [hr]; rfl
      · cases s1
    · cases (f == 1) <;> rfl
    · rw [s2]; cases (f == 1) <;> simp [bpush]
    · rw [s5, p1]; exact hp pos s4
    · unfold t349; rw [s5, p2]; rfl
  rw [ite_eq_right c2] at h
  have nc : ∀ p r, pat (t.drop j.toNat) = some (p, r) → j.toNat < t.length → t0 t j ≠ 0 → ∀ ws, p ≠ .ctr ws := by
    intro p r hp hjl c1 ws e'; subst e'
    obtain ⟨e1, e2, e3⟩ := t0_sound t j ht hjl c1
    have hhead := slice_head t j.toNat _ e1 e2
    rw [← BufL.bget_eq_getD] at hhead
    unfold pat at hp; rw [e3] at hp; simp only [Option.bind_some] at hp
    split at hp
    · split at hp
      · cases hp
      · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
    split at hp
    · split at hp <;> cases hp
    split at hp
    · rename_i h14
      split at hp
      · rename_i hd; exact c2 ((t329_eq t j ht hjl c1).2 ⟨by simpa [hhead] using h14, hd⟩)
      · split at hp <;> cases hp
    split at hp
    · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
      simp only at hp; split at hp
      · split at hp
        · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
          simp only at hp; split at hp
          · split at hp <;> cases hp
          · cases hp
        · cases hp
      · cases hp
    · cases hp
  have pre : ∀ (f : UInt64) (o o1 : Buf) (q : UInt64), t7 t j f o = (q, o1) → q ≠ 0 → j.toNat < t.length ∧ t0 t j ≠ 0 := by
    intro f o o1 q h hq
    unfold t7 at h; simp only at h
    have c0 : j < bsize t := by
      by_cases e' : j < bsize t
      · exact e'
      · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left c0] at h
    refine ⟨(lt_bsize ht).1 c0, ?_⟩
    intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
  have cel : ∀ (pos : Nat) (cc : Bool) (q : UInt64), pos ≤ t.length → q = pos.toUInt64 * 4 + (cell cc).toUInt64 →
      (q >>> 2).toNat = pos ∧ (t349 q).toNat = cell cc ∧ (q &&& 3) = (cell cc).toUInt64 := by
    intro pos cc q h1 h2
    obtain ⟨p1, p2⟩ := qpack pos (cell cc).toUInt64 (by omega) (cell_lt cc).2
    rw [← h2] at p1 p2
    refine ⟨by rw [p1]; exact hp pos h1, ?_, p2⟩
    unfold t349; rw [p2]; cases cc <;> rfl
  by_cases hf : (f == 1) = true
  · rw [ite_eq_left hf] at h; simp only [hf, ite_true]
    obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, s6⟩ := t7_sound t j 1 o ht q o1 h hq
    obtain ⟨u1, u2⟩ := pre _ _ _ _ h hq
    have := nc _ _ s1 u1 u2
    obtain ⟨v1, v2, -⟩ := cel pos cc q s5 s6
    refine ⟨p, pos, w, cell cc, s1, ?_, s3, s4, s5, v1, v2, by cases cc <;> decide⟩
    rw [show ((1 : UInt64) == 1) = true by decide] at s2
    unfold arm1; cases p with
    | ctr ws => exact absurd rfl (this ws)
    | con _ _ => simp [armCode] at s2
    | _ => rw [s2]; rfl
  · rw [ite_eq_right hf] at h; simp only [hf, Bool.false_eq_true, ite_false]
    generalize hT : t7 t j 0 (bpush o 110) = T at h
    obtain ⟨q', o1'⟩ := T
    simp only at h
    by_cases h2 : ((q' &&& 3) == 2) = true
    · rw [ite_eq_left h2] at h; cases h
      obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, s6⟩ := t7_sound t j 0 _ ht q o1 hT hq
      obtain ⟨u1, u2⟩ := pre _ _ _ _ hT hq
      have := nc _ _ s1 u1 u2
      obtain ⟨v1, v2, v3⟩ := cel pos cc q s5 s6
      rw [v3] at h2
      have hcc : cc = true := by cases cc <;> first | rfl | exact absurd h2 (by decide)
      subst hcc
      rw [show ((0 : UInt64) == 1) = false by decide] at s2
      refine ⟨p, pos, 110 :: w, 2, s1, ?_, by rw [s3]; simp [bpush], s4, s5, v1, v2, by omega⟩
      cases p with
      | ctr ws => exact absurd rfl (this ws)
      | con _ _ => simp [armCode] at s2
      | lit _ => simp [armCode] at s2
      | or _ => simp [armCode] at s2
      | pair _ _ => simp [armCode] at s2
      | wild => simp only [armCode, Option.some.injEq, Prod.mk.injEq] at s2; rw [← s2.1]; rfl
      | var y =>
        simp only [armCode] at s2; simp only [armE]
        split at s2
        · cases s2
        · rename_i hy; rw [ite_eq_right hy]
          simp only [Option.some.injEq, Prod.mk.injEq] at s2; rw [← s2.1]; rfl
    · rw [ite_eq_right h2] at h; cases h; exact absurd rfl hq

/-- the C state after an arm from `t327` -/
theorem arm_stepE {i d : UInt64} {s : Buf} {cs : List Nat} {q : UInt64} {pos c : Nat}
    (hd : d.toNat ≤ i.toNat) (hs : s.length ≤ i.toNat + 1) (hr : Rep s d cs)
    (hip : i.toNat < pos) (h1 : (q >>> 2).toNat = pos) (h2 : (t349 q).toNat = c) :
    d.toNat ≤ (q >>> 2).toNat ∧ (bset s d (t349 q)).length ≤ (q >>> 2).toNat + 1 ∧ Rep (bset s d (t349 q)) d (c :: cs.tail) := by
  refine ⟨by omega, by simp only [bset, List.length_set]; omega, ?_⟩
  have := rep_set (v := t349 q) hr
  rwa [h2] at this

/-- the C state after an arm: cell, position, output -/
theorem arm_step {t : Buf} {i d : UInt64} {s : Buf} {cs : List Nat} {q : UInt64} {pos : Nat} {cc : Bool}
    (ht : t.length < 16777216) (hd : d.toNat ≤ i.toNat) (hs : s.length ≤ i.toNat + 1) (hr : Rep s d cs)
    (hip : i.toNat < pos) (hpl : pos ≤ t.length) (hq : q = pos.toUInt64 * 4 + (cell cc).toUInt64) :
    (q >>> 2).toNat = pos ∧ d.toNat ≤ (q >>> 2).toNat ∧ (bset s d (q &&& 3)).length ≤ (q >>> 2).toNat + 1 ∧
      Rep (bset s d (q &&& 3)) d (cell cc :: cs.tail) := by
  obtain ⟨p1, p2⟩ := qpack pos (cell cc).toUInt64 (by omega) (cell_lt cc).2
  rw [hq, p1, p2]
  have hp : (pos.toUInt64).toNat = pos := by simp; omega
  refine ⟨hp, by omega, by simp [bset]; omega, ?_⟩
  have := rep_set (v := (cell cc).toUInt64) hr
  rwa [(cell_lt cc).1] at this

theorem cell2_lt (c : Bool) : (cell2 c).toUInt64.toNat = cell2 c ∧ (cell2 c).toUInt64.toNat < 4 := by
  cases c <;> simp [cell2]

/-- the C state after an arm of a two-scrutinee match -/
theorem arm_step2 {t : Buf} {i d : UInt64} {s : Buf} {cs : List Nat} {q : UInt64} {pos : Nat} {cc : Bool}
    (ht : t.length < 16777216) (hd : d.toNat ≤ i.toNat) (hs : s.length ≤ i.toNat + 1) (hr : Rep s d cs)
    (hip : i.toNat < pos) (hpl : pos ≤ t.length) (hq : q = pos.toUInt64 * 4 + (cell2 cc).toUInt64) :
    (q >>> 2).toNat = pos ∧ d.toNat ≤ (q >>> 2).toNat ∧ (bset s d (q &&& 3)).length ≤ (q >>> 2).toNat + 1 ∧
      Rep (bset s d (q &&& 3)) d (cell2 cc :: cs.tail) := by
  obtain ⟨p1, p2⟩ := qpack pos (cell2 cc).toUInt64 (by omega) (cell2_lt cc).2
  rw [hq, p1, p2]
  have hp : (pos.toUInt64).toNat = pos := by simp; omega
  refine ⟨hp, by omega, by simp [bset]; omega, ?_⟩
  have := rep_set (v := (cell2 cc).toUInt64) hr
  rwa [(cell2_lt cc).1] at this

/-- the cell of the current depth -/
theorem rep_cell {s : Buf} {d : UInt64} {cs : List Nat} (hr : Rep s d cs) (k : UInt64) :
    cs.head? = some k.toNat ↔ bget s d = k := by
  rw [rep_head hr]
  constructor
  · intro e'; exact UInt64.toNat_inj.1 (by simpa using e')
  · intro e'; rw [e']

set_option maxHeartbeats 8000000 in
theorem t9_sound : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s : Buf) (c : UInt64) (o : Buf) (cs : List Nat) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → d.toNat ≤ i.toNat → s.length ≤ i.toNat + 1 → Rep s d cs →
    (c = 0 ∨ c = 1) → t.length - i.toNat < f → t9 n t i d s c o ≠ [] →
    ∃ out, go f (t.drop i.toNat) cs (c == 1) = some out ∧ t9 n t i d s c o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne => by simp [t9, bnew] at hne
  | n + 1, t, i, d, s, c, o, cs, f, ht, hi, hd, hs, hr, hc, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      have hsz : s.length < 16777216 := by omega
      have r0 : cs.head? = some 0 ↔ bget s d = 0 := rep_cell hr 0
      have r1 : cs.head? = some 1 ↔ bget s d = 1 := rep_cell hr 1
      have r2 : cs.head? = some 2 ↔ bget s d = 2 := rep_cell hr 2
      have r3 : cs.head? = some 3 ↔ bget s d = 3 := rep_cell hr 3
      have r4 : cs.head? = some 4 ↔ bget s d = 4 := rep_cell hr 4
      have r5 : cs.head? = some 5 ↔ bget s d = 5 := rep_cell hr 5
      have r6 : cs.head? = some 6 ↔ bget s d = 6 := rep_cell hr 6
      simp only [t9, ite_eq_left hlt] at hne ⊢
      have c1 : t0 t i ≠ 0 := by
        intro e'; simp only [e', beq_self_eq_true, ite_true, ite_true] at hne; exact hne rfl
      simp only [bF c1, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have hhead := slice_head t i.toNat (t0 t i).toNat e1 e2
      rw [← BufL.bget_eq_getD] at hhead
      have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
        fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
      rw [t2_eq t i _ ht e1 e2, t3_eq t i _ ht e1 e2] at hne ⊢
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      have e3' := e3
      rw [drop_cons' hl] at e3' ⊢
      simp only [go, e3', Option.bind_some]
      -- the copy step: continue at E with the token copied
      have copyIH : ∀ (c' : UInt64), (c' = 0 ∨ c' = 1) → t9 n t E d s c' (t6 16777216 t i E o) ≠ [] →
          ∃ out, go f (t.drop E.toNat) cs (c' == 1) = some out ∧ t9 n t E d s c' (t6 16777216 t i E o) = o ++ (A ++ out) := by
        intro c' hc' hn'
        obtain ⟨out, h1, h2⟩ := t9_sound n t E d s c' _ cs f ht e2 (by omega) (by omega) hr hc' (by omega) hn'
        refine ⟨out, h1, ?_⟩
        rw [h2, t6_eq _ t _ _ _ ht e2 (by omega) (by omega), hA]; simp
      rcases hc with rfl | rfl
      · -- outside a scrutinee
        simp only [show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        by_cases hm : A = MATCH
        · simp only [hm, ite_true, ite_true, show ((1 : UInt64) == 1) = true by decide] at hne ⊢
          by_cases h1 : bget s d = 1
          · simp only [bT h1, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h1, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          by_cases h3 : bget s d = 3
          · simp only [bT h3, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h3, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => e'.elim (fun e2' => h1 (r1.1 e2')) (fun e2' => h3 (r3.1 e2')))]
          obtain ⟨out, g1, g2⟩ := t9_sound n t E d _ 1 _ (4 :: cs.tail) f ht e2 (by omega) (by simp [bset]; omega)
            (rep_set (v := 4) hr) (Or.inr rfl) (by omega) hne
          refine ⟨_, by simp only [b11] at g1; rw [g1]; rfl, ?_⟩
          rw [g2, t5_eq]; simp [bpush, MU]
        simp only [hm, ite_false, ite_false, show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true] at hne ⊢
        by_cases hw : A = WITH
        · simp only [hw, ite_true, ite_true, show ((1 : UInt64) == 1) = true by decide] at hne; exact absurd rfl hne
        simp only [hw, ite_false, ite_false, show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true] at hne ⊢
        have hh := rep_head hr
        by_cases k18 : bget t i = 18
        · have hA18 : A = [18] := (single 18 (by decide) (by decide)).2 k18
          simp only [bT k18, ite_true, ite_true, hA18] at hne ⊢
          by_cases h1 : bget s d = 1
          · simp only [bT h1, ite_true, ite_true] at hne ⊢
            rw [ite_eq_left (r1.2 h1)]
            generalize hT : t7 t E 0 o = T at hne
            obtain ⟨q, o1⟩ := T
            simp only at hne
            have hq : q ≠ 0 := by intro e'; simp [e', bnew] at hne
            simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, s6⟩ := t7_sound t E 0 o ht q o1 hT hq
            obtain ⟨a1, a2, a3, a4⟩ := arm_step ht (by omega) (by omega) hr (by omega) s5 s6
            rw [s1]
            simp only [Option.bind_some]
            rw [show ((0 : UInt64) == 1) = false by decide] at s2
            rw [s2]; simp only [Option.bind_some]
            obtain ⟨out, g1, g2⟩ := t9_sound n t (q >>> 2) d _ 0 o1 _ f ht (by omega) a2 a3 a4 (Or.inl rfl) (by omega) hne
            rw [a1] at g1
            refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
            rw [g2, s3]; simp
          simp only [bF h1, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => h1 (r1.1 e'))]
          by_cases h3 : bget s d = 3
          · simp only [bT h3, ite_true, ite_true] at hne ⊢
            rw [ite_eq_left (r3.2 h3)]
            generalize hT : t64 t E 0 o = T at hne
            obtain ⟨q, o1⟩ := T
            simp only at hne
            have hq : q ≠ 0 := by intro e'; simp [e', bnew] at hne
            simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            obtain ⟨p, p2, pos, s1, s3, s4, s5, s6⟩ := t64_sound t E 0 o ht q o1 hT hq
            rw [b01] at s3 s6
            obtain ⟨a1, a2, a3, a4⟩ := arm_step2 ht (by omega) (by omega) hr (by omega) s5 s6
            rw [s1]
            simp only [Option.bind_some]
            obtain ⟨out, g1, g2⟩ := t9_sound n t (q >>> 2) d _ 0 o1 _ f ht (by omega) a2 a3 a4 (Or.inl rfl) (by omega) hne
            rw [a1] at g1
            refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
            rw [g2, s3]; simp
          simp only [bF h3, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => h3 (r3.1 e'))]
          by_cases h2 : bget s d = 2
          · simp only [bT h2, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h2, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => h2 (r2.1 e'))]
          by_cases h6 : bget s d = 6
          · simp only [bT h6, ite_true, ite_true] at hne ⊢
            rw [ite_eq_left (r6.2 h6)]
            generalize hT : t327 t E 0 o = T at hne
            obtain ⟨q, o1⟩ := T
            simp only at hne
            have hq : q ≠ 0 := by intro e'; simp [e', bnew] at hne
            simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, s6, s7, -⟩ := t327_sound t E 0 o ht e2 q o1 hT hq
            obtain ⟨a2, a3, a4⟩ := arm_stepE (i := i) hd hs hr (by omega) s6 s7
            rw [s1]
            simp only [Option.bind_some]
            rw [ite_eq_right (by decide)] at s2
            rw [s2]; simp only [Option.bind_some]
            obtain ⟨out, g1, g2⟩ := t9_sound n t (q >>> 2) d _ 0 o1 _ f ht (by omega) a2 a3 a4 (Or.inl rfl) (by omega) hne
            rw [s6] at g1
            refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
            rw [g2, s3]; simp
          simp only [bF h6, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => h6 (r6.1 e'))]
          obtain ⟨out, g1, g2⟩ := t9_sound n t E d s 0 _ cs f ht e2 (by omega) (by omega) hr (Or.inl rfl) (by omega) hne
          refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
          rw [g2]; simp [bpush]
        have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
        simp only [bF k18, Bool.false_eq_true, ite_false, ite_false, nA18] at hne ⊢
        by_cases k6 : bget t i = 6
        · have hA6 : A = [6] := (single 6 (by decide) (by decide)).2 k6
          simp only [bT k6, ite_true, ite_true, hA6] at hne ⊢
          have hE1 : E.toNat = i.toNat + 1 := by
            rw [← hE]; exact (t0_one t i ht hl (by rw [k6]; decide) (by rw [k6]; decide)).1
          have hd1 := add1 (p := d) (by omega)
          obtain ⟨out, g1, g2⟩ := t9_sound n t E (d + 1) _ 0 _ (0 :: cs) f ht e2 (by omega)
            (by split <;> simp [bset, bpush] <;> omega) (rep_push hr (by omega) hsz) (Or.inl rfl) (by omega) hne
          refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
          rw [g2]; simp [bpush]
        have nA6 : A ≠ [6] := fun e' => k6 ((single 6 (by decide) (by decide)).1 e')
        simp only [bF k6, Bool.false_eq_true, ite_false, ite_false, nA6] at hne ⊢
        by_cases k7 : bget t i = 7
        · have hA7 : A = [7] := (single 7 (by decide) (by decide)).2 k7
          simp only [bT k7, ite_true, ite_true, hA7] at hne ⊢
          by_cases h1 : bget s d = 1
          · simp only [bT h1, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h1, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          by_cases h3 : bget s d = 3
          · simp only [bT h3, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h3, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          by_cases h0 : d = 0
          · simp only [bT h0, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h0, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          have hcond : ¬ (cs.head? = some 1 ∨ cs.head? = some 3 ∨ cs.length ≤ 1) := by
            rintro (e' | e' | e')
            · exact h1 (r1.1 e')
            · exact h3 (r3.1 e')
            · apply h0; apply UInt64.toNat_inj.1; have := hr.1; simp; omega
          rw [ite_eq_right hcond]
          have hsub : (d - 1).toNat = d.toNat - 1 := by
            have hd' : d.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
            rw [UInt64.toNat_sub_of_le]; · simp
            · rw [UInt64.le_iff_toNat_le]; simp; omega
          obtain ⟨out, g1, g2⟩ := t9_sound n t E (d - 1) _ 0 _ cs.tail f ht e2 (by omega) (by simp [bset]; omega)
            (rep_pop hr h0) (Or.inl rfl) (by omega) hne
          refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
          rw [g2]; simp [bpush]
        have nA7 : A ≠ [7] := fun e' => k7 ((single 7 (by decide) (by decide)).1 e')
        simp only [bF k7, Bool.false_eq_true, ite_false, ite_false, nA7] at hne ⊢
        by_cases k1 : bget t i = 1
        · have hA1 : A = [1] := (single 1 (by decide) (by decide)).2 k1
          simp only [bT k1, ite_true, ite_true, hA1] at hne ⊢
          by_cases h0 : d = 0
          · subst h0
            simp only [beq_self_eq_true, ite_true, ite_true] at hne ⊢
            by_cases h1 : bget s 0 = 1
            · simp only [bT h1, ite_true, ite_true] at hne; exact absurd rfl hne
            simp only [bF h1, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            by_cases h3 : bget s 0 = 3
            · simp only [bT h3, ite_true, ite_true] at hne; exact absurd rfl hne
            simp only [bF h3, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            have hcond : cs.length = 1 ∧ cs.head? ≠ some 1 ∧ cs.head? ≠ some 3 :=
              ⟨(rep_len1 hr).2 rfl, fun e' => h1 (r1.1 e'), fun e' => h3 (r3.1 e')⟩
            rw [ite_eq_left hcond]
            obtain ⟨out, g1, g2⟩ := t9_sound n t E 0 _ 0 _ [0] f ht e2 (by simp) (by simp [bset]; omega)
              (rep_zero hr) (Or.inl rfl) (by omega) hne
            refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
            rw [g2]; simp [bpush]
          · simp only [bF h0, Bool.false_eq_true, ite_false, ite_false] at hne; exact absurd rfl hne
        have nA1 : A ≠ [1] := fun e' => k1 ((single 1 (by decide) (by decide)).1 e')
        simp only [bF k1, Bool.false_eq_true, ite_false, ite_false, nA1] at hne ⊢
        obtain ⟨out, g1, g2⟩ := copyIH 0 (Or.inl rfl) hne
        exact ⟨_, by simp only [b01] at g1; rw [g1]; rfl, g2⟩
      · -- inside a scrutinee
        simp only [show ((1 : UInt64) == 1) = true by decide, ite_true, ite_true] at hne ⊢
        by_cases hw : A = WITH
        · simp only [hw, ite_true, ite_true, show ((1 : UInt64) == 1) = true by decide] at hne ⊢
          by_cases h18 : bget t E = 18
          · simp only [bT h18, ite_true, ite_true] at hne ⊢
            rw [drop_bget h18 (by decide)]
            simp only
            have hE1 := add1 (p := E) (by omega)
            have l18 := bget_pos h18 (by decide)
            by_cases h4 : bget s d = 4
            · simp only [bT h4, ite_true, ite_true] at hne ⊢
              rw [ite_eq_left (r4.2 h4)]
              generalize hT : t327 t (E + 1) 1 (bpush o 13) = T at hne
              obtain ⟨q, o1⟩ := T
              simp only at hne
              have hq : q ≠ 0 := by intro e'; simp [e', bnew] at hne
              simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
              obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, a1, s7, -⟩ := t327_sound t (E + 1) 1 _ ht (by omega) q o1 hT hq
              rw [hE1] at s1 s4
              obtain ⟨a2, a3, a4⟩ := arm_stepE (i := i) hd hs hr (by omega) a1 s7
              rw [s1]
              simp only [Option.bind_some]
              rw [ite_eq_left (by decide)] at s2
              rw [s2]; simp only [Option.bind_some]
              obtain ⟨out, g1, g2⟩ := t9_sound n t (q >>> 2) d _ 0 o1 _ f ht (by omega) a2 a3 a4 (Or.inl rfl) (by omega) hne
              rw [a1] at g1
              refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
              rw [g2, s3]; simp [bpush]
            simp only [bF h4, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            rw [ite_eq_right (fun e' => h4 (r4.1 e'))]
            by_cases h5 : bget s d = 5
            · simp only [bT h5, ite_true, ite_true] at hne ⊢
              rw [ite_eq_left (r5.2 h5)]
              generalize hT : t64 t (E + 1) 1 (bpush o 13) = T at hne
              obtain ⟨q, o1⟩ := T
              simp only at hne
              have hq : q ≠ 0 := by intro e'; simp [e', bnew] at hne
              simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
              obtain ⟨p, p2, pos, s1, s3, s4, s5, s6⟩ := t64_sound t (E + 1) 1 _ ht q o1 hT hq
              rw [hE1] at s1 s4
              rw [b11] at s3 s6
              obtain ⟨a1, a2, a3, a4⟩ := arm_step2 ht (by omega) (by omega) hr (by omega) s5 s6
              rw [s1]
              simp only [Option.bind_some]
              obtain ⟨out, g1, g2⟩ := t9_sound n t (q >>> 2) d _ 0 o1 _ f ht (by omega) a2 a3 a4 (Or.inl rfl) (by omega) hne
              rw [a1] at g1
              refine ⟨_, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
              rw [g2, s3]; simp [bpush]
            · simp only [bF h5, Bool.false_eq_true, ite_false, ite_false] at hne; exact absurd rfl hne
          · simp only [bF h18, Bool.false_eq_true, ite_false, ite_false] at hne; exact absurd rfl hne
        simp only [hw, ite_false, ite_false, show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true] at hne ⊢
        by_cases hm : A = MATCH
        · simp only [hm, ite_true, ite_true, show ((1 : UInt64) == 1) = true by decide] at hne; exact absurd rfl hne
        simp only [hm, ite_false, ite_false, show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true] at hne ⊢
        by_cases k18 : bget t i = 18
        · simp only [bT k18, ite_true, ite_true] at hne; exact absurd rfl hne
        simp only [bF k18, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        by_cases k19 : bget t i = 19
        · simp only [bT k19, ite_true, ite_true] at hne; exact absurd rfl hne
        simp only [bF k19, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
        have nA19 : A ≠ [19] := fun e' => k19 ((single 19 (by decide) (by decide)).1 e')
        rw [ite_eq_right (by simp [nA18, nA19])]
        by_cases k15 : bget t i = 15
        · have hA15 : A = [15] := (single 15 (by decide) (by decide)).2 k15
          simp only [bT k15, ite_true, ite_true] at hne ⊢
          rw [ite_eq_left hA15]
          by_cases h4 : bget s d = 4
          · simp only [bT h4, ite_true, ite_true] at hne ⊢
            rw [ite_eq_left (r4.2 h4)]
            obtain ⟨out, g1, g2⟩ := t9_sound n t E d _ 1 _ (5 :: cs.tail) f ht e2 (by omega) (by simp [bset]; omega)
              (rep_set (v := 5) hr) (Or.inr rfl) (by omega) hne
            refine ⟨_, by simp only [b11] at g1; rw [g1]; rfl, ?_⟩
            rw [g2, t65_eq]; simp [bpush, MU2]
          simp only [bF h4, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => h4 (r4.1 e'))]
          by_cases h5 : bget s d = 5
          · simp only [bT h5, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h5, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          rw [ite_eq_right (fun e' => h5 (r5.1 e'))]
          obtain ⟨out, g1, g2⟩ := t9_sound n t E d s 1 _ cs f ht e2 (by omega) (by omega) hr (Or.inr rfl) (by omega) hne
          refine ⟨_, by simp only [b11] at g1; rw [g1]; rfl, ?_⟩
          rw [g2]; simp [bpush]
        have nA15 : A ≠ [15] := fun e' => k15 ((single 15 (by decide) (by decide)).1 e')
        simp only [bF k15, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        rw [ite_eq_right nA15]
        by_cases k6 : bget t i = 6
        · have hA6 : A = [6] := (single 6 (by decide) (by decide)).2 k6
          simp only [bT k6, ite_true, ite_true] at hne ⊢
          rw [ite_eq_left hA6]
          have hd1 := add1 (p := d) (by omega)
          obtain ⟨out, g1, g2⟩ := t9_sound n t E (d + 1) _ 1 _ (0 :: cs) f ht e2 (by omega)
            (by split <;> simp [bset, bpush] <;> omega) (rep_push hr (by omega) hsz) (Or.inr rfl) (by omega) hne
          refine ⟨_, by simp only [b11] at g1; rw [g1]; rfl, ?_⟩
          rw [g2]; simp [bpush]
        have nA6 : A ≠ [6] := fun e' => k6 ((single 6 (by decide) (by decide)).1 e')
        simp only [bF k6, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        rw [ite_eq_right nA6]
        by_cases k7 : bget t i = 7
        · have hA7 : A = [7] := (single 7 (by decide) (by decide)).2 k7
          simp only [bT k7, ite_true, ite_true] at hne ⊢
          rw [ite_eq_left hA7]
          by_cases h0c : bget s d = 0
          · simp only [bT h0c, ite_true, ite_true] at hne ⊢
            by_cases h0 : d = 0
            · simp only [bT h0, ite_true, ite_true] at hne; exact absurd rfl hne
            simp only [bF h0, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
            have hd' : d.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
            have hcond : cs.head? = some 0 ∧ 1 < cs.length := ⟨r0.2 h0c, by have := hr.1; omega⟩
            rw [ite_eq_left hcond]
            have hsub : (d - 1).toNat = d.toNat - 1 := by
              rw [UInt64.toNat_sub_of_le]; · simp
              · rw [UInt64.le_iff_toNat_le]; simp; omega
            obtain ⟨out, g1, g2⟩ := t9_sound n t E (d - 1) _ 1 _ cs.tail f ht e2 (by omega) (by simp [bset]; omega)
              (rep_pop hr h0) (Or.inr rfl) (by omega) hne
            refine ⟨_, by simp only [b11] at g1; rw [g1]; rfl, ?_⟩
            rw [g2]; simp [bpush]
          · simp only [bF h0c, Bool.false_eq_true, ite_false, ite_false] at hne; exact absurd rfl hne
        have nA7 : A ≠ [7] := fun e' => k7 ((single 7 (by decide) (by decide)).1 e')
        simp only [bF k7, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        rw [ite_eq_right nA7]
        obtain ⟨out, g1, g2⟩ := copyIH 1 (Or.inr rfl) hne
        exact ⟨_, by simp only [b11] at g1; rw [g1]; rfl, g2⟩
    · -- the end of the text
      have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t9, ite_eq_right hlt] at hne ⊢
      rw [hiE, List.drop_length]
      simp only [go]
      rcases hc with rfl | rfl
      · simp only [show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
        by_cases h0 : d = 0
        · subst h0
          simp only [beq_self_eq_true, ite_true, ite_true] at hne ⊢
          by_cases h1 : bget s 0 = 1
          · simp only [bT h1, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h1, Bool.false_eq_true, ite_false, ite_false] at hne ⊢
          by_cases h3 : bget s 0 = 3
          · simp only [bT h3, ite_true, ite_true] at hne; exact absurd rfl hne
          simp only [bF h3, Bool.false_eq_true, ite_false, ite_false]
          have hcond : (!false) = true ∧ cs.length = 1 ∧ cs.head? ≠ some 1 ∧ cs.head? ≠ some 3 :=
            ⟨rfl, (rep_len1 hr).2 rfl, fun e' => h1 ((rep_cell hr 1).1 e'), fun e' => h3 ((rep_cell hr 3).1 e')⟩
          rw [ite_eq_left hcond]; exact ⟨[], rfl, by simp⟩
        · simp only [bF h0, Bool.false_eq_true, ite_false, ite_false] at hne; exact absurd rfl hne
      · simp only [show ((1 : UInt64) == 1) = true by decide, ite_true, ite_true] at hne; exact absurd rfl hne

end DsSpec

namespace DsSpec
open C

/-! ### no redundant arm (`t12` sound for `dupOk`) -/

/-- the (match number, literal) pairs recorded in `u` (entries: number, 8 value words) -/
def seenOf : List UInt64 → List (Nat × List UInt64)
  | k :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: rest => (k.toNat, [5, w1, w2, w3, w4, w5, w6, w7, w8]) :: seenOf rest
  | _ => []

theorem seenOf_app : ∀ (u : List UInt64) (e : List UInt64), u.length % 9 = 0 → e.length = 9 →
    seenOf (u ++ e) = seenOf u ++ seenOf e
  | [], e, _, _ => by simp [seenOf]
  | k :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: rest, e, hu, he => by
    simp only [List.cons_append, seenOf]
    rw [seenOf_app rest e (by simp at hu; omega) he]
  | [_], _, hu, _ => by simp at hu
  | [_, _], _, hu, _ => by simp at hu
  | [_, _, _], _, hu, _ => by simp at hu
  | [_, _, _, _], _, hu, _ => by simp at hu
  | [_, _, _, _, _], _, hu, _ => by simp at hu
  | [_, _, _, _, _, _], _, hu, _ => by simp at hu
  | [_, _, _, _, _, _, _], _, hu, _ => by simp at hu
  | [_, _, _, _, _, _, _, _], _, hu, _ => by simp at hu

/-- the literal word at `j` -/
def litAt (t : Buf) (j : UInt64) : List UInt64 :=
  [5, bget t (j + 1), bget t (j + 2), bget t (j + 3), bget t (j + 4), bget t (j + 5), bget t (j + 6), bget t (j + 7), bget t (j + 8)]

theorem t15_eq (u : Buf) (id : UInt64) (t : Buf) (j : UInt64) :
    t15 u id t j = u ++ [id, bget t (j + 1), bget t (j + 2), bget t (j + 3), bget t (j + 4), bget t (j + 5), bget t (j + 6),
      bget t (j + 7), bget t (j + 8)] := by simp [t15, bpush]

theorem t15_seen (u : Buf) (id : UInt64) (t : Buf) (j : UInt64) (hu : u.length % 9 = 0) :
    seenOf (t15 u id t j) = seenOf u ++ [(id.toNat, litAt t j)] ∧ (t15 u id t j).length = u.length + 9 := by
  rw [t15_eq]; refine ⟨?_, by simp⟩
  rw [seenOf_app _ _ hu (by simp)]; simp [seenOf, litAt]

theorem t14_one (u : Buf) (k : UInt64) (t : Buf) (j : UInt64) (h : t14 u k t j ≠ 1) :
    [5, bget u (k + 1), bget u (k + 2), bget u (k + 3), bget u (k + 4), bget u (k + 5), bget u (k + 6), bget u (k + 7),
      bget u (k + 8)] ≠ litAt t j := by
  intro e; apply h
  simp only [litAt, List.cons.injEq] at e
  obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := e
  simp [t14, e1, e2, e3, e4, e5, e6, e7, e8]

/-- t13 (when it says "not found") scanned every entry from `k` on -/
theorem t13_sound : ∀ (n : Nat) (u : Buf) (k id : UInt64) (t : Buf) (j : UInt64), u.length < 16777216 →
    u.length % 9 = 0 → k.toNat % 9 = 0 → k.toNat ≤ u.length → t13 n u k id t j ≠ 1 →
    (id.toNat, litAt t j) ∉ seenOf (u.drop k.toNat)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [t13] at h
  | n + 1, u, k, id, t, j, hu, h9, hk9, hk, h => by
    simp only [t13] at h
    by_cases hlt : k + 8 < bsize u
    · rw [ite_eq_left hlt] at h
      have hl : k.toNat + 8 < u.length := by
        have := (lt_bsize hu).1 hlt; rw [addU (k := 8) (by omega) (by decide)] at this; exact this
      have hk1 : (k + 9).toNat = k.toNat + 9 := add9 (by omega)
      have IH := t13_sound n u (k + 9) id t j hu h9 (by rw [hk1]; omega) (by rw [hk1]; omega)
      rw [hk1] at IH
      have hd : u.drop k.toNat = bget u k :: bget u (k + 1) :: bget u (k + 2) :: bget u (k + 3) :: bget u (k + 4) ::
          bget u (k + 5) :: bget u (k + 6) :: bget u (k + 7) :: bget u (k + 8) :: u.drop (k.toNat + 9) := by
        simp only [BufL.bget_eq_getD]
        rw [drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega),
          drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega)]
        simp only [addU (k := 1) (p := k) (by omega) (by decide), addU (k := 2) (p := k) (by omega) (by decide),
          addU (k := 3) (p := k) (by omega) (by decide), addU (k := 4) (p := k) (by omega) (by decide),
          addU (k := 5) (p := k) (by omega) (by decide), addU (k := 6) (p := k) (by omega) (by decide),
          addU (k := 7) (p := k) (by omega) (by decide), addU (k := 8) (p := k) (by omega) (by decide)]
        simp
      rw [hd]; simp only [seenOf, List.mem_cons, not_or]
      by_cases hid : bget u k = id
      · rw [ite_eq_left (bT hid)] at h
        by_cases h14 : t14 u k t j = 1
        · rw [ite_eq_left (bT h14)] at h; exact absurd rfl h
        · rw [ite_eq_right (by simpa using h14)] at h
          exact ⟨fun e => t14_one u k t j h14 (Prod.mk.inj e).2.symm, IH h⟩
      · rw [ite_eq_right (by simpa using hid)] at h
        refine ⟨fun e => hid (UInt64.toNat_inj.1 (Prod.mk.inj e).1.symm), IH h⟩
    · have hl : ¬ (k.toNat + 8 < u.length) := fun h' =>
        hlt ((lt_bsize hu).2 (by rw [addU (k := 8) (by omega) (by decide)]; exact h'))
      have : k.toNat = u.length := by omega
      rw [this, List.drop_length]; simp [seenOf]

theorem splitTok_head {l a r : List UInt64} (h : splitTok l = some (a, r)) : a.head? = l.head? := by
  match l, h with
  | k :: l', h =>
    simp only [splitTok] at h
    by_cases h5 : k = 5
    · rw [ite_eq_left h5] at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [h5]
      · cases h
    · rw [ite_eq_right h5] at h
      by_cases h14 : k = 14
      · rw [ite_eq_left h14] at h
        obtain ⟨⟨w, r'⟩, -, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [h14]
      · rw [ite_eq_right h14] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp

theorem pat_lit_head {l r w : List UInt64} (h : pat l = some (.lit w, r)) : l.head? = some 5 := by
  unfold pat at h
  obtain ⟨⟨a, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  rw [← splitTok_head hs]
  by_cases c5 : a.head? = some 5
  · exact c5
  rw [ite_eq_right c5] at h
  split at h
  · split at h <;> cases h
  split at h
  · split at h
    · rcases dotArm h with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> cases e
    · split at h <;> cases h
  split at h
  · cases h1 : (splitTok r') with
    | none => simp [h1] at h
    | some v =>
      obtain ⟨x, r1⟩ := v
      simp only [h1, Option.bind_some] at h
      split at h
      · split at h
        · obtain ⟨⟨y, r3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h; split at h
          · split at h <;> cases h
          · cases h
        · cases h
      · cases h
  · cases h

theorem lit_pat (t : Buf) (j : UInt64) (ht : t.length < 16777216) (h5 : bget t j = 5) (hl : j.toNat + 9 < t.length)
    (h19 : bget t (j + 9) = 19) : pat (t.drop j.toNat) = some (.lit (litAt t j), t.drop (j.toNat + 10)) := by
  have g : ∀ k : Nat, k ≤ 9 → bget t (j + UInt64.ofNat k) = t.getD (j.toNat + k) 0 := fun k hk => by
    rw [BufL.bget_eq_getD]; congr 1; rw [UInt64.toNat_add]; simp; omega
  have hd : t.drop j.toNat = t.getD j.toNat 0 :: t.getD (j.toNat + 1) 0 :: t.getD (j.toNat + 2) 0 :: t.getD (j.toNat + 3) 0 ::
      t.getD (j.toNat + 4) 0 :: t.getD (j.toNat + 5) 0 :: t.getD (j.toNat + 6) 0 :: t.getD (j.toNat + 7) 0 ::
      t.getD (j.toNat + 8) 0 :: t.getD (j.toNat + 9) 0 :: t.drop (j.toNat + 10) := by
    rw [drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega),
      drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega)]
  have e0 : t.getD j.toNat 0 = 5 := by rw [← BufL.bget_eq_getD]; exact h5
  have e9 : t.getD (j.toNat + 9) 0 = 19 := by rw [← g 9 (by omega)]; exact h19
  rw [hd, e0, e9]
  simp only [litAt, ← g 1 (by omega), ← g 2 (by omega), ← g 3 (by omega), ← g 4 (by omega), ← g 5 (by omega),
    ← g 6 (by omega), ← g 7 (by omega), ← g 8 (by omega)]
  simp [pat, splitTok]

/-- the literal token at `j` and what follows it -/
theorem lit_split (t : Buf) (j : UInt64) (h5 : bget t j = 5) (hl : j.toNat + 9 < t.length) (hj : j.toNat < 16777216) :
    splitTok (t.drop j.toNat) = some (litAt t j, bget t (j + 9) :: t.drop (j.toNat + 10)) := by
  have g : ∀ k : Nat, k ≤ 9 → bget t (j + UInt64.ofNat k) = t.getD (j.toNat + k) 0 := fun k hk => by
    rw [BufL.bget_eq_getD]; congr 1; rw [UInt64.toNat_add]; simp; omega
  have hd : t.drop j.toNat = t.getD j.toNat 0 :: t.getD (j.toNat + 1) 0 :: t.getD (j.toNat + 2) 0 :: t.getD (j.toNat + 3) 0 ::
      t.getD (j.toNat + 4) 0 :: t.getD (j.toNat + 5) 0 :: t.getD (j.toNat + 6) 0 :: t.getD (j.toNat + 7) 0 ::
      t.getD (j.toNat + 8) 0 :: t.getD (j.toNat + 9) 0 :: t.drop (j.toNat + 10) := by
    rw [drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega),
      drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega), drop_cons' (by omega)]
  have e0 : t.getD j.toNat 0 = 5 := by rw [← BufL.bget_eq_getD]; exact h5
  rw [hd, e0]
  simp only [litAt, ← g 1 (by omega), ← g 2 (by omega), ← g 3 (by omega), ← g 4 (by omega), ← g 5 (by omega),
    ← g 6 (by omega), ← g 7 (by omega), ← g 8 (by omega), ← g 9 (by omega)]
  simp [splitTok]

theorem pat_or_head {l r : List UInt64} {ws : List (List UInt64)} (h : pat l = some (.or ws, r)) : l.head? = some 5 := by
  unfold pat at h
  obtain ⟨⟨a, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  rw [← splitTok_head hs]
  by_cases c5 : a.head? = some 5
  · exact c5
  rw [ite_eq_right c5] at h
  split at h
  · split at h <;> cases h
  split at h
  · split at h
    · rcases dotArm h with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> cases e
    · split at h <;> cases h
  split at h
  · cases h1 : (splitTok r') with
    | none => simp [h1] at h
    | some v =>
      obtain ⟨x, r1⟩ := v
      simp only [h1, Option.bind_some] at h
      split at h
      · split at h
        · obtain ⟨⟨y, r3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
          simp only at h; split at h
          · split at h <;> cases h
          · cases h
        · cases h
      · cases h
  · cases h

/-- the literals of an or-pattern from `j` on: none is in `seen`, all are added (t61) -/
theorem t61_sound : ∀ (n : Nat) (t : Buf) (j : UInt64) (u : Buf) (id : UInt64) (seen : List (Nat × List UInt64)),
    t.length < 16777216 → j.toNat ≤ t.length → u.length % 9 = 0 → u.length ≤ j.toNat →
    (∀ x, x ∈ seen ↔ x ∈ seenOf u) → ∀ (q : UInt64) (u1 : Buf), t61 n t j u id = (q, u1) → q ≠ 0 →
    ∃ ws seen', lits (t.length - j.toNat) (t.drop j.toNat) = some (ws, t.drop q.toNat) ∧
      addLits id.toNat ws seen = some seen' ∧ (∀ x, x ∈ seen' ↔ x ∈ seenOf u1) ∧ u1.length % 9 = 0 ∧
      u1.length ≤ q.toNat ∧ j.toNat + 10 ≤ q.toNat ∧ q.toNat ≤ t.length
  | 0, _, _, _, _, _, _, _, _, _, _, q, u1, h, hq => by
    simp only [t61, Prod.mk.injEq] at h; exact absurd h.1.symm hq
  | n + 1, t, j, u, id, seen, ht, hj, hu9, hul, hseen, q, u1, h, hq => by
    simp only [t61] at h
    have hb9 : j + 9 < bsize t := by
      by_cases e' : j + 9 < bsize t
      · exact e'
      · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left hb9] at h
    have hl9 : j.toNat + 9 < t.length := by
      have := (lt_bsize ht).1 hb9; rw [add9 (by omega)] at this; exact this
    have h5 : bget t j = 5 := by
      by_cases e' : bget t j = 5
      · exact e'
      · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_left (by simpa using h5)] at h
    have h13 : t13 16777216 u 0 id t j ≠ 1 := by
      intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_right (by simpa using h13)] at h
    have nm := t13_sound _ u 0 id t j (by omega) hu9 (by simp) (by simp) h13
    simp only [UInt64.toNat_zero, List.drop_zero] at nm
    have nc : (id.toNat, litAt t j) ∉ seen := fun e => nm ((hseen _).1 e)
    obtain ⟨q1, q2⟩ := t15_seen u id t j hu9
    have hj10 := add10 (p := j) (by omega)
    have hseen' : ∀ x, x ∈ (id.toNat, litAt t j) :: seen ↔ x ∈ seenOf (t15 u id t j) := fun x => by
      rw [q1]; simp only [List.mem_cons, List.mem_append, hseen x, List.not_mem_nil, or_false]; exact or_comm
    obtain ⟨F, hF⟩ : ∃ F, t.length - j.toNat = F + 1 := ⟨t.length - j.toNat - 1, by omega⟩
    have hsp := lit_split t j h5 hl9 (by omega)
    have hh : (litAt t j).head? = some 5 := rfl
    rw [hF]; simp only [lits]; rw [hsp]; simp only [Option.bind_some]; rw [ite_eq_left hh]
    by_cases c19 : bget t (j + 9) = 19
    · rw [ite_eq_left (by simpa using c19)] at h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [c19, hj10]
      refine ⟨[litAt t j], _, rfl, ?_, hseen', by rw [q2]; omega, by rw [q2]; omega, by omega, by omega⟩
      simp [addLits, nc]
    · rw [ite_eq_right (by simpa using c19)] at h
      have c18 : bget t (j + 9) = 18 := by
        by_cases e' : bget t (j + 9) = 18
        · exact e'
        · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
      rw [ite_eq_left (by simpa using c18)] at h
      obtain ⟨ws, seen', s1, s2, s3, s4, s5, s6, s7⟩ := t61_sound n t (j + 10) (t15 u id t j) id _ ht (by rw [hj10]; omega)
        (by rw [q2]; omega) (by rw [q2, hj10]; omega) hseen' q u1 h hq
      rw [hj10] at s1 s6
      have hm := lits_mono _ _ _ s1 (F - (t.length - (j.toNat + 10)))
      rw [show t.length - (j.toNat + 10) + (F - (t.length - (j.toNat + 10))) = F by omega] at hm
      rw [c18]
      simp only [hm, Option.map_some]
      refine ⟨_, seen', rfl, ?_, s3, s4, s5, by omega, s7⟩
      simp [addLits, nc, s2]

/-- the or-pattern at `j` (a literal not followed by `=>`), as `pat` reads it -/
theorem or_pat (t : Buf) (j : UInt64) (h5 : bget t j = 5) (hl : j.toNat + 9 < t.length) (hj : j.toNat < 16777216)
    (h19 : bget t (j + 9) ≠ 19) {ws : List (List UInt64)} {r2 : List UInt64}
    (hw : lits (t.length - j.toNat) (t.drop j.toNat) = some (ws, r2)) : pat (t.drop j.toNat) = some (.or ws, r2) :=
  pat_or_eq (lit_split t j h5 hl hj) rfl (by simpa using h19) (by rw [List.length_drop]; exact hw)

/-! ### two-scrutinee arms in the redundancy check (t67, t62) -/

/-- a literal token: nine words -/
theorem lit_tok (t : Buf) (j : UInt64) (ht : t.length < 16777216) (hjl : j.toNat < t.length) (c1 : t0 t j ≠ 0)
    (k5 : bget t j = 5) (hl : (t0 t j).toNat < t.length) :
    (t0 t j).toNat = j.toNat + 9 ∧ slice t j.toNat (t0 t j).toNat = litAt t j := by
  have e : t0 t j = j + 9 := by
    unfold t0 at c1 ⊢
    rw [ite_eq_left (bT k5)] at c1 ⊢
    by_cases hb : j + 8 < bsize t
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb] at c1; exact absurd rfl c1
  have en : (t0 t j).toNat = j.toNat + 9 := by rw [e]; exact add9 (by omega)
  obtain ⟨-, -, e3⟩ := t0_sound t j ht hjl c1
  have hsp := lit_split t j k5 (by omega) (by omega)
  rw [e3] at hsp
  simp only [Option.some.injEq, Prod.mk.injEq] at hsp
  exact ⟨en, hsp.1⟩

theorem t0_lit_ne (t : Buf) (j : UInt64) (ht : t.length < 16777216) (h5 : bget t j = 5) (hl : j.toNat + 9 < t.length) :
    t0 t j ≠ 0 := by
  have hb : j + 8 < bsize t := (lt_bsize ht).2 (by rw [add8 (by omega)]; omega)
  unfold t0; rw [ite_eq_left (bT h5), ite_eq_left hb]
  intro e'; have := congrArg UInt64.toNat e'; rw [add9 (by omega)] at this; simp at this

theorem t7_zero (t : Buf) (j f : UInt64) (o : Buf) (hz : t0 t j = 0) : (t7 t j f o).1 = 0 := by
  unfold t7; simp only [hz, beq_self_eq_true, ite_true]; split <;> rfl

theorem t327_zero (t : Buf) (j f : UInt64) (o : Buf) (hz : t0 t j = 0) : (t327 t j f o).1 = 0 := by
  unfold t327
  split
  · simp only [hz, beq_self_eq_true, ite_true]; rw [ite_eq_right (by decide), t348, hz]; rfl
  split
  · exact t7_zero t j 1 o hz
  · have := t7_zero t j 0 (bpush o 110) hz
    generalize t7 t j 0 (bpush o 110) = T at this ⊢
    obtain ⟨q, o1⟩ := T
    simp only at this ⊢; subst this; rfl

theorem t67_true (t : Buf) (j : UInt64) (ht : t.length < 16777216) (h : t67 t j = 1) : isTwo (t.drop j.toNat) = true := by
  unfold t67 at h
  have c0 : j < bsize t := by
    by_cases e' : j < bsize t
    · exact e'
    · rw [ite_eq_right e'] at h; exact absurd h (by decide)
  rw [ite_eq_left c0] at h
  have c1 : t0 t j ≠ 0 := by
    intro e'; rw [ite_eq_left (by simpa using e')] at h; exact absurd h (by decide)
  rw [ite_eq_right (by simpa using c1)] at h
  have c15 : bget t (t0 t j) = 15 := by
    by_cases e' : bget t (t0 t j) = 15
    · exact e'
    · rw [ite_eq_right (by simpa using e')] at h; exact absurd h (by decide)
  obtain ⟨-, -, e3⟩ := t0_sound t j ht ((lt_bsize ht).1 c0) c1
  unfold isTwo; rw [e3, drop_bget c15 (by decide)]; rfl

theorem t67_false (t : Buf) (j : UInt64) (ht : t.length < 16777216) (hj : j.toNat ≤ t.length) (h : t67 t j ≠ 1)
    (h0 : j.toNat < t.length → t0 t j ≠ 0) : isTwo (t.drop j.toNat) = false := by
  by_cases hjl : j.toNat < t.length
  · have c1 := h0 hjl
    obtain ⟨-, -, e3⟩ := t0_sound t j ht hjl c1
    have hne : bget t (t0 t j) ≠ 15 := by
      intro e'; apply h; unfold t67
      rw [ite_eq_left ((lt_bsize ht).2 hjl), ite_eq_right (by simpa using c1), ite_eq_left (by simpa using e')]
    unfold isTwo; rw [e3]
    by_cases hEl : (t0 t j).toNat < t.length
    · rw [drop_cons' hEl, ← BufL.bget_eq_getD]
      split
      · rename_i heq
        simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at heq
        exact absurd heq.2.1 hne
      · rfl
    · rw [List.drop_eq_nil_of_le (by omega)]
  · rw [List.drop_eq_nil_of_le (by omega)]; rfl

set_option maxHeartbeats 2000000 in
/-- one arm of a two-scrutinee match in the redundancy check: no earlier arm covers it, and it is recorded -/
theorem t62_sound (t : Buf) (j : UInt64) (u : Buf) (k : UInt64) (seen : List (Nat × List UInt64))
    (ht : t.length < 16777216) (hu9 : u.length % 9 = 0) (hul : u.length ≤ j.toNat)
    (hseen : ∀ x, x ∈ seen ↔ x ∈ seenOf u) (q : UInt64) (u1 : Buf) (h : t62 t j u k = (q, u1)) (hq : q ≠ 0) :
    ∃ p p2 pos seen' c, pat2 (t.drop j.toNat) = some (p, p2, t.drop pos) ∧ addArm2 k.toNat seen p p2 = some (seen', c) ∧
      (∀ x, x ∈ seen' ↔ x ∈ seenOf u1) ∧ u1.length % 9 = 0 ∧ u1.length ≤ pos ∧ j.toNat + 3 ≤ pos ∧ pos ≤ t.length ∧
      q = pos.toUInt64 * 4 + (if c then 2 else 1) := by
  unfold t62 at h
  simp only at h
  have c0 : j < bsize t := by
    by_cases e' : j < bsize t
    · exact e'
    · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left c0] at h
  have hjl : j.toNat < t.length := (lt_bsize ht).1 c0
  have c1 : t0 t j ≠ 0 := by
    intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c1)] at h
  obtain ⟨e1, e2, -⟩ := t0_sound t j ht hjl c1
  have hp1 := pat1_at t j ht hjl c1
  have hl1 := lit_tok t j ht hjl c1
  generalize hE : t0 t j = E at *
  have c15 : bget t E = 15 := by
    by_cases e' : bget t E = 15
    · exact e'
    · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c15)] at h
  have d15 := drop_bget c15 (by decide)
  have l15 := bget_pos c15 (by decide)
  have hE1 := add1 (p := E) (by omega)
  have c0' : E + 1 < bsize t := by
    by_cases e' : E + 1 < bsize t
    · exact e'
    · rw [ite_eq_right e'] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left c0'] at h
  have hel : (E + 1).toNat < t.length := (lt_bsize ht).1 c0'
  have c1' : t0 t (E + 1) ≠ 0 := by
    intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c1')] at h
  obtain ⟨g1, g2, -⟩ := t0_sound t (E + 1) ht hel c1'
  have hp2 := pat1_at t (E + 1) ht hel c1'
  have hl2 := lit_tok t (E + 1) ht hel c1'
  rw [hE1] at g1 hp2 hel hl2
  generalize hG : t0 t (E + 1) = G at *
  have c19 : bget t G = 19 := by
    by_cases e' : bget t G = 19
    · exact e'
    · rw [ite_eq_right (by simpa using e')] at h; cases h; exact absurd rfl hq
  rw [ite_eq_left (by simpa using c19)] at h
  have d19 := drop_bget c19 (by decide)
  have l19 := bget_pos c19 (by decide)
  have notin : ∀ (id jj : UInt64), t13 16777216 u 0 id t jj ≠ 1 → (id.toNat, litAt t jj) ∉ seen := by
    intro id jj h13 e'
    have nm := t13_sound _ u 0 id t jj (by omega) hu9 (by simp) (by simp) h13
    simp only [UInt64.toNat_zero, List.drop_zero] at nm
    exact nm ((hseen _).1 e')
  have added : ∀ (id jj : UInt64), (∀ x, x ∈ (id.toNat, litAt t jj) :: seen ↔ x ∈ seenOf (t15 u id t jj)) ∧
      (t15 u id t jj).length = u.length + 9 := by
    intro id jj
    obtain ⟨q1, q2⟩ := t15_seen u id t jj hu9
    exact ⟨fun x => by
      rw [q1]; simp only [List.mem_cons, List.mem_append, hseen x, List.not_mem_nil, or_false]; exact or_comm, q2⟩
  have hk1 : (UInt64.ofNat k.toNat + 1).toNat = (k + 1).toNat := by rw [UInt64.ofNat_toNat]
  unfold pat2; rw [hp1]
  by_cases k5 : bget t j = 5
  · rw [ite_eq_left (by simpa using k5)] at h
    obtain ⟨hE9, hs1⟩ := hl1 k5 l15
    have h13a : t13 16777216 u 0 k t j ≠ 1 := by
      intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
    rw [ite_eq_right (by simpa using h13a)] at h
    rw [ite_eq_left k5, hs1]; simp only [Option.bind_some]; rw [d15]; simp only; rw [hp2]
    by_cases k5' : bget t (E + 1) = 5
    · rw [ite_eq_left (by simpa using k5')] at h
      obtain ⟨hG9, hs2⟩ := hl2 k5' l19
      have h13b : t13 16777216 u 0 (k + 1) t (E + 1) ≠ 1 := by
        intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
      rw [ite_eq_right (by simpa using h13b)] at h
      have h13c : t13 16777216 u 0 (t63 t j k) t (E + 1) ≠ 1 := by
        intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
      rw [ite_eq_right (by simpa using h13c)] at h
      rw [ite_eq_left k5', hs2]; simp only [Option.bind_some]; rw [d19]
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have hkey : key2 k.toNat (litAt t j) = (t63 t j k).toNat := by simp [key2, t63, litAt]
      obtain ⟨a1, a2⟩ := added (t63 t j k) (E + 1)
      refine ⟨_, _, G.toNat + 1, ((t63 t j k).toNat, litAt t (E + 1)) :: seen, false, rfl, ?_, a1, by rw [a2]; omega,
        by rw [a2]; omega, by omega, by omega, ?_⟩
      · simp only [addArm2]; rw [hk1, hkey]
        rw [ite_eq_right (by simpa using notin k j h13a), ite_eq_right (by simpa using notin (k + 1) (E + 1) h13b),
          ite_eq_right (by simpa using notin _ _ h13c)]
      · rw [pos_pack G 1 (by omega)]; rfl
    · rw [ite_eq_right (by simpa using k5')] at h
      rw [ite_eq_right k5']
      by_cases kw : t4 t (E + 1) G = 1
      · rw [ite_eq_left (by simpa using kw)] at h
        rw [ite_eq_left kw]; simp only [Option.bind_some]; rw [d19]
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, a2⟩ := added k j
        refine ⟨_, _, G.toNat + 1, (k.toNat, litAt t j) :: seen, false, rfl, ?_, a1, by rw [a2]; omega,
          by rw [a2]; omega, by omega, by omega, ?_⟩
        · simp only [addArm2]; simp [notin k j h13a]
        · rw [pos_pack G 1 (by omega)]; rfl
      · rw [ite_eq_right (by simpa using kw)] at h; cases h; exact absurd rfl hq
  · rw [ite_eq_right (by simpa using k5)] at h
    rw [ite_eq_right k5]
    by_cases kv : t4 t j E = 1
    · rw [ite_eq_left (by simpa using kv)] at h
      rw [ite_eq_left kv]; simp only [Option.bind_some]; rw [d15]; simp only; rw [hp2]
      by_cases k5' : bget t (E + 1) = 5
      · rw [ite_eq_left (by simpa using k5')] at h
        obtain ⟨hG9, hs2⟩ := hl2 k5' l19
        have h13b : t13 16777216 u 0 (k + 1) t (E + 1) ≠ 1 := by
          intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h; exact absurd rfl hq
        rw [ite_eq_right (by simpa using h13b)] at h
        rw [ite_eq_left k5', hs2]; simp only [Option.bind_some]; rw [d19]
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, a2⟩ := added (k + 1) (E + 1)
        refine ⟨_, _, G.toNat + 1, ((k + 1).toNat, litAt t (E + 1)) :: seen, false, rfl, ?_, a1, by rw [a2]; omega,
          by rw [a2]; omega, by omega, by omega, ?_⟩
        · simp only [addArm2]; rw [hk1]; rw [ite_eq_right (by simpa using notin (k + 1) (E + 1) h13b)]
        · rw [pos_pack G 1 (by omega)]; rfl
      · rw [ite_eq_right (by simpa using k5')] at h
        rw [ite_eq_right k5']
        by_cases kw : t4 t (E + 1) G = 1
        · rw [ite_eq_left (by simpa using kw)] at h
          rw [ite_eq_left kw]; simp only [Option.bind_some]; rw [d19]
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨_, _, G.toNat + 1, seen, true, rfl, rfl, hseen, hu9, by omega, by omega, by omega, ?_⟩
          rw [pos_pack G 2 (by omega)]; rfl
        · rw [ite_eq_right (by simpa using kw)] at h; cases h; exact absurd rfl hq
    · rw [ite_eq_right (by simpa using kv)] at h; cases h; exact absurd rfl hq

theorem pack_c (pos : Nat) (c : Bool) (hp : pos < 16777216) :
    (pos.toUInt64 * 4 + (if c then 2 else 1)) >>> 2 = pos.toUInt64 ∧
      ((pos.toUInt64 * 4 + (if c then 2 else 1)) &&& 3 == 2) = c := by
  obtain ⟨p1, p2⟩ := qpack pos (if c then 2 else 1) hp (by cases c <;> decide)
  rw [p1, p2]; exact ⟨rfl, by cases c <;> rfl⟩

theorem rep_dec {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hd : d ≠ 0) : Rep s (d - 1) cs.tail := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd' : d.toNat ≠ 0 := fun e => hd (UInt64.toNat_inj.1 (by simpa using e))
  have hs : (d - 1).toNat = d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]; · simp
    · rw [UInt64.le_iff_toNat_le]; simp; omega
  unfold Rep; rw [hs]
  refine ⟨by cases cs <;> simp_all; omega, by omega, fun k hk => ?_⟩
  have := h3 (k + 1) (by omega)
  cases cs with
  | nil => simp at h1
  | cons c cs =>
    simp only [List.getD_cons_succ, List.tail_cons] at this ⊢
    rw [this, show d.toNat - (k + 1) = d.toNat - 1 - k by omega]

theorem rep_reset {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) : Rep (bset s 0 0) 0 [0] := by
  obtain ⟨-, h2, -⟩ := h
  refine ⟨by simp, by simp [bset]; omega, fun k hk => ?_⟩
  simp at hk; subst hk; simp [bset, show 0 < s.length by omega]

theorem contains_mem (L : List (Nat × List UInt64)) (x : Nat × List UInt64) : L.contains x = true ↔ x ∈ L := by simp

/-- a 0/1 flag stays one through an `if` (tried before `rfl`: a failing `rfl` on a long `if` chain is slow) -/
theorem ite01 {p : Prop} [Decidable p] {a b : UInt64} (ha : (a = 0) ∨ (a = 1)) (hb : (b = 0) ∨ (b = 1)) :
    ((if p then a else b) = 0) ∨ ((if p then a else b) = 1) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

theorem t12_01 : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s u : Buf) (m c : UInt64) (r : Buf),
    t12 n t i d s u m c r = 0 ∨ t12 n t i d s u m c r = 1
  | 0, _, _, _, _, _, _, _, _ => .inl rfl
  | n + 1, t, i, d, s, u, m, c, r => by
    simp only [t12]
    repeat (first | refine ite01 ?_ ?_ | exact t12_01 n _ _ _ _ _ _ _ _ | exact .inl rfl | exact .inr rfl | split)

/-- t12 (when it accepts) checks `dupOk` -/
theorem t12_sound : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s u : Buf) (m c : UInt64) (y : Buf) (ids : List Nat)
    (seen : List (Nat × List UInt64)) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → d.toNat ≤ i.toNat → s.length ≤ i.toNat + 1 → Rep s d ids →
    u.length % 9 = 0 → u.length ≤ i.toNat → (∀ x, x ∈ seen ↔ x ∈ seenOf u) → m.toNat ≤ i.toNat →
    (c = 0 ∨ c = 1) → t.length - i.toNat < f → t12 n t i d s u m c y = 1 →
    dupOk f (t.drop i.toNat) ids seen m.toNat (c == 1) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [t12] at h
  | n + 1, t, i, d, s, u, m, c, y, ids, seen, f, ht, hi, hd, hs, hr, hu9, hul, hseen, hm, hc, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      have hsz : s.length < 16777216 := by omega
      simp only [t12, ite_eq_left hlt] at h
      have c1 : t0 t i ≠ 0 := by
        intro e'; simp only [e', beq_self_eq_true, ite_true, ite_true] at h; exact absurd h (by decide)
      simp only [bF c1, Bool.false_eq_true, ite_false, ite_false] at h
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
        fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
      rw [t2_eq t i _ ht e1 e2, t3_eq t i _ ht e1 e2] at h
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      have e3' := e3
      rw [drop_cons' hl] at e3' ⊢
      simp only [dupOk, e3']
      have IH := fun {y' : Buf} i' d' s' u' m' c' ids' seen' => t12_sound n t i' d' s' u' m' c' y' ids' seen' f ht
      rcases hc with rfl | rfl
      · -- outside a scrutinee
        simp only [show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true, ite_false, ite_false] at h ⊢
        by_cases hmA : A = MATCH
        · simp only [hmA, ite_true, ite_true, show ((1 : UInt64) == 1) = true by decide] at h ⊢
          have := IH E d s u m 1 ids seen e2 (by omega) (by omega) hr hu9 (by omega) hseen (by omega) (.inr rfl) (by omega) h
          simpa using this
        simp only [hmA, ite_false, ite_false, show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true] at h ⊢
        by_cases k18 : bget t i = 18
        · have hA18 : A = [18] := (single 18 (by decide) (by decide)).2 k18
          simp only [bT k18, ite_true, ite_true, hA18] at h ⊢
          rw [rep_head hr]
          simp only
          by_cases h0 : bget s d = 0
          · simp only [bT h0, ite_true, ite_true] at h
            rw [h0]; simp only [UInt64.toNat_zero, ite_true, ite_true]
            exact IH E d s u m 0 ids seen e2 (by omega) (by omega) hr hu9 (by omega) hseen (by omega) (.inl rfl) (by omega) h
          simp only [bF h0, Bool.false_eq_true, ite_false, ite_false] at h
          have hk0 : (bget s d).toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
          rw [ite_eq_right hk0]
          have hE1 : E.toNat = i.toNat + 1 := by
            rw [← hE]; exact (t0_one t i ht hl (by rw [k18]; decide) (by rw [k18]; decide)).1
          by_cases h35 : t67 t E = 1
          · simp only [bT h35, ite_true, ite_true] at h
            rw [t67_true t E ht h35]; simp only [ite_true]
            generalize hT : t62 t E u (bget s d) = T at h
            obtain ⟨q, u1⟩ := T
            simp only at h
            have hq : q ≠ 0 := by intro e'; simp [e'] at h
            simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at h
            obtain ⟨p, p2, pos, seen', cc, s1, s2, s3, s4, s5, s6, s7, s8⟩ :=
              t62_sound t E u (bget s d) seen ht hu9 (by omega) hseen q u1 hT hq
            rw [s1]; simp only; rw [s2]; simp only
            obtain ⟨p1', p2'⟩ := pack_c pos cc (by omega)
            rw [s8, p1', p2'] at h
            have hpn : pos.toUInt64.toNat = pos := by simp; omega
            cases cc with
            | false =>
              simp only [Bool.false_eq_true, ite_false] at h ⊢
              have := IH pos.toUInt64 d s u1 m 0 ids seen' (by rw [hpn]; omega) (by rw [hpn]; omega) (by rw [hpn]; omega)
                hr s4 (by rw [hpn]; omega) s3 (by rw [hpn]; omega) (.inl rfl) (by rw [hpn]; omega) h
              rw [hpn] at this; simpa using this
            | true =>
              simp only [ite_true] at h ⊢
              have := IH pos.toUInt64 d (bset s d 0) u1 m 0 (0 :: ids.tail) seen' (by rw [hpn]; omega) (by rw [hpn]; omega)
                (by rw [hpn]; simp [bset]; omega) (by simpa using rep_set (v := 0) hr) s4 (by rw [hpn]; omega) s3
                (by rw [hpn]; omega) (.inl rfl) (by rw [hpn]; omega) h
              rw [hpn] at this; simpa using this
          simp only [bF h35, Bool.false_eq_true, ite_false, ite_false] at h
          by_cases h5 : bget t E = 5
          · simp only [bT h5, ite_true, ite_true] at h
            by_cases hb9 : E + 9 < bsize t
            · simp only [hb9, ite_true, ite_true] at h
              have hl9 : E.toNat + 9 < t.length := by
                have := (lt_bsize ht).1 hb9; rw [add9 (by omega)] at this; exact this
              rw [t67_false t E ht e2 h35 (fun _ => t0_lit_ne t E ht h5 hl9)]; simp only [Bool.false_eq_true, ite_false]
              by_cases h19 : bget t (E + 9) = 19
              · simp only [bT h19, ite_true, ite_true] at h
                rw [lit_pat t E ht h5 hl9 h19]
                simp only
                by_cases h13 : t13 16777216 u 0 (bget s d) t E = 1
                · simp only [bT h13, ite_true, ite_true] at h; exact absurd h (by decide)
                simp only [bF h13, Bool.false_eq_true, ite_false, ite_false] at h
                have nm := t13_sound _ u 0 (bget s d) t E (by omega) hu9 (by simp) (by simp) h13
                simp only [UInt64.toNat_zero, List.drop_zero] at nm
                have nc : seen.contains ((bget s d).toNat, litAt t E) = false := by
                  cases e : seen.contains ((bget s d).toNat, litAt t E)
                  · rfl
                  · exact absurd ((hseen _).1 ((contains_mem _ _).1 e)) nm
                rw [nc]; simp only [Bool.false_eq_true, ite_false, ite_false]
                obtain ⟨q1, q2⟩ := t15_seen u (bget s d) t E hu9
                have hE10 := add10 (p := E) (by omega)
                have := IH (E + 10) d s (t15 u (bget s d) t E) m 0 ids (((bget s d).toNat, litAt t E) :: seen)
                  (by rw [hE10]; omega) (by rw [hE10]; omega) (by rw [hE10]; omega) hr (by rw [q2]; omega) (by rw [q2, hE10]; omega)
                  (fun x => by rw [q1]; simp only [List.mem_cons, List.mem_append, hseen x, List.not_mem_nil, or_false]; exact or_comm) (by rw [hE10]; omega) (.inl rfl) (by rw [hE10]; omega) h
                rw [hE10] at this; simpa using this
              · -- an or-pattern
                simp only [bF h19, Bool.false_eq_true, ite_false, ite_false] at h
                generalize hT : t61 16777216 t E u (bget s d) = T at h
                obtain ⟨q, u1⟩ := T
                simp only at h
                have hq : q ≠ 0 := by intro e'; simp [e'] at h
                simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at h
                obtain ⟨ws, seen', s1, s2, s3, s4, s5, s6, s7⟩ :=
                  t61_sound _ t E u (bget s d) seen ht e2 hu9 (by omega) hseen q u1 hT hq
                rw [or_pat t E h5 hl9 (by omega) h19 s1]
                simp only [s2]
                exact IH q d s u1 m 0 ids seen' s7 (by omega) (by omega) hr s4 s5 s3 (by omega) (.inl rfl) (by omega) h
            · simp only [hb9, ite_false, ite_false] at h; exact absurd h (by decide)
          · simp only [bF h5, Bool.false_eq_true, ite_false, ite_false] at h
            generalize hT : t7 t E 0 y = T at h
            obtain ⟨q, o1⟩ := T
            simp only at h
            have hq : q ≠ 0 := by intro e'; simp [e'] at h
            simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at h
            have hz : t0 t E ≠ 0 := by
              intro e'; apply hq; have := t7_zero t E 0 y e'; rw [hT] at this; exact this
            rw [t67_false t E ht e2 h35 (fun _ => hz)]; simp only [Bool.false_eq_true, ite_false]
            obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, s6⟩ := t7_sound t E 0 y ht q o1 hT hq
            obtain ⟨a1, a2, a3, a4⟩ := arm_step (cs := ids) ht (by omega) (by omega) hr (by omega) s5 s6
            have hq2 : q >>> 2 = pos.toUInt64 := by apply UInt64.toNat_inj.1; rw [a1]; simp; omega
            rw [s1]
            cases p with
            | lit w' =>
              exfalso
              have := pat_lit_head s1
              rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at this
              simp at this
              apply h5; rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), this]; rfl
            | or ws' =>
              exfalso
              have := pat_or_head s1
              rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at this
              simp at this
              apply h5; rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), this]; rfl
            | ctr _ | con _ _ => simp [armCode] at s2
            | wild | var _ | pair _ _ =>
              simp only
              have := IH (q >>> 2) d (bset s d 0) u m 0 (0 :: ids.tail) seen (by omega) (by omega)
                (by rw [show (bset s d 0).length = s.length by simp [bset], a1]; omega) (by simpa using rep_set (v := 0) hr) hu9 (by omega) hseen (by omega) (.inl rfl) (by omega) h
              rw [a1] at this; simpa using this
        have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
        simp only [bF k18, Bool.false_eq_true, ite_false, ite_false, nA18] at h ⊢
        by_cases k6 : bget t i = 6
        · have hA6 : A = [6] := (single 6 (by decide) (by decide)).2 k6
          simp only [bT k6, ite_true, ite_true, hA6] at h ⊢
          have hE1 : E.toNat = i.toNat + 1 := by
            rw [← hE]; exact (t0_one t i ht hl (by rw [k6]; decide) (by rw [k6]; decide)).1
          have hd1 := add1 (p := d) (by omega)
          exact IH E (d + 1) _ u m 0 (0 :: ids) seen e2 (by omega) (by split <;> simp [bset, bpush] <;> omega)
            (rep_push hr (by omega) hsz) hu9 (by omega) hseen (by omega) (.inl rfl) (by omega) h
        have nA6 : A ≠ [6] := fun e' => k6 ((single 6 (by decide) (by decide)).1 e')
        simp only [bF k6, Bool.false_eq_true, ite_false, ite_false, nA6] at h ⊢
        by_cases k7 : bget t i = 7
        · have hA7 : A = [7] := (single 7 (by decide) (by decide)).2 k7
          simp only [bT k7, ite_true, ite_true, hA7] at h ⊢
          by_cases h0 : d = 0
          · simp only [bT h0, ite_true, ite_true] at h; exact absurd h (by decide)
          simp only [bF h0, Bool.false_eq_true, ite_false, ite_false] at h
          have hsub : (d - 1).toNat = d.toNat - 1 := by
            have hd' : d.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
            rw [UInt64.toNat_sub_of_le]; · simp
            · rw [UInt64.le_iff_toNat_le]; simp; omega
          exact IH E (d - 1) s u m 0 ids.tail seen e2 (by omega) (by omega) (rep_dec hr h0) hu9 (by omega) hseen
            (by omega) (.inl rfl) (by omega) h
        have nA7 : A ≠ [7] := fun e' => k7 ((single 7 (by decide) (by decide)).1 e')
        simp only [bF k7, Bool.false_eq_true, ite_false, ite_false, nA7] at h ⊢
        by_cases k1 : bget t i = 1
        · have hA1 : A = [1] := (single 1 (by decide) (by decide)).2 k1
          simp only [bT k1, ite_true, ite_true, hA1] at h ⊢
          exact IH E 0 _ u m 0 [0] seen e2 (by simp) (by simp [bset]; omega) (rep_reset hr) hu9 (by omega) hseen
            (by omega) (.inl rfl) (by omega) h
        have nA1 : A ≠ [1] := fun e' => k1 ((single 1 (by decide) (by decide)).1 e')
        simp only [bF k1, Bool.false_eq_true, ite_false, ite_false, nA1] at h ⊢
        exact IH E d s u m 0 ids seen e2 (by omega) (by omega) hr hu9 (by omega) hseen (by omega) (.inl rfl) (by omega) h
      · -- inside a scrutinee
        simp only [show ((1 : UInt64) == 1) = true by decide, ite_true, ite_true] at h ⊢
        by_cases hw : A = WITH
        · simp only [hw, ite_true, ite_true, show ((1 : UInt64) == 1) = true by decide] at h ⊢
          by_cases h18 : bget t E = 18
          · simp only [bT h18, ite_true, ite_true] at h
            rw [drop_bget h18 (by decide)]
            simp only
            have hE1 := add1 (p := E) (by omega)
            have hm1 : (m + 1).toNat = m.toNat + 1 := add1 (by omega)
            have l18 := bget_pos h18 (by decide)
            by_cases h35 : t67 t (E + 1) = 1
            · simp only [bT h35, ite_true, ite_true] at h
              have hi2 := t67_true t (E + 1) ht h35
              rw [hE1] at hi2
              rw [hi2]; simp only [ite_true]
              generalize hT : t62 t (E + 1) u (m + 1) = T at h
              obtain ⟨q, u1⟩ := T
              simp only at h
              have hq : q ≠ 0 := by intro e'; simp [e'] at h
              simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at h
              obtain ⟨p, p2, pos, seen', cc, s1, s2, s3, s4, s5, s6, s7, s8⟩ :=
                t62_sound t (E + 1) u (m + 1) seen ht hu9 (by rw [hE1]; omega) hseen q u1 hT hq
              rw [hE1] at s1 s6
              rw [hm1] at s2
              rw [s1]; simp only; rw [s2]; simp only
              obtain ⟨p1', p2'⟩ := pack_c pos cc (by omega)
              rw [s8, p1', p2'] at h
              have hpn : pos.toUInt64.toNat = pos := by simp; omega
              have hm3 : (m + 3).toNat = m.toNat + 3 := addU (k := 3) (by omega) (by decide)
              cases cc with
              | false =>
                simp only [Bool.false_eq_true, ite_false] at h ⊢
                have := IH pos.toUInt64 d (bset s d (m + 1)) u1 (m + 3) 0 ((m + 1).toNat :: ids.tail) seen' (by rw [hpn]; omega)
                  (by rw [hpn]; omega) (by rw [hpn]; simp [bset]; omega) (rep_set hr) s4 (by rw [hpn]; omega) s3
                  (by rw [hpn, hm3]; omega) (.inl rfl) (by rw [hpn]; omega) h
                rw [hpn, hm3, hm1] at this; simpa using this
              | true =>
                simp only [ite_true] at h ⊢
                have := IH pos.toUInt64 d (bset s d 0) u1 (m + 3) 0 (0 :: ids.tail) seen' (by rw [hpn]; omega)
                  (by rw [hpn]; omega) (by rw [hpn]; simp [bset]; omega) (by simpa using rep_set (v := 0) hr) s4
                  (by rw [hpn]; omega) s3 (by rw [hpn, hm3]; omega) (.inl rfl) (by rw [hpn]; omega) h
                rw [hpn, hm3] at this; simpa using this
            simp only [bF h35, Bool.false_eq_true, ite_false, ite_false] at h
            by_cases h5 : bget t (E + 1) = 5
            · simp only [bT h5, ite_true, ite_true] at h
              by_cases hb10 : E + 10 < bsize t
              · simp only [hb10, ite_true, ite_true] at h
                have hl10 : (E + 1).toNat + 9 < t.length := by
                  have := (lt_bsize ht).1 hb10; rw [add10 (by omega)] at this; rw [hE1]; omega
                have hi2 := t67_false t (E + 1) ht (by rw [hE1]; omega) h35 (fun _ => t0_lit_ne t (E + 1) ht h5 hl10)
                rw [hE1] at hi2
                rw [hi2]; simp only [Bool.false_eq_true, ite_false]
                by_cases h19 : bget t (E + 10) = 19
                · simp only [bT h19, ite_true, ite_true] at h
                  have h19' : bget t (E + 1 + 9) = 19 := by rw [UInt64.add_assoc]; exact h19
                  rw [← hE1, lit_pat t (E + 1) ht h5 hl10 h19']
                  simp only
                  obtain ⟨q1, q2⟩ := t15_seen u (m + 1) t (E + 1) hu9
                  have hE11 : (E + 11).toNat = E.toNat + 11 := by rw [UInt64.toNat_add]; simp; omega
                  have := IH (E + 11) d (bset s d (m + 1)) (t15 u (m + 1) t (E + 1)) (m + 1) 0
                    ((m + 1).toNat :: ids.tail) (((m + 1).toNat, litAt t (E + 1)) :: seen)
                    (by rw [hE11]; omega) (by rw [hE11]; omega) (by rw [show (bset s d (m + 1)).length = s.length by simp [bset], hE11]; omega) (rep_set hr)
                    (by rw [q2]; omega) (by rw [q2, hE11]; omega) (fun x => by rw [q1]; simp only [List.mem_cons, List.mem_append, hseen x, List.not_mem_nil, or_false]; exact or_comm)
                    (by rw [hm1, hE11]; omega) (.inl rfl) (by rw [hE11]; omega) h
                  rw [hm1] at this
                  rw [hE11, show E.toNat + 11 = (E + 1).toNat + 10 by rw [hE1]] at this
                  simpa using this
                · -- an or-pattern
                  simp only [bF h19, Bool.false_eq_true, ite_false, ite_false] at h
                  generalize hT : t61 16777216 t (E + 1) u (m + 1) = T at h
                  obtain ⟨q, u1⟩ := T
                  simp only at h
                  have hq : q ≠ 0 := by intro e'; simp [e'] at h
                  simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at h
                  have h19' : bget t (E + 1 + 9) ≠ 19 := by rw [UInt64.add_assoc]; exact h19
                  obtain ⟨ws, seen', s1, s2, s3, s4, s5, s6, s7⟩ :=
                    t61_sound _ t (E + 1) u (m + 1) seen ht (by rw [hE1]; omega) hu9 (by rw [hE1]; omega) hseen q u1 hT hq
                  rw [← hE1, or_pat t (E + 1) h5 hl10 (by rw [hE1]; omega) h19' s1]
                  rw [hm1] at s2
                  simp only [s2]
                  have := IH q d (bset s d (m + 1)) u1 (m + 1) 0 ((m + 1).toNat :: ids.tail) seen' s7 (by omega)
                    (by rw [show (bset s d (m + 1)).length = s.length by simp [bset]]; omega) (rep_set hr) s4 s5 s3
                    (by rw [hm1]; omega) (.inl rfl) (by omega) h
                  rw [hm1] at this; simpa using this
              · simp only [hb10, ite_false, ite_false] at h; exact absurd h (by decide)
            · simp only [bF h5, Bool.false_eq_true, ite_false, ite_false] at h
              generalize hT : t327 t (E + 1) 1 y = T at h
              obtain ⟨q, o1⟩ := T
              simp only at h
              have hq : q ≠ 0 := by intro e'; simp [e'] at h
              simp only [bF hq, Bool.false_eq_true, ite_false, ite_false] at h
              have hz : t0 t (E + 1) ≠ 0 := by
                intro e'; apply hq; have := t327_zero t (E + 1) 1 y e'; rw [hT] at this; exact this
              have hi2 := t67_false t (E + 1) ht (by rw [hE1]; omega) h35 (fun _ => hz)
              rw [hE1] at hi2
              rw [hi2]; simp only [Bool.false_eq_true, ite_false]
              obtain ⟨p, pos, w, cc, s1, s2, s3, s4, s5, a1, -, -⟩ := t327_sound t (E + 1) 1 y ht (by omega) q o1 hT hq
              rw [hE1] at s1 s4
              rw [s1]
              cases p with
              | lit w' =>
                exfalso
                have := pat_lit_head s1
                rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at this
                simp at this
                apply h5; rw [BufL.bget_eq_getD, hE1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), this]; rfl
              | or ws' =>
                exfalso
                have := pat_or_head s1
                rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at this
                simp at this
                apply h5; rw [BufL.bget_eq_getD, hE1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), this]; rfl
              | wild | var _ | pair _ _ | ctr _ | con _ _ =>
                simp only
                have := IH (q >>> 2) d (bset s d 0) u (m + 1) 0 (0 :: ids.tail) seen (by omega) (by omega)
                  (by rw [show (bset s d 0).length = s.length by simp [bset], a1]; omega) (by simpa using rep_set (v := 0) hr) hu9 (by omega) hseen (by rw [hm1]; omega)
                  (.inl rfl) (by omega) h
                rw [a1, hm1] at this; simpa using this
          · simp only [bF h18, Bool.false_eq_true, ite_false, ite_false] at h; exact absurd h (by decide)
        simp only [hw, ite_false, ite_false, show ((0 : UInt64) == 1) = false by decide, Bool.false_eq_true] at h ⊢
        exact IH E d s u m 1 ids seen e2 (by omega) (by omega) hr hu9 (by omega) hseen (by omega) (.inr rfl) (by omega) h
    · have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [hiE, List.drop_length]; simp [dupOk]

end DsSpec

namespace DsSpec
open C

/-! ### the output is at most 9 words per input word -/

theorem splitTok_len {l a r : List UInt64} (h : splitTok l = some (a, r)) : 1 ≤ a.length := by
  match l, h with
  | k :: l', h =>
    simp only [splitTok] at h
    by_cases h5 : k = 5
    · rw [ite_eq_left h5] at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
      · cases h
    · rw [ite_eq_right h5] at h
      by_cases h14 : k = 14
      · rw [ite_eq_left h14] at h
        obtain ⟨⟨w, r'⟩, -, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp
      · rw [ite_eq_right h14] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp

/-- a literal token has 9 words -/
theorem splitTok_lit_len {l a r : List UInt64} (h : splitTok l = some (a, r)) (h5 : a.head? = some 5) : a.length = 9 := by
  match l, h with
  | k :: l', h =>
    simp only [splitTok] at h
    by_cases k5 : k = 5
    · rw [ite_eq_left k5] at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
      · cases h
    · rw [ite_eq_right k5] at h
      by_cases h14 : k = 14
      · rw [ite_eq_left h14] at h
        obtain ⟨⟨w, r'⟩, -, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp at h5
      · rw [ite_eq_right h14] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp at h5; exact absurd h5 k5

/-- the value of an or-pattern is shorter than 3 words per input word, with 21 to spare -/
theorem lits_len : ∀ (f : Nat) (ts : List UInt64) (ws : List (List UInt64)) (r2 : List UInt64),
    lits f ts = some (ws, r2) → ws ≠ [] ∧ (orCode ws).length + 3 * r2.length + 21 ≤ 3 * ts.length
  | 0, _, _, _, h => by simp [lits] at h
  | f + 1, ts, ws, r2, h => by
    simp only [lits] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have e1 := splitTok_app hs
    by_cases c5 : a.head? = some 5
    · rw [ite_eq_left c5] at h
      have l9 := splitTok_lit_len hs c5
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [e1]; simp [orCode]; omega
      · obtain ⟨⟨ws', r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨n0, n1⟩ := lits_len f _ _ _ hl
        refine ⟨by simp, ?_⟩
        cases ws' with
        | nil => exact absurd rfl n0
        | cons w2 ws' => rw [e1]; simp [orCode, MU] at n1 ⊢; omega
      · cases h
    · rw [ite_eq_right c5] at h; cases h

theorem pre_len (b : Bool) : (if b then ([] : List UInt64) else [34]).length ≤ 1 := by split <;> simp

theorem pat_len {r1 r2 w : List UInt64} {p : Pat} {b c : Bool} (hp : pat r1 = some (p, r2))
    (ha : armCode b p = some (w, c)) : w.length + 10 * r2.length ≤ 3 + 10 * r1.length := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  have e1 := splitTok_app hs
  have l1 := splitTok_len hs
  rw [e1]
  have hpre := pre_len b
  -- the three one-token patterns `a =>`
  have one : ∀ (r' : List UInt64), r = 19 :: r' → r2 = r' → w.length ≤ 8 + a.length →
      w.length + 10 * r2.length ≤ 3 + 10 * (a ++ r).length := by
    intro r' h1 h2 h3; subst h1; subst h2; simp; omega
  by_cases c5 : a.head? = some 5
  · rw [ite_eq_left c5] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      exact one _ rfl rfl (by simp [MU]; omega)
    · obtain ⟨⟨ws, r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 hp
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      have := (lits_len _ _ _ _ hl).2
      rw [e1] at this
      simp [MU] at this ⊢; omega
  rw [ite_eq_right c5] at hp
  by_cases cw : a = WILD
  · rw [ite_eq_left cw] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      exact one _ rfl rfl (by omega)
    · cases hp
  rw [ite_eq_right cw] at hp
  by_cases c14 : a.head? = some 14
  · rw [ite_eq_left c14] at hp
    split at hp
    · rcases dotArm hp with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> simp [armCode] at ha
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode] at ha
      split at ha
      · cases ha
      simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      exact one _ rfl rfl (by simp [MU]; omega)
    · cases hp
  rw [ite_eq_right c14] at hp
  by_cases c6 : a = [6]
  · rw [ite_eq_left c6] at hp
    subst c6
    obtain ⟨⟨x, r1'⟩, hx, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp
    have ex := splitTok_app hx
    split at hp
    · split at hp
      · rename_i r2' _
        obtain ⟨⟨y, r3⟩, hy, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp
        have ey := splitTok_app hy
        split at hp
        · split at hp
          · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            rename_i r4 _ _
            cases b
            · simp [armCode] at ha
            · simp only [armCode, ite_true] at ha
              split at ha
              · cases ha
              simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
              subst ex; subst ey
              simp [MU]; omega
          · cases hp
        · cases hp
      · cases hp
    · cases hp
  · rw [ite_eq_right c6] at hp; cases hp

theorem ctrs_len : ∀ (f : Nat) (ts ws r2 : List UInt64), ctrs f ts = some (ws, r2) → ws.length + r2.length + 1 ≤ ts.length
  | 0, _, _, _, h => by simp [ctrs] at h
  | f + 1, ts, ws, r2, h => by
    simp only [ctrs] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have e1 := splitTok_app hs
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [e1]; simp; omega
      · obtain ⟨⟨ws', r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have := ctrs_len f _ _ _ hl
        rw [e1]; simp; omega
      · cases h
    · cases h

theorem pat_ctr_len {r1 r2 ws : List UInt64} (hp : pat r1 = some (.ctr ws, r2)) : ws.length + r2.length + 1 ≤ r1.length := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  split at hp
  · split at hp
    · cases hp
    · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
  split at hp
  · split at hp <;> cases hp
  split at hp
  · split at hp
    · rcases dotArm hp with ⟨_, e, -⟩ | ⟨_, e, hl⟩ <;> cases e
      exact ctrs_len _ _ _ _ hl
    · split at hp <;> cases hp
  split at hp
  · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp; split at hp
    · split at hp
      · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp; split at hp
        · split at hp <;> cases hp
        · cases hp
      · cases hp
    · cases hp
  · cases hp

theorem cnames_len : ∀ (f : Nat) (ts : List UInt64) (ns : List (List UInt64)) (r2 : List UInt64), cnames f ts = some (ns, r2) →
    2 * ns.length + r2.length + 1 ≤ ts.length ∧ (ns.flatten).length + r2.length + 1 ≤ ts.length ∧ ∀ x ∈ ns, 2 ≤ x.length
  | 0, _, _, _, h => by simp [cnames] at h
  | f + 1, ts, ns, r2, h => by
    simp only [cnames] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have e1 := splitTok_app hs
    split at h
    · rename_i h19; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [e1, h19]; simp
    · split at h
      · rename_i h14
        obtain ⟨⟨l, r'⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨i1, i2, i3⟩ := cnames_len f _ _ _ hl
        have ha : 2 ≤ a.length := by
          cases ts with
          | nil => simp [splitTok] at hs
          | cons k l =>
            have : k = 14 := by simpa [h14.1] using (splitTok_head hs).symm
            subst this
            simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hs
            obtain ⟨m, r', b1, b2, -⟩ := hs
            cases m with
            | nil => unfold identTok at b1; split at b1 <;> simp at b1
            | cons _ _ => rw [← b2]; simp
        rw [e1]; simp only [List.length_append, List.length_cons, List.flatten_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, by omega, ha, i3⟩
      · cases h

theorem lastP_len : ∀ w : List UInt64, (lastP w).length ≤ w.length + 1
  | [] => by simp [lastP]
  | [a] => by unfold lastP; split <;> simp_all
  | a :: b :: r => by
    have := lastP_len r
    unfold lastP; split
    · split
      · rename_i e _; simp only [List.cons.injEq] at e; obtain ⟨-, -, rfl⟩ := e; simp; omega
      · rename_i e _; simp only [List.cons.injEq] at e; obtain ⟨-, rfl, rfl⟩ := e; simp
    · simp

theorem clets_len (c : List UInt64) : ∀ (k : Nat) (ns : List (List UInt64)), (clets c k ns).length ≤ ns.flatten.length + (c.length + 13) * ns.length
  | _, [] => by simp [clets]
  | k, x :: r => by
    have := clets_len c (k + 1) r
    simp only [clets, List.length_append, List.flatten_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    split
    · simp [-List.length_flatten]; omega
    · simp [MU, DotSpec.fldN, -List.length_flatten]; omega

theorem pat_con_len {r1 r2 c : List UInt64} {ns : List (List UInt64)} (hp : pat r1 = some (.con c ns, r2)) (h9 : ns.length ≤ 9) (f : Bool) :
    ((if f = true then [109] else [110]) ++ c ++ List.replicate ns.length 8 ++ [33] ++ clets (lastP c.tail) 1 ns : List UInt64).length + 10 * r2.length ≤ 3 + 10 * r1.length := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  have e1 := splitTok_app hs
  split at hp
  · split at hp
    · cases hp
    · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
  split at hp
  · split at hp <;> cases hp
  split at hp
  · split at hp
    · rcases dotArm hp with ⟨_, e, hl⟩ | ⟨_, e, -⟩ <;> cases e
      obtain ⟨i1, i2, i3⟩ := cnames_len _ _ _ _ hl
      have l1 := clets_len (lastP c.tail) 1 ns
      have l2 : (lastP c.tail).length ≤ c.length := by
        have h14 : c.head? = some 14 := by assumption
        cases c with
        | nil => simp at h14
        | cons x y => exact lastP_len y
      have l3 : ((lastP c.tail).length + 13) * ns.length ≤ c.length * 9 + 13 * ns.length := by
        rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul l2 h9) _
      have hh : ∀ b : Bool, (if b = true then [109] else [110] : List UInt64).length = 1 := by intro b; cases b <;> rfl
      rw [e1]; simp only [List.length_append, List.length_replicate, hh, List.length_cons, List.length_nil]; omega
    · split at hp <;> cases hp
  split at hp
  · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp; split at hp
    · split at hp
      · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp; split at hp
        · split at hp <;> cases hp
        · cases hp
      · cases hp
    · cases hp
  · cases hp

theorem arm1_len {r1 r2 w : List UInt64} {p : Pat} {c : Nat} (hp : pat r1 = some (p, r2))
    (ha : arm1 p = some (w, c)) : w.length + 10 * r2.length ≤ 3 + 10 * r1.length := by
  cases p with
  | con c ns =>
    simp only [arm1, armE] at ha; split at ha
    · cases ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      exact pat_con_len hp (by omega) true
  | ctr ws =>
    simp only [arm1, armE, ite_true, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    have := pat_ctr_len hp; simp; omega
  | _ =>
    simp only [arm1] at ha
    obtain ⟨⟨w', c'⟩, h1, he⟩ := Option.map_eq_some_iff.1 ha
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he
    exact pat_len hp h1

theorem identTok_ne {l w r : List UInt64} (h : identTok l = some (w, r)) : w ≠ [] := by
  intro e; subst e; unfold identTok at h; split at h
  · simp at h
  · simp at h
  · cases h

theorem pat_wild_len {r1 r2 : List UInt64} (hp : pat r1 = some (.wild, r2)) : r2.length + 5 ≤ r1.length := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  have e1 := splitTok_app hs
  split at hp
  · split at hp
    · cases hp
    · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
  split at hp
  · rename_i hw
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨-, rfl⟩ := hp
      rw [e1, hw]; simp [WILD]
    · cases hp
  split at hp
  · split at hp
    · rcases dotArm hp with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> cases e
    · split at hp <;> cases hp
  split at hp
  · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp; split at hp
    · split at hp
      · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp; split at hp
        · split at hp <;> cases hp
        · cases hp
      · cases hp
    · cases hp
  · cases hp

theorem pat_var_len {r1 r2 y : List UInt64} (hp : pat r1 = some (.var y, r2)) : y.length + r2.length + 1 ≤ r1.length ∧ 2 ≤ y.length := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  have e1 := splitTok_app hs
  split at hp
  · split at hp
    · cases hp
    · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
  split at hp
  · split at hp <;> cases hp
  split at hp
  · rename_i h14
    split at hp
    · rcases dotArm hp with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> cases e
    · split at hp
      · simp only [Option.some.injEq, Prod.mk.injEq, Pat.var.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        refine ⟨by rw [e1]; simp; omega, ?_⟩
        cases r1 with
        | nil => simp [splitTok] at hs
        | cons k l =>
          have : k = 14 := by simpa [h14] using (splitTok_head hs).symm
          subst this
          simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hs
          obtain ⟨m, r', b1, b2, -⟩ := hs
          cases m with
          | nil => have := identTok_ne b1; exact absurd rfl this
          | cons _ _ => rw [← b2]; simp
      · cases hp
  split at hp
  · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp; split at hp
    · split at hp
      · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp; split at hp
        · split at hp <;> cases hp
        · cases hp
      · cases hp
    · cases hp
  · cases hp

theorem armE_len {r1 r2 w : List UInt64} {p : Pat} {c : Nat} (hp : pat r1 = some (p, r2))
    (ha : armE false p = some (w, c)) : w.length + 10 * r2.length ≤ 3 + 10 * r1.length := by
  cases p with
  | con c ns =>
    simp only [armE] at ha; split at ha
    · cases ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      exact pat_con_len hp (by omega) false
  | ctr ws =>
    simp only [armE, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    have := pat_ctr_len hp; simp; omega
  | wild =>
    simp only [armE, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    have := pat_wild_len hp; simp; omega
  | var y =>
    simp only [armE] at ha
    split at ha
    · cases ha
    · rename_i hy
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      have := pat_var_len hp
      simp [MU] at this ⊢; omega
  | lit _ => simp [armE] at ha
  | or _ => simp [armE] at ha
  | pair _ _ => simp [armE] at ha

theorem pat1_len {l r : List UInt64} {p : Option (List UInt64)} (h : pat1 l = some (p, r)) :
    l.length = (if p.isSome then 9 else 4) + r.length := by
  unfold pat1 at h
  obtain ⟨⟨a, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  have e1 := splitTok_app hs
  by_cases c5 : a.head? = some 5
  · rw [ite_eq_left c5] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp [e1, splitTok_lit_len hs c5]
  · rw [ite_eq_right c5] at h
    by_cases cw : a = WILD
    · rw [ite_eq_left cw] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp [e1, cw, WILD]; omega
    · rw [ite_eq_right cw] at h; cases h

/-- the code of a two-scrutinee arm is shorter than 9 words per input word -/
theorem pat2_len {r1 r2 : List UInt64} {p q : Option (List UInt64)} (b : Bool) (h : pat2 r1 = some (p, q, r2)) :
    (armCode2 b p q).1.length + 9 * r2.length ≤ 9 * r1.length := by
  unfold pat2 at h
  obtain ⟨⟨p', ra⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  split at h
  · obtain ⟨⟨q', rc⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      have a1 := pat1_len h1
      have a2 := pat1_len h2
      simp only [List.length_cons] at a1 a2
      have lp : ∀ (x : List UInt64), p' = some x → x.length = 9 := fun x hx => by
        subst hx; unfold pat1 at h1
        obtain ⟨⟨a, r'⟩, hs, h1⟩ := Option.bind_eq_some_iff.1 h1
        simp only at h1
        by_cases c5 : a.head? = some 5
        · rw [ite_eq_left c5] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1
          exact splitTok_lit_len hs c5
        · rw [ite_eq_right c5] at h1; split at h1 <;> cases h1
      have lq : ∀ (x : List UInt64), q' = some x → x.length = 9 := fun x hx => by
        subst hx; unfold pat1 at h2
        obtain ⟨⟨a, r'⟩, hs, h2⟩ := Option.bind_eq_some_iff.1 h2
        simp only at h2
        by_cases c5 : a.head? = some 5
        · rw [ite_eq_left c5] at h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2
          exact splitTok_lit_len hs c5
        · rw [ite_eq_right c5] at h2; split at h2 <;> cases h2
      rcases p' with _ | x <;> rcases q' with _ | y
      · simp at a1 a2; cases b <;> simp [armCode2] <;> omega
      · have := lq y rfl; simp at a1 a2; cases b <;> simp [armCode2, MU2] <;> omega
      · have := lp x rfl; simp at a1 a2; cases b <;> simp [armCode2, MU] <;> omega
      · have := lp x rfl; have := lq y rfl; simp at a1 a2
        cases b <;> simp [armCode2, MU, MU2, ZERO, ONE] <;> omega
    · cases h
  · cases h

/-- the code `go` emits is at most 10 words per input word -/
theorem go_len : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (sc : Bool) (out : List UInt64),
    go f ts cs sc = some out → out.length ≤ 10 * ts.length
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, [], cs, sc, out, h => by
    simp only [go] at h; split at h
    · cases h; simp
    · cases h
  | f + 1, x :: xs, cs, sc, out, h => by
    simp only [go] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have e1 := splitTok_app hs
    have l1 := splitTok_len hs
    rw [e1]
    -- the copy / fixed-code steps
    have step : ∀ (pre : List UInt64) (cs' : List Nat) (sc' : Bool) (o' : List UInt64), go f r cs' sc' = some o' →
        pre.length ≤ 9 * a.length → (pre ++ o').length ≤ 10 * (a ++ r).length := by
      intro pre cs' sc' o' h1 h2
      have := go_len f r cs' sc' o' h1; simp; omega
    -- an arm after `| `
    have arm : ∀ (pre : List UInt64) (r1 : List UInt64) (p : Pat) (r2 w : List UInt64) (bb c' : Bool) (cs' : List Nat) (o' : List UInt64),
        r = r1 → pat r1 = some (p, r2) → armCode bb p = some (w, c') → go f r2 cs' false = some o' →
        pre.length + 9 ≤ 9 * a.length → (pre ++ w ++ o').length ≤ 10 * (a ++ r).length := by
      intro pre r1 p r2 w bb c' cs' o' hr h1 h2 h3 h4
      have := go_len f r2 cs' false o' h3
      have := pat_len h1 h2
      subst hr; simp; omega
    by_cases hsc : sc = true
    · rw [ite_eq_left hsc] at h
      by_cases hW : a = WITH
      · rw [ite_eq_left hW] at h
        split at h
        · by_cases c4 : cs.head? = some 4
          · rw [ite_eq_left c4] at h
            obtain ⟨⟨p, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨⟨w, c'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
            have := go_len f r2 _ false o' h3
            have := arm1_len h1 h2
            rw [hW]; simp [WITH]; omega
          · rw [ite_eq_right c4] at h
            by_cases c5 : cs.head? = some 5
            · rw [ite_eq_left c5] at h
              obtain ⟨⟨p, q, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
              have := go_len f r2 _ false o' h3
              have := pat2_len true h1
              rw [hW]; simp [WITH]; omega
            · rw [ite_eq_right c5] at h; cases h
        · cases h
      · rw [ite_eq_right hW] at h
        by_cases hM : a = MATCH ∨ a = [18] ∨ a = [19]
        · rw [ite_eq_left hM] at h; cases h
        rw [ite_eq_right hM] at h
        by_cases h15 : a = [15]
        · rw [ite_eq_left h15] at h
          by_cases c4 : cs.head? = some 4
          · rw [ite_eq_left c4] at h
            obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
            have := step ([13, 2] ++ MU2 ++ [9]) _ true o' h1 (by rw [h15]; simp [MU2])
            simpa using this
          · rw [ite_eq_right c4] at h
            by_cases c5 : cs.head? = some 5
            · rw [ite_eq_left c5] at h; cases h
            · rw [ite_eq_right c5] at h
              obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
              have := step [15] _ true o' h1 (by rw [h15]; simp)
              simpa using this
        rw [ite_eq_right h15] at h
        by_cases h6 : a = [6]
        · rw [ite_eq_left h6] at h
          obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have := step [6] _ true o' h1 (by rw [h6]; simp)
          simpa using this
        rw [ite_eq_right h6] at h
        by_cases h7 : a = [7]
        · rw [ite_eq_left h7] at h
          by_cases hc : cs.head? = some 0 ∧ 1 < cs.length
          · rw [ite_eq_left hc] at h
            obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
            have := step [7] _ true o' h1 (by rw [h7]; simp)
            simpa using this
          · rw [ite_eq_right hc] at h; cases h
        rw [ite_eq_right h7] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact step a cs true o' h1 (by omega)
    rw [ite_eq_right hsc] at h
    by_cases hM : a = MATCH
    · rw [ite_eq_left hM] at h
      by_cases hc : cs.head? = some 1 ∨ cs.head? = some 3
      · rw [ite_eq_left hc] at h; cases h
      · rw [ite_eq_right hc] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := step ([2] ++ MU ++ [9]) _ true o' h1 (by rw [hM]; simp [MU, MATCH])
        simpa using this
    rw [ite_eq_right hM] at h
    by_cases hW : a = WITH
    · rw [ite_eq_left hW] at h; cases h
    rw [ite_eq_right hW] at h
    by_cases h18 : a = [18]
    · rw [ite_eq_left h18] at h
      by_cases hc : cs.head? = some 1
      · rw [ite_eq_left hc] at h
        obtain ⟨⟨p, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w, c'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have := arm [] r p r2 w false c' _ o' rfl h1 h2 h3 (by rw [h18]; simp)
        simpa using this
      · rw [ite_eq_right hc] at h
        by_cases hc3 : cs.head? = some 3
        · rw [ite_eq_left hc3] at h
          obtain ⟨⟨p, q, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := go_len f r2 _ false o' h3
          have := pat2_len false h1
          rw [h18]; simp; omega
        rw [ite_eq_right hc3] at h
        by_cases hc2 : cs.head? = some 2
        · rw [ite_eq_left hc2] at h; cases h
        rw [ite_eq_right hc2] at h
        by_cases hc6 : cs.head? = some 6
        · rw [ite_eq_left hc6] at h
          obtain ⟨⟨p, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨w, c'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := go_len f r2 _ false o' h3
          have := armE_len h1 h2
          rw [h18]; simp; omega
        · rw [ite_eq_right hc6] at h
          obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have := step [18] cs false o' h1 (by rw [h18]; simp)
          simpa using this
    rw [ite_eq_right h18] at h
    by_cases h6 : a = [6]
    · rw [ite_eq_left h6] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := step [6] _ false o' h1 (by rw [h6]; simp)
      simpa using this
    rw [ite_eq_right h6] at h
    by_cases h7 : a = [7]
    · rw [ite_eq_left h7] at h
      by_cases hc : cs.head? = some 1 ∨ cs.head? = some 3 ∨ cs.length ≤ 1
      · rw [ite_eq_left hc] at h; cases h
      · rw [ite_eq_right hc] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := step [7] _ false o' h1 (by rw [h7]; simp)
        simpa using this
    rw [ite_eq_right h7] at h
    by_cases h1' : a = [1]
    · rw [ite_eq_left h1'] at h
      by_cases hc : cs.length = 1 ∧ cs.head? ≠ some 1 ∧ cs.head? ≠ some 3
      · rw [ite_eq_left hc] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := step [1] _ false o' h1 (by rw [h1']; simp)
        simpa using this
      · rw [ite_eq_right hc] at h; cases h
    rw [ite_eq_right h1'] at h
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact step a cs false o' h1 (by omega)

end DsSpec

namespace DsSpec
open C

theorem rep0 : Rep (bpush bnew 0) 0 [0] := ⟨rfl, by simp [bpush, bnew], fun k hk => by simp at hk; subst hk; rfl⟩

/-- **the match desugaring is sound**: if `C.t10` accepts a token buffer (below 2^24 words), its output is the
specification's `ds` -/
theorem t21_01 : ∀ (n : Nat) (t : Buf) (i : UInt64), t21 n t i = 0 ∨ t21 n t i = 1
  | 0, _, _ => .inl rfl
  | n + 1, t, i => by
    simp only [t21]
    repeat (first | refine ite01 ?_ ?_ | exact t21_01 n t _ | exact .inl rfl | exact .inr rfl | split)

theorem t22_nil (t : Buf) (j : UInt64) (hj : j.toNat ≤ t.length) (ht : t.length < 16777216) (h : t22 t j ≠ 1) :
    nilAt (t.drop j.toNat) = false := by
  have g : ∀ k : UInt64, k.toNat < 5 → bget t (j + k) = (t.drop j.toNat).getD k.toNat 0 := fun k hk => by
    rw [BufL.bget_eq_getD, addU (by omega) (by omega)]; simp [List.getD_eq_getElem?_getD]
  have g0 : bget t j = (t.drop j.toNat).getD 0 0 := by rw [BufL.bget_eq_getD]; simp [List.getD_eq_getElem?_getD]
  have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide)
  unfold t22 at h
  rw [g0, g1, g2, g3, g4] at h
  generalize t.drop j.toNat = l at h ⊢
  unfold nilAt
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, r⟩⟩⟩⟩⟩ <;> simp at h ⊢ <;> (try refine ⟨?_, ?_⟩) <;> (try intros) <;> simp_all

theorem t21_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t21 n t i = 1 → noNilLet f (t.drop i.toNat) = true
  | 0, _, _, _, _, _, _, h => by simp [t21] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t21] at h
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt] at h
      have hl := (lt_bsize ht).1 hlt
      have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
      rw [ite_eq_right (by simpa using c1)] at h
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have ih : t21 n t (t0 t i) = 1 → noNilLet f (t.drop (t0 t i).toNat) = true := fun h' =>
        t21_sound n f t (t0 t i) ht e2 (by omega) h'
      rw [drop_cons' hl] at e3 ⊢
      simp only [noNilLet, e3]
      by_cases k2 : bget t i = 2
      · rw [ite_eq_left (by simpa using k2)] at h
        have a1 : slice t i.toNat (t0 t i).toNat = [2] := (tok_single t i ht hl c1 2 (by decide) (by decide)).2 k2
        rw [a1]
        by_cases hj : t0 t i < bsize t
        · rw [ite_eq_left hj] at h
          have hjl := (lt_bsize ht).1 hj
          by_cases k14 : bget t (t0 t i) = 14
          · rw [ite_eq_left (by simpa using k14)] at h
            have c2 : t0 t (t0 t i) ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
            rw [ite_eq_right (by simpa using c2)] at h
            obtain ⟨f1, f2, f3⟩ := t0_sound t (t0 t i) ht hjl c2
            have n22 : t22 t (t0 t (t0 t i)) ≠ 1 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
            rw [ite_eq_right (by simpa using n22)] at h
            have hn := t22_nil t _ f2 ht n22
            have hh : (slice t (t0 t i).toNat (t0 t (t0 t i)).toNat).head? = some 14 := by
              rw [slice_head t _ _ f1 f2, ← BufL.bget_eq_getD, k14]
            simp [f3, hh, hn, ih h]
          · rw [ite_eq_right (by simpa using k14)] at h
            have hh : ∀ n r', splitTok (t.drop (t0 t i).toNat) = some (n, r') → n.head? ≠ some 14 := fun n r' e => by
              have := splitTok_head e
              rw [this, List.head?_drop]; simp only [List.getElem?_eq_getElem hjl]
              intro e2; apply k14; rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; simpa using e2
            cases hs : splitTok (t.drop (t0 t i).toNat) with
            | none => simp [ih h]
            | some nr => obtain ⟨n', r'⟩ := nr; simp [hh n' r' hs, ih h]
        · rw [ite_eq_right hj] at h
          have : (t0 t i).toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hj; omega
          rw [this] at ih ⊢
          obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          simp [splitTok, noNilLet]
      · rw [ite_eq_right (by simpa using k2)] at h
        have a1 : slice t i.toNat (t0 t i).toNat ≠ [2] := fun e => k2 ((tok_single t i ht hl c1 2 (by decide) (by decide)).1 e)
        simp [a1, ih h]
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noNilLet]

theorem t20_sound (t : Buf) (ht : t.length < 16777216) (h : t20 t ≠ []) : ds0 t = some (t20 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  have h21 : t21 16777216 t 0 = 1 := by
    rcases t21_01 16777216 t 0 with e | e
    · unfold t20 at h; rw [ite_eq_left (by simp [e])] at h; exact absurd rfl h
    · exact e
  have hnil := t21_sound 16777216 (t.length + 1) t 0 ht (by simp) (by simp) h21
  simp only [UInt64.toNat_zero, List.drop_zero] at hnil
  unfold t20 at h ⊢
  rw [ite_eq_right (by simp [h21])] at h ⊢
  rw [ite_eq_left hb] at h ⊢
  unfold ds0
  rw [hnil, ite_eq_right (by simp)]
  rw [ite_eq_left (by simpa using ht)]
  by_cases h11 : t11 16777216 t 0 = 1
  · rw [ite_eq_left (bT h11)]
    have := t11_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h11
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [ite_eq_left this]
  simp only [bF h11, Bool.false_eq_true, ite_false, ite_false] at h ⊢
  have h12 : t12 16777216 t 0 0 (bpush bnew 0) bnew 0 0 bnew = 1 := by
    rcases t12_01 16777216 t 0 0 (bpush bnew 0) bnew 0 0 bnew with e | e
    · rw [e] at h; simp [bnew] at h
    · exact e
  simp only [h12, show ((1 : UInt64) == 0) = false by decide, Bool.false_eq_true, ite_false, ite_false] at h ⊢
  have hdup := t12_sound 16777216 t 0 0 (bpush bnew 0) bnew 0 0 bnew [0] [] (t.length + 1) ht (by simp) (by simp)
    (by simp [bpush, bnew]) rep0 (by simp [bnew]) (by simp [bnew]) (fun x => by simp [seenOf, bnew]) (by simp) (.inl rfl)
    (by simp) h12
  simp only [UInt64.toNat_zero, List.drop_zero, b01] at hdup
  have hne : t9 16777216 t 0 0 (bpush bnew 0) 0 bnew ≠ [] := by
    have e0 : t11 16777216 [] 0 = 1 := by decide
    intro e; rw [e] at h; simp [bsize, e0] at h
  obtain ⟨out, g1, g2⟩ := t9_sound 16777216 t 0 0 (bpush bnew 0) 0 bnew [0] (t.length + 1) ht (by simp) (by simp)
    (by simp [bpush, bnew]) rep0 (Or.inl rfl) (by simp) hne
  simp only [UInt64.toNat_zero, List.drop_zero, b01] at g1
  rw [g2] at h ⊢
  simp only [bnew, List.nil_append] at h ⊢
  have hl := go_len _ _ _ _ _ g1
  have hO : bsize out < 16777216 := by
    cases Decidable.em (bsize out < 16777216) with
    | inl e => exact e
    | inr e => simp only [e, ite_false, ite_false] at h; exact absurd rfl h
  have hO' : out.length < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt] at hO; simp [bsize] at hO; omega
  simp only [hO, ite_true, ite_true]
  -- the output has no `match`, `with` (t11 on the output)
  have h11o : t11 16777216 out 0 = 1 := by
    refine Decidable.byContradiction fun hn => ?_
    simp [hO, hn] at h
  have hko := t11_sound _ (out.length + 1) out 0 hO' (by simp) (by simp) h11o
  simp only [UInt64.toNat_zero, List.drop_zero] at hko
  simp only [h11o, beq_self_eq_true, ↓reduceIte]
  by_cases hm : noMatch (t.length + 1) t = true
  · rw [ite_eq_left hm, go_noMatch _ _ t [0] out hm (by simp) g1]
  · rw [ite_eq_right hm, hdup]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_false]; rw [g1]; simp [hO', hko]


/-- `t392` is `first` -/
theorem t392_ok (t : Buf) (i : UInt64) (h : t392 (bget t i) ≠ 0) (hi : i.toNat ≤ t.length) : first (t.drop i.toNat) = true := by
  have e : ∀ k : UInt64, t392 k ≠ 0 → k ≠ 0 ∧ (k == 1 || k == 105 || k == 107 || (decide (48 ≤ k) && decide (k ≤ 51))) = true := by
    intro k hk; refine ⟨by rintro rfl; exact hk (by decide), ?_⟩; revert hk
    unfold t392; simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i h; intro _; right; rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.1 h; rw [UInt64.toNat_sub] at this; have := k.toNat_lt; simp at *; omega
    · (repeat' split) <;> simp_all
  obtain ⟨h0, h1⟩ := e _ h
  rw [BufL.bget_eq_getD] at h0 h1
  by_cases l : i.toNat < t.length
  · rw [drop_cons' l]; exact h1
  · exact absurd (getD_none (by omega)) h0

/-! ### the scope frame: t19 (any marker?), t17 (names equal), t18 (stack entry), t16 (copy between the markers) -/

theorem t19_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t19 n t i = 1 →
    ∀ ph, (ph = 0 ∨ ph = 1) → ∀ st, frame f (t.drop i.toNat) ph st = some (t.drop i.toNat)
  | 0, _, _, _, _, _, _, h => by simp [t19] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    intro ph hph st
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t19] at h
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt] at h
      have hl := (lt_bsize ht).1 hlt
      have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
      rw [ite_eq_right (by simpa using c1)] at h
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have hk : ¬ (47 < bget t i ∧ bget t i < 52) := fun ⟨a, b⟩ => by rw [ite_eq_left a, ite_eq_left b] at h; cases h
      have h' : t19 n t (t0 t i) = 1 := by
        by_cases a : 47 < bget t i
        · rw [ite_eq_left a, ite_eq_right (fun b => hk ⟨a, b⟩)] at h; exact h
        · rw [ite_eq_right a] at h; exact h
      have IH := t19_sound n f t (t0 t i) ht e2 (by omega) h' 1 (.inr rfl) st
      have hk' : bget t i ≠ 48 ∧ bget t i ≠ 49 ∧ bget t i ≠ 50 ∧ bget t i ≠ 51 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> exact hk ⟨by rw [e]; decide, by rw [e]; decide⟩
      rw [BufL.bget_eq_getD] at hk'
      have hph2 : ph ≠ 2 := by omega
      rw [drop_cons' hl] at e3 ⊢
      simp only [frame, hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2, hph2, ite_false, e3, IH, Option.map_some]
      rw [← drop_cons' hl, ← slice_app (Nat.le_of_lt e1)]
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [frame]

theorem bN {a b : UInt64} (h : a ≠ b) : ¬ (a == b) = true := by simpa using h

theorem slice_cons {t : Buf} {i e : Nat} (h1 : i < e) (h2 : e ≤ t.length) :
    slice t i e = t.getD i 0 :: slice t (i + 1) e := by
  simp only [slice]; rw [drop_cons' (by omega), show e - i = (e - (i + 1)) + 1 by omega]; simp

theorem t17_eq : ∀ (n : Nat) (t : Buf) (a e b : UInt64), t.length < 16777216 → a.toNat ≤ e.toNat → e.toNat ≤ t.length →
    b.toNat ≤ t.length → t17 n t a e b = 1 →
    b.toNat + (e.toNat - a.toNat) ≤ t.length ∧ slice t a.toNat e.toNat = slice t b.toNat (b.toNat + (e.toNat - a.toNat))
  | 0, _, _, _, _, _, _, _, _, h => by simp [t17] at h
  | n + 1, t, a, e, b, ht, hae, he, hb, h => by
    simp only [t17] at h
    by_cases hlt : a < e
    · rw [ite_eq_left hlt] at h
      have hl : a.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
      by_cases hbl : b < bsize t
      · rw [ite_eq_left hbl] at h
        have hbl' := (lt_bsize ht).1 hbl
        by_cases heq : bget t a = bget t b
        · rw [ite_eq_left (by simpa using heq)] at h
          have ha1 : (a + 1).toNat = a.toNat + 1 := add1 (by omega)
          have hb1 : (b + 1).toNat = b.toNat + 1 := add1 (by omega)
          obtain ⟨r1, r2⟩ := t17_eq n t (a + 1) e (b + 1) ht (by omega) he (by omega) h
          rw [ha1, hb1] at r1 r2
          refine ⟨by omega, ?_⟩
          rw [slice_cons hl he, slice_cons (i := b.toNat) (e := b.toNat + (e.toNat - a.toNat)) (by omega) (by omega), r2, show b.toNat + 1 + (e.toNat - (a.toNat + 1)) =
            b.toNat + (e.toNat - a.toNat) by omega]
          rw [BufL.bget_eq_getD, BufL.bget_eq_getD] at heq; rw [heq]
        · rw [ite_eq_right (by simpa using heq)] at h; cases h
      · rw [ite_eq_right hbl] at h; cases h
    · have : e.toNat = a.toNat := by have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); omega
      refine ⟨by omega, ?_⟩; simp [slice, this]

/-- a stack entry's scope name: 0 an unnamed section, else the name token at that position -/
def nmOf (t : Buf) (a : UInt64) : List UInt64 := if a = 0 then [] else slice t a.toNat (t0 t a).toNat

/-- the open-scope stack `s` (depth `d`) holds the positions `ps`, innermost first -/
def SR (t s : Buf) (d : UInt64) (ps : List UInt64) : Prop :=
  ps.length = d.toNat ∧ d.toNat ≤ s.length ∧ (∀ j, j < d.toNat → s.getD j 0 = ps.getD (d.toNat - 1 - j) 0) ∧
  ∀ a ∈ ps, a ≠ 0 → a.toNat < t.length ∧ t0 t a ≠ 0

theorem sr0 (t : Buf) : SR t bnew 0 [] := ⟨rfl, by simp [bnew], fun j hj => by simp at hj, fun a ha => by simp at ha⟩

theorem sr_push {t s : Buf} {d v : UInt64} {ps : List UInt64} (h : SR t s d ps) (hs : s.length < 16777216)
    (hd : d.toNat + 1 < 16777216) (hv : v ≠ 0 → v.toNat < t.length ∧ t0 t v ≠ 0) :
    SR t (t18 s d v) (d + 1) (v :: ps) ∧ (t18 s d v).length ≤ max s.length (d.toNat + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd1 : (d + 1).toNat = d.toNat + 1 := add1 (by omega)
  have key : (t18 s d v).length = max s.length (d.toNat + 1) ∧
      ∀ j, j < d.toNat + 1 → (t18 s d v).getD j 0 = if j = d.toNat then v else s.getD j 0 := by
    unfold t18
    by_cases hlt : d < bsize s
    · rw [ite_eq_left hlt]; have hl := (lt_bsize hs).1 hlt
      refine ⟨by simp [bset]; omega, fun j hj => ?_⟩
      simp only [bset, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases e : j = d.toNat
      · subst e; simp [hl]
      · simp [Ne.symm e, e]
    · rw [ite_eq_right hlt]
      have : d.toNat = s.length := by have := (not_congr (lt_bsize hs)).1 hlt; omega
      refine ⟨by simp [bpush]; omega, fun j hj => ?_⟩
      simp only [bpush, List.getD_eq_getElem?_getD]
      by_cases e : j = d.toNat
      · subst e; simp [this]
      · rw [List.getElem?_append_left (by omega)]; simp [e]
  refine ⟨⟨by simp [h1, hd1], by rw [key.1, hd1]; omega, fun j hj => ?_, fun a ha hne => ?_⟩, Nat.le_of_eq key.1⟩
  · rw [hd1] at hj ⊢
    rw [key.2 j hj]
    by_cases e : j = d.toNat
    · subst e; simp
    · rw [ite_eq_right e, h3 j (by omega), show d.toNat + 1 - 1 - j = (d.toNat - 1 - j) + 1 by omega]; simp
  · simp at ha; rcases ha with rfl | ha
    · exact hv hne
    · exact h4 a ha hne

theorem sr_pop {t s : Buf} {d : UInt64} {ps : List UInt64} (h : SR t s d ps) (hd : 0 < d.toNat) :
    SR t s (d - 1) ps.tail ∧ bget s (d - 1) = ps.headD 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd1 : (d - 1).toNat = d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  refine ⟨⟨by simp [h1, hd1], by omega, fun j hj => ?_, fun a ha hne => h4 a (List.mem_of_mem_tail ha) hne⟩, ?_⟩
  · rw [hd1] at hj ⊢; rw [h3 j (by omega)]
    cases ps with
    | nil => simp at h1; omega
    | cons p ps => simp only [List.tail_cons, show d.toNat - 1 - j = (d.toNat - 1 - 1 - j) + 1 by omega]; simp
  · rw [BufL.bget_eq_getD, hd1, h3 _ (by omega), show d.toNat - 1 - (d.toNat - 1) = 0 by omega]
    cases ps with
    | nil => simp at h1; omega
    | cons p ps => simp

theorem nmOf_ne {t : Buf} {a : UInt64} (ha : a ≠ 0) : nmOf t a = slice t a.toNat (t0 t a).toNat := by simp [nmOf, ha]

/-- `t16`'s test `b` of the word `w` after a marker (at `j = i + 1`): the tokens from `j` are at their end, or start
with `def` or a scope marker (`bnd`) -/
theorem t23_eq (t : Buf) (j : UInt64) (ht : t.length < 16777216) (hj : j.toNat ≤ t.length) {w : UInt64}
    (hw : (if j < bsize t then bget t j else 1) = w)
    (h : (if w == 1 then w else if 47 < w then if w < 52 then 1 else 0 else 0) = 1) : bnd (t.drop j.toNat) = true := by
  by_cases hlt : j < bsize t
  · rw [ite_eq_left hlt] at hw
    have hl := (lt_bsize ht).1 hlt
    rw [drop_cons' hl, ← BufL.bget_eq_getD t j, hw]
    by_cases k1 : w = 1
    · simp [bnd, k1]
    rw [ite_eq_right (bN k1)] at h
    by_cases a : 47 < w
    · rw [ite_eq_left a] at h
      by_cases b : w < 52
      · simp [bnd, a, b]
      · rw [ite_eq_right b] at h; exact absurd h (by decide)
    · rw [ite_eq_right a] at h; exact absurd h (by decide)
  · have : j.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
    rw [this]; simp [bnd]

theorem t16_sound : ∀ (n : Nat) (t : Buf) (i ph : UInt64) (s : Buf) (d : UInt64) (o : Buf) (ps : List UInt64) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f → ph.toNat ≤ 2 → SR t s d ps →
    d.toNat ≤ i.toNat → s.length ≤ i.toNat → t16 n t i ph s d o ≠ [] →
    ∃ body, frame f (t.drop i.toNat) ph.toNat (ps.map (nmOf t)) = some body ∧ body.length + i.toNat ≤ t.length ∧
      t16 n t i ph s d o = o ++ body
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [t16, bnew] at h
  | n + 1, t, i, ph, s, d, o, ps, f, ht, hi, hf, hph, hS, hdi, hsi, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hnb : ∀ {x : Buf}, x = bnew → x ≠ [] → False := fun e hx => hx (by rw [e]; rfl)
    simp only [t16] at h ⊢
    generalize hW : (if i + 1 < bsize t then bget t (i + 1) else 1) = W at h ⊢
    generalize hB : (if W == 1 then W else if 47 < W then if W < 52 then 1 else 0 else 0) = B at h ⊢
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [ite_eq_right hlt]
      exact ⟨[], by rw [this]; simp [frame], by simp; omega, by simp⟩
    rw [ite_eq_left hlt] at h ⊢
    have hl := (lt_bsize ht).1 hlt
    rw [drop_cons' hl]
    have hk' : t.getD i.toNat 0 = bget t i := (BufL.bget_eq_getD t i).symm
    rw [hk']
    generalize hk : bget t i = k at h ⊢
    have hi1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
    by_cases k48 : k = 48
    · subst k48
      rw [ite_eq_left (bT rfl)] at h ⊢
      by_cases hp0 : ph = 0
      case neg =>
        rw [ite_eq_right (by simpa using hp0)] at h; exact (h rfl).elim
      subst hp0
      rw [ite_eq_left (bT rfl)] at h ⊢
      by_cases hi1l : i + 1 < bsize t
      case neg =>
        rw [ite_eq_right hi1l] at h; exact (h rfl).elim
      rw [ite_eq_left hi1l] at h ⊢
      have hl1 := (lt_bsize ht).1 hi1l
      by_cases hj0 : t0 t (i + 1) = 0
      · rw [ite_eq_left (bT hj0)] at h; exact (h rfl).elim
      rw [ite_eq_right (bN hj0)] at h ⊢
      obtain ⟨e1, e2, e3⟩ := t0_sound t (i + 1) ht hl1 hj0
      rw [hi1] at e1 e3
      have hv : i + 1 ≠ 0 := fun e => by rw [e] at hi1; simp at hi1
      obtain ⟨hS', hlen'⟩ := sr_push hS (by omega) (by omega) (v := i + 1) (fun _ => ⟨by omega, hj0⟩)
      obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (t0 t (i + 1)) 0 (t18 s d (i + 1)) (d + 1) o ((i + 1) :: ps) f ht e2
        (by omega) (by simp) hS' (by rw [add1 (by omega)]; omega) (by omega) h
      refine ⟨body, ?_, by omega, g3⟩
      simp only [UInt64.toNat_zero, frame, ite_true, e3]
      simp only [List.map_cons, nmOf_ne hv, hi1, UInt64.toNat_zero] at g1
      exact g1
    by_cases k50 : k = 50
    · subst k50
      rw [ite_eq_right (by decide), ite_eq_left (bT rfl)] at h ⊢
      obtain ⟨hS', hlen'⟩ := sr_push hS (by omega) (by omega) (v := 0) (fun e => absurd rfl e)
      by_cases hp0 : ph = 0
      case neg =>
        rw [ite_eq_right (bN hp0)] at h ⊢
        by_cases hp1 : ph = 1
        case neg =>
          rw [ite_eq_right (bN hp1)] at h; exact (h rfl).elim
        subst hp1
        rw [ite_eq_left (bT rfl)] at h ⊢
        by_cases h23 : B = 1
        case neg =>
          rw [ite_eq_right (bN h23)] at h; exact (h rfl).elim
        rw [ite_eq_left (bT h23)] at h ⊢
        have hb := t23_eq t (i + 1) ht (by omega) hW (hB.trans h23)
        rw [hi1] at hb
        obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (i + 1) 1 (t18 s d 0) (d + 1) o (0 :: ps) f ht (by omega)
          (by omega) (by decide) hS' (by rw [add1 (by omega), hi1]; omega) (by omega) h
        refine ⟨body, ?_, by omega, g3⟩
        simp (config := {decide := true}) only [frame, ite_true, ite_false, hb, and_self]
        simp only [List.map_cons, nmOf, ite_true, hi1, show (1 : UInt64).toNat = 1 from rfl] at g1
        exact g1
      subst hp0
      rw [ite_eq_left (bT rfl)] at h ⊢
      obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (i + 1) 0 (t18 s d 0) (d + 1) o (0 :: ps) f ht (by omega)
        (by omega) (by simp) hS' (by rw [add1 (by omega), hi1]; omega) (by omega) h
      refine ⟨body, ?_, by omega, g3⟩
      simp (config := {decide := true}) only [frame, ite_true, ite_false]
      simp only [List.map_cons, nmOf, ite_true, hi1, UInt64.toNat_zero] at g1
      exact g1
    by_cases k49 : k = 49
    · subst k49
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (bT rfl)] at h ⊢
      by_cases hi1l : i + 1 < bsize t
      case neg =>
        rw [ite_eq_right hi1l] at h; exact (h rfl).elim
      rw [ite_eq_left hi1l] at h ⊢
      have hl1 := (lt_bsize ht).1 hi1l
      by_cases hj0 : t0 t (i + 1) = 0
      · rw [ite_eq_left (bT hj0)] at h; exact (h rfl).elim
      rw [ite_eq_right (bN hj0)] at h ⊢
      obtain ⟨e1, e2, e3⟩ := t0_sound t (i + 1) ht hl1 hj0
      rw [hi1] at e1 e3
      by_cases hd0 : 0 < d
      case neg =>
        rw [ite_eq_right hd0] at h; exact (h rfl).elim
      rw [ite_eq_left hd0] at h ⊢
      have hd0' : 0 < d.toNat := UInt64.lt_iff_toNat_lt.1 hd0
      obtain ⟨hS', htop⟩ := sr_pop hS hd0'
      have hdm : (d - 1).toNat = d.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
      rw [htop] at h ⊢
      by_cases ha0 : 0 < ps.headD 0
      case neg =>
        rw [ite_eq_right ha0] at h; exact (h rfl).elim
      rw [ite_eq_left ha0] at h ⊢
      have hane : ps.headD 0 ≠ 0 := fun e => by rw [e] at ha0; exact absurd ha0 (by decide)
      obtain ⟨p, ps', rfl⟩ : ∃ p ps', ps = p :: ps' := by
        cases ps with
        | nil => simp at hane
        | cons p ps' => exact ⟨p, ps', rfl⟩
      simp only [List.headD_cons] at hane h ⊢
      obtain ⟨pa1, pa2⟩ := hS.2.2.2 p (by simp) hane
      obtain ⟨q1, q2, q3⟩ := t0_sound t p ht pa1 pa2
      by_cases hlen : t0 t (i + 1) - (i + 1) = t0 t p - p
      case neg =>
        simp only [bF hlen, Bool.false_eq_true, ite_false] at h; exact (h rfl).elim
      simp only [bT hlen, ite_true] at h ⊢
      by_cases h17 : t17 16777216 t p (t0 t p) (i + 1) = 1
      case neg =>
        simp only [bF h17, Bool.false_eq_true, ite_false] at h; exact (h rfl).elim
      simp only [bT h17, ite_true] at h ⊢
      obtain ⟨c1, c2⟩ := t17_eq _ t p (t0 t p) (i + 1) ht (by omega) q2 (by omega) h17
      have hl' : (t0 t (i + 1)).toNat - (i.toNat + 1) = (t0 t p).toNat - p.toNat := by
        have := congrArg UInt64.toNat hlen
        rwa [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi1] at this
      rw [hi1] at c1 c2
      have hnm : slice t (i.toNat + 1) (t0 t (i + 1)).toNat = nmOf t p := by
        rw [nmOf_ne hane, c2, show i.toNat + 1 + ((t0 t p).toNat - p.toNat) = (t0 t (i + 1)).toNat by omega]
      obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (t0 t (i + 1)) 2 s (d - 1) o ps' f ht e2 (by omega) (by decide) hS'
        (by rw [hdm]; omega) (by omega) h
      refine ⟨body, ?_, by omega, g3⟩
      simp (config := {decide := true}) only [frame, ite_true, ite_false, e3, List.map_cons, List.head?_cons, hnm,
        List.tail_cons]
      simpa using g1
    by_cases k51 : k = 51
    · subst k51
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (bT rfl)] at h ⊢
      by_cases hd0 : 0 < d
      case neg =>
        rw [ite_eq_right hd0] at h; exact (h rfl).elim
      rw [ite_eq_left hd0] at h ⊢
      have hd0' : 0 < d.toNat := UInt64.lt_iff_toNat_lt.1 hd0
      obtain ⟨hS', htop⟩ := sr_pop hS hd0'
      have hdm : (d - 1).toNat = d.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
      rw [htop] at h ⊢
      by_cases ha0 : ps.headD 0 = 0
      case neg =>
        rw [ite_eq_right (by simpa using ha0)] at h; exact (h rfl).elim
      rw [ite_eq_left (bT ha0)] at h ⊢
      obtain ⟨p, ps', rfl⟩ : ∃ p ps', ps = p :: ps' := by
        cases ps with
        | nil => have := hS.1; simp at this; omega
        | cons p ps' => exact ⟨p, ps', rfl⟩
      simp only [List.headD_cons] at ha0
      by_cases hp1 : ph = 1
      · subst hp1
        rw [ite_eq_left (bT rfl)] at h ⊢
        by_cases h23 : B = 1
        case neg =>
          rw [ite_eq_right (bN h23)] at h; exact (h rfl).elim
        rw [ite_eq_left (bT h23)] at h ⊢
        have hb := t23_eq t (i + 1) ht (by omega) hW (hB.trans h23)
        rw [hi1] at hb
        obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (i + 1) 1 s (d - 1) o ps' f ht (by omega) (by omega) (by decide) hS'
          (by rw [hdm, hi1]; omega) (by omega) h
        refine ⟨body, ?_, by omega, g3⟩
        simp (config := {decide := true}) only [frame, ite_true, ite_false, List.map_cons, List.head?_cons, nmOf, ha0,
          List.tail_cons, hb]
        simpa [hi1] using g1
      rw [ite_eq_right (bN hp1)] at h ⊢
      have hp1' : ph.toNat ≠ 1 := fun e => hp1 (UInt64.toNat.inj (by simpa using e))
      obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (i + 1) 2 s (d - 1) o ps' f ht (by omega) (by omega) (by decide) hS'
        (by rw [hdm, hi1]; omega) (by omega) h
      refine ⟨body, ?_, by omega, g3⟩
      simp (config := {decide := true}) only [frame, ite_true, ite_false, List.map_cons, List.head?_cons, nmOf, ha0,
        List.tail_cons, hp1']
      simpa [hi1] using g1
    rw [ite_eq_right (bN k48), ite_eq_right (bN k50), ite_eq_right (bN k49), ite_eq_right (bN k51)] at h ⊢
    by_cases hp2 : ph = 2
    · rw [ite_eq_left (bT hp2)] at h; exact (h rfl).elim
    rw [ite_eq_right (bN hp2)] at h ⊢
    by_cases hj0 : t0 t i = 0
    · rw [ite_eq_left (bT hj0)] at h; exact (h rfl).elim
    rw [ite_eq_right (bN hj0)] at h ⊢
    obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl hj0
    rw [t6_eq _ t i (t0 t i) o ht e2 (by omega) (by omega)] at h ⊢
    obtain ⟨body, g1, g2, g3⟩ := t16_sound n t (t0 t i) 1 s d _ ps f ht e2 (by omega) (by decide) hS (by omega)
      (by omega) h
    refine ⟨slice t i.toNat (t0 t i).toNat ++ body, ?_, ?_, by rw [g3]; simp⟩
    · have hp2' : ph.toNat ≠ 2 := fun e => hp2 (UInt64.toNat.inj (by simpa using e))
      rw [drop_cons' hl, hk', hk] at e3
      simp only [frame, k48, k50, k49, k51, hp2', ite_false, e3]
      simpa using g1
    · rw [List.length_append, slice_len (Nat.le_of_lt e1) e2]; omega

end DsSpec

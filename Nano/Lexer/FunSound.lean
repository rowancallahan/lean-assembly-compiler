/- Nano/Lexer/FunSound: the definition-form stage `C.t127` (Nano/Lexer/Dsg.lean) meets its specification `FunSpec.fnDs`
(Nano/Lexer/FunSpec.lean): `t127_sound : C.t127 t ≠ [] → FunSpec.fnDs t = some (C.t127 t)`.  Testing/notes/FE_FUN.md. -/
import Nano.Lexer.DsSound
import Nano.Lexer.FunSpec
namespace FunSpec
open C DsSpec

/-! ### types (t112-t115) -/

theorem t112_eq (k : UInt64) : t112 k = if isTy k then 1 else 0 := by
  unfold t112
  by_cases h : k < 64
  · rw [ite_eq_left h]
    have tab : ∀ n : Fin 64, ((UInt64.ofNat n.1 - UInt64.ofNat n.1 + 515396272344) >>> UInt64.ofNat n.1) &&& 1 =
        if isTy (UInt64.ofNat n.1) then 1 else 0 := by decide
    have := tab ⟨k.toNat, UInt64.lt_iff_toNat_lt.1 h⟩
    simpa using this
  · rw [ite_eq_right h]
    have : isTy k = (k == 135) := by
      unfold isTy
      have q : ∀ c : UInt64, c < 64 → (k == c) = false := fun c hc => by rw [beq_eq_false_iff_ne]; rintro rfl; exact h hc
      simp only [q 3 (by decide), q 4 (by decide), q 6 (by decide), q 7 (by decide), q 16 (by decide), q 17 (by decide), q 35 (by decide), q 36 (by decide), q 37 (by decide), q 38 (by decide), Bool.false_or]
    rw [this]

theorem t112_one (k : UInt64) : (t112 k == 1) = isTy k := by
  rw [t112_eq]; cases isTy k <;> rfl

theorem t113_sound : ∀ (n : Nat) (t : Buf) (p : UInt64), t.length < 16777216 → p.toNat ≤ t.length → t.length - p.toNat ≤ n →
    p.toNat ≤ (t113 n t p).toNat ∧ (t113 n t p).toNat ≤ t.length ∧ aft (t.drop p.toNat) = t.drop (t113 n t p).toNat ∧
      (t.drop p.toNat).takeWhile isTy = slice t p.toNat (t113 n t p).toNat
  | 0, t, p, _, hp, hn => by
    have e : p.toNat = t.length := by omega
    simp only [t113]
    exact ⟨Nat.le_refl _, hp, by rw [e]; simp [aft], by rw [e]; simp [slice]⟩
  | n + 1, t, p, ht, hp, hn => by
    simp only [t113]
    by_cases hlt : p < bsize t
    case neg =>
      have e : p.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [ite_eq_right hlt]
      exact ⟨Nat.le_refl _, hp, by rw [e]; simp [aft], by rw [e]; simp [slice]⟩
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt, t112_one]
    have hd := drop_cons' hl
    rw [← BufL.bget_eq_getD] at hd
    by_cases hk : isTy (bget t p) = true
    · rw [ite_eq_left hk]
      have h1 := add1 (p := p) (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := t113_sound n t (p + 1) ht (by omega) (by omega)
      rw [h1] at a1 a3 a4
      refine ⟨by omega, a2, ?_, ?_⟩
      · rw [hd]; unfold aft at a3 ⊢; rw [List.dropWhile_cons_of_pos hk, a3]
      · rw [hd, List.takeWhile_cons_of_pos hk, a4, slice_cons (i := p.toNat) (by omega) a2, ← BufL.bget_eq_getD]
    · rw [ite_eq_right hk]
      refine ⟨Nat.le_refl _, hp, ?_, ?_⟩
      · rw [hd]; unfold aft; rw [List.dropWhile_cons_of_neg hk]
      · rw [hd, List.takeWhile_cons_of_neg hk]; simp [slice]

/-- the arrow found: the type before it and the rest -/
theorem t114_some : ∀ (n : Nat) (t : Buf) (p : UInt64), t.length < 16777216 → p.toNat ≤ t.length → t114 n t p ≠ 0 →
    p.toNat ≤ (t114 n t p).toNat ∧ (t114 n t p).toNat < t.length ∧
      tySeg (t.drop p.toNat) = some (slice t p.toNat (t114 n t p).toNat, t.drop ((t114 n t p).toNat + 1))
  | 0, _, _, _, _, h => by simp [t114] at h
  | n + 1, t, p, ht, hp, h => by
    simp only [t114] at h ⊢
    by_cases hlt : p < bsize t
    case neg => rw [ite_eq_right hlt] at h; exact absurd rfl h
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt, t112_one] at h ⊢
    have hd := drop_cons' hl
    rw [← BufL.bget_eq_getD] at hd
    by_cases h17 : bget t p = 17
    · rw [ite_eq_left (bT h17)]
      refine ⟨Nat.le_refl _, hl, ?_⟩
      rw [hd, tySeg, ite_eq_left h17]; simp [slice]
    rw [ite_eq_right (bN h17)] at h ⊢
    by_cases hk : isTy (bget t p) = true
    · rw [ite_eq_left hk] at h ⊢
      have h1 := add1 (p := p) (by omega)
      obtain ⟨a1, a2, a3⟩ := t114_some n t (p + 1) ht (by omega) h
      rw [h1] at a1 a3
      refine ⟨by omega, a2, ?_⟩
      rw [hd, tySeg, ite_eq_right h17, ite_eq_left hk, a3, slice_cons (i := p.toNat) (by omega) (by omega), ← BufL.bget_eq_getD]; rfl
    · rw [ite_eq_right hk] at h; exact absurd rfl h

/-- no arrow -/
theorem t114_none : ∀ (n : Nat) (t : Buf) (p : UInt64), t.length < 16777216 → 0 < p.toNat → p.toNat ≤ t.length →
    t.length - p.toNat ≤ n → t114 n t p = 0 → tySeg (t.drop p.toNat) = none
  | 0, t, p, _, _, _, hn, _ => by
    have e : p.toNat = t.length := by omega
    rw [e]; simp [tySeg]
  | n + 1, t, p, ht, h0, hp, hn, h => by
    simp only [t114] at h
    by_cases hlt : p < bsize t
    case neg =>
      have e : p.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [e]; simp [tySeg]
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt, t112_one] at h
    have hd := drop_cons' hl
    rw [← BufL.bget_eq_getD] at hd
    by_cases h17 : bget t p = 17
    · rw [ite_eq_left (bT h17)] at h; rw [h] at h0; simp at h0
    rw [ite_eq_right (bN h17)] at h
    by_cases hk : isTy (bget t p) = true
    · rw [ite_eq_left hk] at h
      have h1 := add1 (p := p) (by omega)
      have := t114_none n t (p + 1) ht (by omega) (by omega) (by omega) h
      rw [h1] at this
      rw [hd, tySeg, ite_eq_right h17, ite_eq_left hk, this]; rfl
    · rw [hd, tySeg, ite_eq_right h17, ite_eq_right hk]

/-- the words at and after a position, by `bget` -/
theorem head_bget (t : Buf) (p : UInt64) (hp : p.toNat < t.length) : (t.drop p.toNat) = bget t p :: t.drop (p.toNat + 1) := by
  rw [drop_cons' hp, BufL.bget_eq_getD]
theorem bget_end {t : Buf} {p : UInt64} (hp : t.length ≤ p.toNat) : bget t p = 0 := by
  rw [BufL.bget_eq_getD, getD_none hp]

/-- a bare `Nat` before an `→` (t157) -/
theorem t157_eq : ∀ (n : Nat) (t : Buf) (p s : UInt64), t.length < 16777216 → p.toNat ≤ t.length → t.length - p.toNat ≤ n →
    (t157 n t p s == 1) = hasNat (s == 1) (t.drop p.toNat)
  | 0, t, p, s, _, hp, hn => by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, t, p, s, ht, hp, hn => by
    simp only [t157]
    by_cases hlt : p < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [ite_eq_right hlt, List.drop_eq_nil_of_le (by omega)]; rfl
    have hl := (lt_bsize ht).1 hlt
    have h1 := add1 (p := p) (by omega)
    rw [ite_eq_left hlt, t112_one, head_bget t p hl, hasNat]
    by_cases hk : isTy (bget t p) = true
    case neg => rw [ite_eq_right hk]; simp [hk]
    have h17 : (t.drop (p.toNat + 1)).head? = some 17 ↔ bget t (p + 1) = 17 := by
      by_cases hl1 : p.toNat + 1 < t.length
      · rw [← h1, head_bget t (p + 1) (by omega)]; simp
      · rw [bget_end (p := p + 1) (by omega), List.drop_eq_nil_of_le (by omega)]; simp
    have IH := t157_eq n t (p + 1) (if bget t p == 17 then 1 else 0) ht (by omega) (by omega)
    have e1 : ((if bget t p == 17 then (1 : UInt64) else 0) == 1) = (bget t p == 17) := by cases bget t p == 17 <;> rfl
    rw [e1, h1] at IH
    rw [ite_eq_left hk, hk, Bool.true_and, ← IH]
    have e2 : ((t.drop (p.toNat + 1)).head? == some 17) = (bget t (p + 1) == 17) := by
      by_cases h : bget t (p + 1) = 17
      · rw [bT h, h17.2 h]; rfl
      · rw [bF h]; exact beq_eq_false_iff_ne.2 fun e => h (h17.1 e)
    rw [e2]
    cases s == 1 <;> cases bget t p == 35 <;> cases bget t (p + 1) == 17 <;> simp (config := {decide := true})

/-- C's test for the words 72 and 73 -/
theorem funK (k : UInt64) : (k - 72 < 2) = (isFun k = true) := by
  have : (k - 72 < 2) ↔ (k = 72 ∨ k = 73) := by
    constructor
    · intro h; have := UInt64.lt_iff_toNat_lt.1 h; rw [UInt64.toNat_sub] at this
      have l := k.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.reduceToNat] at *; omega
    · rintro (rfl | rfl) <;> decide
  simp [isFun, this]
theorem t115_eq (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hi : i.toNat ≤ t.length) :
    t115 t i = if hdK (t.drop i.toNat) then 1 else 0 := by
  obtain ⟨a1, a2, a3, -⟩ := t113_sound 16777216 t i ht hi (by omega)
  unfold t115 hdK
  simp only [funK]
  rw [a3]
  generalize t113 16777216 t i = j at *
  by_cases hl : j.toNat < t.length
  case neg =>
    rw [bget_end (by omega), List.drop_eq_nil_of_le (by omega)]; simp (config := {decide := true})
  rw [head_bget t j hl]
  by_cases h9 : bget t j = 9
  · simp only [h9, beq_self_eq_true, ite_true]
    have h1 := add1 (p := j) (by omega)
    by_cases hl1 : j.toNat + 1 < t.length
    · rw [← h1, head_bget t (j + 1) (by omega)]; simp
    · rw [bget_end (p := j + 1) (by omega), List.drop_eq_nil_of_le (by omega)]; simp (config := {decide := true})
  rw [ite_eq_right (bN h9)]
  by_cases h18 : bget t j = 18
  · simp only [h18, beq_self_eq_true, ite_true]
    rw [t157_eq 16777216 t i 1 ht hi (by omega), b11]
    cases hasNat true (t.drop i.toNat) <;> rfl
  · rw [ite_eq_right (bN h18)]
    split
    · rename_i e; exact absurd (List.cons.inj e).1 h9
    · rename_i e; exact absurd (List.cons.inj e).1 h18
    · simp

/-! ### malformed tokens: C's `t0` is 0 only where `splitTok` fails -/

theorem t1_none : ∀ (n : Nat) (t : Buf) (j : UInt64), t.length < 16777216 → j.toNat ≤ t.length → t.length - j.toNat < n →
    t1 n t j = 0 → identTok (t.drop j.toNat) = none
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, t, j, ht, hj, hn, h => by
    simp only [t1] at h
    by_cases hlt : j < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h
    rw [head_bget t j hl]
    have h1 := add1 (p := j) (by omega)
    by_cases h0 : bget t j = 0
    · rw [ite_eq_left (bT h0)] at h
      rw [h] at h1; simp at h1
    rw [ite_eq_right (bN h0)] at h
    by_cases h11 : bget t j = 1
    · rw [ite_eq_left (bT h11)] at h
      by_cases hlt1 : j + 1 < bsize t
      · have hl1 := (lt_bsize ht).1 hlt1
        rw [ite_eq_left hlt1] at h
        have h2 := add2 (p := j) (by omega)
        have := t1_none n t (j + 2) ht (by omega) (by omega) h
        rw [h2] at this
        rw [h11, ← h1, head_bget t (j + 1) hl1, h1, identTok, this]; rfl
      · have := (not_congr (lt_bsize ht)).1 hlt1
        rw [List.drop_eq_nil_of_le (as := t) (by omega), h11]; rfl
    · generalize t.drop (j.toNat + 1) = r
      cases r with
      | nil => simp [identTok, h0]
      | cons b r => simp [identTok, h0, h11]

theorem t0_none (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hi : i.toNat < t.length) (h : t0 t i = 0) :
    splitTok (t.drop i.toNat) = none := by
  unfold t0 at h
  rw [head_bget t i hi]
  by_cases h5 : bget t i = 5
  · rw [ite_eq_left (bT h5)] at h
    by_cases h8 : i + 8 < bsize t
    · rw [ite_eq_left h8] at h
      have := add9 (p := i) (by omega)
      rw [h] at this; simp at this
    · have := (not_congr (lt_bsize ht)).1 h8
      rw [add8 (by omega)] at this
      simp only [splitTok, h5, ite_true, List.length_drop]
      rw [ite_eq_right (by omega)]
  rw [ite_eq_right (bN h5)] at h
  by_cases h14 : bget t i = 14
  · rw [ite_eq_left (bT h14)] at h
    have h1 := add1 (p := i) (by omega)
    have := t1_none 16777216 t (i + 1) ht (by omega) (by omega) h
    rw [h1] at this
    simp only [splitTok, h14, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, this]; rfl
  · rw [ite_eq_right (bN h14)] at h
    have := add1 (p := i) (by omega)
    rw [h] at this; simp at this

/-- the token at `i`, as `splitTok` sees it -/
structure At (t : Buf) (i : UInt64) (A : List UInt64) : Prop where
  lt : i.toNat < (t0 t i).toNat
  le : (t0 t i).toNat ≤ t.length
  sp : splitTok (t.drop i.toNat) = some (A, t.drop (t0 t i).toNat)
  sl : slice t i.toNat (t0 t i).toNat = A
  hd : A.head? = some (bget t i)
  one : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ bget t i = x)

theorem at_tok (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hi : i.toNat < t.length) (h : t0 t i ≠ 0) :
    At t i (slice t i.toNat (t0 t i).toNat) := by
  obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hi h
  exact ⟨e1, e2, e3, rfl, by rw [slice_head t _ _ e1 e2, BufL.bget_eq_getD],
    fun x h5 h14 => tok_single t i ht hi h x h5 h14⟩

theorem At.hd14 {t : Buf} {i : UInt64} {A : List UInt64} (h : At t i A) : A.head? = some 14 ↔ bget t i = 14 := by
  rw [h.hd]; simp

/-! ### the names of a group or a clause (t116, t117) -/

theorem t116_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f →
    t116 n t i ≠ 0 → i.toNat < (t116 n t i).toNat ∧ (t116 n t i).toNat ≤ t.length ∧
      colon f (t.drop i.toNat) = some (t.drop (t116 n t i).toNat)
  | 0, _, _, _, _, _, _, h => by simp [t116] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t116] at h ⊢
    by_cases hlt : i < bsize t
    case neg => rw [ite_eq_right hlt] at h; exact absurd rfl h
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    by_cases h14 : bget t i = 14
    · rw [ite_eq_left (bT h14)] at h ⊢
      have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
      rw [ite_eq_right (bN c1)] at h ⊢
      have a := at_tok t i ht hl c1
      have := a.lt
      obtain ⟨b1, b2, b3⟩ := t116_sound n f t _ ht a.le (by omega) h
      refine ⟨by omega, b2, ?_⟩
      simp only [colon, a.sp, Option.bind_some, a.hd14.2 h14, ite_true]; exact b3
    · rw [ite_eq_right (bN h14)] at h ⊢
      by_cases h8 : bget t i = 8
      · have h1 := add1 (p := i) (by omega)
        rw [ite_eq_left (bT h8), h1]
        refine ⟨by omega, by omega, ?_⟩
        rw [head_bget t i hl, h8]; simp [colon, splitTok]
      · rw [ite_eq_right (bN h8)] at h; exact absurd rfl h

theorem t117_eq : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f →
    t.length - i.toNat < n → (t117 n t i == 1) = row f (t.drop i.toNat)
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, f, t, i, ht, hi, hf, hn => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t117, row]
    by_cases hl : i.toNat < t.length
    case neg =>
      rw [bget_end (by omega), List.drop_eq_nil_of_le (by omega)]; simp (config := {decide := true}) [splitTok]
    by_cases c1 : t0 t i = 0
    · rw [t0_none t i ht hl c1]
      simp only [c1, beq_self_eq_true, ite_true]
      by_cases h14 : bget t i = 14 <;> simp (config := {decide := true}) [h14]
    have a := at_tok t i ht hl c1
    rw [a.sp]
    simp only []
    by_cases h14 : bget t i = 14
    case neg =>
      have : ¬ (slice t i.toNat (t0 t i).toNat).head? = some 14 := fun e => h14 (a.hd14.1 e)
      simp [h14, this]
    simp only [bT h14, ite_true, a.hd14.2 h14, bF c1, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_and]
    have hlt := a.lt
    have hle := a.le
    generalize t0 t i = j at *
    by_cases hj : j.toNat < t.length
    case neg => rw [bget_end (p := j) (by omega), List.drop_eq_nil_of_le (as := t) (i := j.toNat) (by omega)]; simp (config := {decide := true})
    rw [head_bget t j hj]
    by_cases h19 : bget t j = 19
    · simp [h19]
    simp only [bF h19, Bool.false_eq_true, ite_false]
    by_cases h15 : bget t j = 15
    · have h1 := add1 (p := j) (by omega)
      have := t117_eq n f t (j + 1) ht (by omega) (by omega) (by omega)
      rw [h1] at this
      simp only [h15, beq_self_eq_true, ite_true]; exact this
    · simp only [bF h15, Bool.false_eq_true, ite_false]
      split
      · rename_i e; exact absurd (List.cons.inj e).1 h19
      · rename_i e; exact absurd (List.cons.inj e).1 h15
      · rfl

theorem t131_sound : ∀ (n f : Nat) (t : Buf) (i c : UInt64), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f →
    c.toNat ≤ i.toNat → t131 n t i c ≠ 0 → flat f (t.drop i.toNat) c.toNat = true
  | 0, _, _, _, _, _, _, _, _, h => by simp [t131] at h
  | n + 1, f, t, i, c, ht, hi, hf, hc, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t131] at h
    by_cases hlt : i < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    have a2 := a.le
    simp only [flat, a.sp, a.one 1 (by decide) (by decide), a.one 2 (by decide) (by decide), a.one 9 (by decide) (by decide),
      a.one 6 (by decide) (by decide), a.one 13 (by decide) (by decide), a.one 7 (by decide) (by decide)]
    by_cases k1 : bget t i = 1
    · rw [ite_eq_left k1]
    rw [ite_eq_right (bN k1)] at h
    rw [ite_eq_right k1]
    have c0 : c.toNat = 0 ↔ c = 0 := by rw [← UInt64.toNat_inj]; rfl
    by_cases cz : c = 0
    · subst cz
      rw [ite_eq_left (bT rfl)] at h
      rw [ite_eq_right (fun e => e.1 rfl)]
      have := t131_sound n f t _ _ ht a2 (by omega) (by repeat' split
                                                        all_goals simp; try omega) h
      by_cases k9 : bget t i = 9
      · simpa [k9] using this
      by_cases k6 : bget t i = 6
      · simpa [k6] using this
      · simpa [k9, k6] using this
    rw [ite_eq_right (bN cz)] at h
    by_cases k2 : bget t i = 2
    · rw [ite_eq_left (bT k2)] at h; exact absurd rfl h
    rw [ite_eq_right (bN k2), t2_eq t i _ ht a1 a2] at h
    by_cases km : slice t i.toNat (t0 t i).toNat = MATCH
    · rw [ite_eq_left km] at h; exact absurd rfl h
    rw [ite_eq_right km, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h
    rw [ite_eq_right (fun e => e.2.elim km k2)]
    have hp : 0 < c.toNat := Nat.pos_of_ne_zero (fun e => cz (c0.1 e))
    have ha : (c + 1).toNat = c.toNat + 1 := add1 (by omega)
    have hs : (c - 1).toNat = c.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
    generalize hC : (if (bget t i == 9) = true then c + 1 else if (bget t i == 6) = true then c + 1 else if
      (bget t i == 13) = true then c - 1 else if (bget t i == 7) = true then c - 1 else c) = C at h
    have eC : (if bget t i = 9 ∨ bget t i = 6 then c.toNat + 1 else if bget t i = 13 ∨ bget t i = 7 then c.toNat - 1
        else c.toNat) = C.toNat := by
      subst hC
      by_cases k9 : bget t i = 9
      · simp [k9, ha]
      by_cases k6 : bget t i = 6
      · simp [k6, ha]
      by_cases k13 : bget t i = 13
      · simp [k13, hs]
      by_cases k7 : bget t i = 7
      · simp [k7, hs]
      · simp [k9, k6, k13, k7]
    rw [eC]
    refine t131_sound n f t _ C ht a2 (by omega) ?_ h
    rw [← eC]; repeat' split
    all_goals omega

/-! ### the emitted words (t118-t121, t129) -/

theorem t118_eq (t : Buf) (i j p q : UInt64) (o : Buf) (ht : t.length < 16777216) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ t.length)
    (hpq : p.toNat ≤ q.toNat) (hq : q.toNat ≤ t.length) :
    t118 t i j p q o = o ++ bndr (slice t i.toNat j.toNat) (slice t p.toNat q.toNat) := by
  unfold t118 bndr
  rw [t6_eq _ t _ _ _ ht hj hij (by omega), t6_eq _ t _ _ _ ht hq hpq (by omega)]
  simp [bpush]

theorem t119_eq (t : Buf) (p : UInt64) (o : Buf) (ht : t.length < 16777216) (hp : p.toNat ≤ t.length) :
    t119 t p o = o ++ res (t.drop p.toNat) := by
  obtain ⟨a1, a2, -, a4⟩ := t113_sound 16777216 t p ht hp (by omega)
  unfold t119 res
  rw [t6_eq _ t _ _ _ ht a2 a1 (by omega), a4]
  simp [bpush]

theorem t129_H2 (o : Buf) : t129 8995 o = o ++ H2 := by
  simp (config := {decide := true}) [t129, t120, bpush, H2]
theorem t129_H3 (o : Buf) : t129 2302755 o = o ++ H3 := by
  simp (config := {decide := true}) [t129, t120, bpush, H3]
theorem t129_MATCH (o : Buf) : t129 448345170285 o = o ++ MATCH := by
  simp (config := {decide := true}) [t129, t120, bpush, MATCH]
theorem t129_WITH (o : Buf) : t129 1752459639 o = o ++ WITH := by
  simp (config := {decide := true}) [t129, t120, bpush, WITH]

theorem t121_sound (t : Buf) (p : UInt64) (o : Buf) (ht : t.length < 16777216) (h0 : 0 < p.toNat) (hp : p.toNat ≤ t.length)
    (h : (t121 t p o).1 ≠ 0) : ∃ w, eqns (t.drop p.toNat) = some w ∧ (t121 t p o).2 = o ++ w := by
  unfold t121 at h ⊢
  simp only [] at h ⊢
  generalize hq : t114 16777216 t p = q at *
  by_cases q0 : q = 0
  · rw [ite_eq_left (bT q0)] at h; exact absurd rfl h
  rw [ite_eq_right (bN q0)] at h ⊢
  obtain ⟨a1, a2, a3⟩ := t114_some 16777216 t p ht hp (by rw [hq]; exact q0)
  rw [hq] at a1 a2 a3
  have q1 := add1 (p := q) (by omega)
  generalize ha : t114 16777216 t (q + 1) = a at *
  unfold eqns
  rw [a3, Option.bind_some]
  simp only []
  by_cases a0 : a = 0
  · subst a0
    have n1 := t114_none 16777216 t (q + 1) ht (by omega) (by omega) (by omega) ha
    rw [q1] at n1
    simp only [beq_self_eq_true, ite_true, ha] at h ⊢
    rw [n1]
    refine ⟨_, rfl, ?_⟩
    rw [t129_WITH, t129_H2, t129_MATCH, t119_eq t _ _ ht (by omega), t129_H2, t6_eq _ t _ _ _ ht (by omega) a1 (by omega), q1]
    simp [bpush, bndr]
  · obtain ⟨b1, b2, b3⟩ := t114_some 16777216 t (q + 1) ht (by omega) (by rw [ha]; exact a0)
    rw [ha] at b1 b2 b3
    rw [q1] at b1 b3
    have a1' := add1 (p := a) (by omega)
    simp only [bF a0, Bool.false_eq_true, ite_false] at h ⊢
    by_cases c0 : t114 16777216 t (a + 1) = 0
    · have n1 := t114_none 16777216 t (a + 1) ht (by omega) (by omega) (by omega) c0
      rw [a1'] at n1
      rw [ite_eq_left (bT c0), b3]
      simp only [n1, ite_true]
      refine ⟨_, rfl, ?_⟩
      rw [t129_WITH, t129_H3, t129_H2, t129_MATCH, t119_eq t _ _ ht (by omega), t129_H3, t129_H2,
        t6_eq _ t _ _ _ ht (by omega) a1 (by omega), t6_eq _ t _ _ _ ht (by omega) (by omega) (by omega), q1, a1']
      simp [bpush, bndr]
    · rw [ite_eq_right (bN c0)] at h; exact absurd rfl h

/-! ### a typed group (t130) -/

theorem t130_sound (t : Buf) (p q u : UInt64) (ht : t.length < 16777216) (hpq : p.toNat ≤ q.toNat) (hq : q.toNat < t.length)
    (hu : u.toNat ≤ t.length) (h : t130 t p q u ≠ 0) :
    u ≠ 0 ∧ u.toNat < (t130 t p q u).toNat ∧ (t130 t p q u).toNat ≤ t.length ∧
      (slice t p.toNat q.toNat ++ [7]).isPrefixOf (t.drop u.toNat) = true ∧
      (t.drop u.toNat).drop ((slice t p.toNat q.toNat).length + 1) = t.drop (t130 t p q u).toNat := by
  unfold t130 at h ⊢
  by_cases u0 : u = 0
  · rw [ite_eq_left (bT u0)] at h; exact absurd rfl h
  rw [ite_eq_right (bN u0)] at h ⊢
  by_cases h17 : t17 16777216 t p q u = 1
  case neg => rw [ite_eq_right (bN h17)] at h; exact absurd rfl h
  rw [ite_eq_left (bT h17)] at h ⊢
  obtain ⟨c1, c2⟩ := t17_eq 16777216 t p q u ht hpq (by omega) hu h17
  have hs : (q - p).toNat = q.toNat - p.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hpq)
  have hv : (u + (q - p)).toNat = u.toNat + (q.toNat - p.toNat) := by rw [addU (by omega) (by omega), hs]
  by_cases h7 : bget t (u + (q - p)) = 7
  case neg => rw [ite_eq_right (bN h7)] at h; exact absurd rfl h
  rw [ite_eq_left (bT h7)] at h ⊢
  have hlt := bget_pos h7 (by decide)
  have hw := add1 (p := u + (q - p)) (by omega)
  have hl := slice_len (t := t) hpq (by omega)
  refine ⟨u0, by omega, by omega, ?_, ?_⟩
  · have e1 := slice_app (t := t) (i := u.toNat) (e := u.toNat + (q.toNat - p.toNat)) (by omega)
    rw [e1, ← c2, ← hv, drop_bget h7 (by decide), List.isPrefixOf_iff_prefix]
    exact ⟨t.drop ((u + (q - p)).toNat + 1), by simp⟩
  · rw [List.drop_drop, hl, hw, hv]; congr 1

/-! ### the names of a pattern (t122, t124, t125) -/

/-- equal words: C's comparison `t17` succeeds -/
theorem t17_one : ∀ (n : Nat) (t : Buf) (a e b : UInt64), t.length < 16777216 → a.toNat ≤ e.toNat → e.toNat ≤ t.length →
    e.toNat - a.toNat < n → b.toNat + (e.toNat - a.toNat) ≤ t.length →
    slice t a.toNat e.toNat = slice t b.toNat (b.toNat + (e.toNat - a.toNat)) → t17 n t a e b = 1
  | 0, _, _, _, _, _, _, _, h, _, _ => by omega
  | n + 1, t, a, e, b, ht, hae, he, hn, hb, h => by
    simp only [t17]
    by_cases hlt : a < e
    case neg => rw [ite_eq_right hlt]
    have hl : a.toNat < e.toNat := UInt64.lt_iff_toNat_lt.1 hlt
    have hbl : b < bsize t := (lt_bsize ht).2 (by omega)
    rw [slice_cons (i := a.toNat) hl he, slice_cons (i := b.toNat) (by omega) hb] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [← BufL.bget_eq_getD, ← BufL.bget_eq_getD] at h1
    have ha1 : (a + 1).toNat = a.toNat + 1 := add1 (by omega)
    have hb1 : (b + 1).toNat = b.toNat + 1 := add1 (by omega)
    rw [ite_eq_left hlt, ite_eq_left hbl, ite_eq_left (bT h1)]
    exact t17_one n t (a + 1) e (b + 1) ht (by omega) he (by omega) (by omega) (by
      rw [ha1, hb1, h2]; congr 1; omega)

theorem t122_sound : ∀ (n f : Nat) (t : Buf) (i e j : UInt64), t.length < 16777216 → i.toNat < e.toNat → e.toNat ≤ t.length →
    j.toNat ≤ t.length → t.length - j.toNat < f → t122 n t i e j ≠ 1 → dup f (t.drop j.toNat) (slice t i.toNat e.toNat) = false
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [t122] at h
  | n + 1, f, t, i, e, j, ht, hie, he, hj, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t122] at h
    by_cases hlt : j < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h
    have c1 : t0 t j ≠ 0 := by intro c; rw [ite_eq_left (bT c)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h
    have a := at_tok t j ht hl c1
    have a1 := a.lt
    have a2 := a.le
    simp only [dup, a.sp, a.one 19 (by decide) (by decide), a.one 9 (by decide) (by decide)]
    by_cases h19 : bget t j = 19
    · simp [h19]
    by_cases h9 : bget t j = 9
    · simp [h9]
    rw [ite_eq_right (bN h19), ite_eq_right (bN h9)] at h
    simp only [h19, h9, or_self, ite_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases h17 : t17 16777216 t i e j = 1
    · rw [ite_eq_left (bT h17)] at h; exact absurd rfl h
    rw [ite_eq_right (bN h17)] at h
    refine ⟨fun e' => h17 ?_, t122_sound n f t i e _ ht hie he a2 (by omega) h⟩
    have hlen := congrArg List.length e'
    rw [slice_len (by omega) a2, slice_len (by omega) he] at hlen
    exact t17_one _ t i e j ht (by omega) he (by omega) (by omega) (by
      rw [← e']; congr 1; omega)

/-- the bytes `bs` of an identifier, folded into a word -/
theorem t124_eq : ∀ (bs : List UInt64) (n : Nat) (t : Buf) (i a : UInt64) (r : List UInt64), t.length < 16777216 →
    t.drop i.toNat = bs.flatMap (fun b => [1, b]) ++ 0 :: r → bs.length < n →
    t124 n t i a = bs.foldl (fun a b => a * 256 + b) a
  | [], n + 1, t, i, a, r, ht, h, _ => by
    have hl : i.toNat < t.length := by
      cases Nat.lt_or_ge i.toNat t.length with
      | inl h' => exact h'
      | inr h' => rw [List.drop_eq_nil_of_le h'] at h; simp at h
    rw [head_bget t i hl] at h
    have := (List.cons.inj h).1
    simp only [t124, this, List.foldl_nil]; rfl
  | b :: bs, n + 1, t, i, a, r, ht, h, hn => by
    have hlen := congrArg List.length h
    simp at hlen
    have hl : i.toNat + 2 < t.length := by omega
    have h1 := add1 (p := i) (by omega)
    have h2 := add2 (p := i) (by omega)
    rw [head_bget t i (by omega), ← h1, head_bget t (i + 1) (by omega), h1] at h
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    have := t124_eq bs n t (i + 2) (a * 256 + b) r ht (by rw [h2]; exact e3) (by simp at hn; omega)
    simp only [t124, e1, beq_self_eq_true, ite_true, e2, this, List.foldl_cons]

/-- the constructor names, as bytes, and their `t125` values -/
theorem ctors_tab : ∀ a ∈ ctors, ∃ bs : List UInt64, bs.length < 9 ∧ a = 14 :: bs.flatMap (fun b => [1, b]) ++ [0] ∧
    bs.foldl (fun a b => a * 256 + b) 0 ∈ ([1852796517, 1936682341, 1953658213, 439721161573, 115944058942821,
      29681618674021221] : List UInt64) := by
  intro a ha
  simp only [ctors, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[110, 111, 110, 101], by decide, by decide, by decide⟩
  · exact ⟨[115, 111, 109, 101], by decide, by decide, by decide⟩
  · exact ⟨[116, 114, 117, 101], by decide, by decide, by decide⟩
  · exact ⟨[102, 97, 108, 115, 101], by decide, by decide, by decide⟩
  · exact ⟨[105, 115, 84, 114, 117, 101], by decide, by decide, by decide⟩
  · exact ⟨[105, 115, 70, 97, 108, 115, 101], by decide, by decide, by decide⟩

theorem t125_sound (t : Buf) (i : UInt64) (A r : List UInt64) (ht : t.length < 16777216) (hi : i.toNat < t.length)
    (h : t.drop i.toNat = A ++ r) (hc : t125 t i ≠ 1) : A ∉ ctors := by
  intro ha
  obtain ⟨bs, b1, rfl, b3⟩ := ctors_tab A ha
  have h1 := add1 (p := i) (by omega)
  rw [head_bget t i hi] at h
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq] at h
  have := t124_eq bs 9 t (i + 1) 0 r ht (by rw [h1]; exact h.2) b1
  apply hc
  unfold t125
  simp only [this]
  generalize bs.foldl (fun a b => a * 256 + b) 0 = v at b3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b3
  rcases b3 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem At.headD {t : Buf} {i : UInt64} {A : List UInt64} (h : At t i A) : A.headD 0 = bget t i := by
  rw [List.headD_eq_head?_getD, h.hd]; rfl

/-! ### the scan (t123) -/

/-- C's test for the words 71 to 73 -/
theorem lt73 (k : UInt64) : (k - 71 < 3) = (70 < k ∧ k < 74) := by
  apply propext
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]
  have := k.toNat_lt; omega

theorem t123_sound : ∀ (n f : Nat) (t : Buf) (i z q : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → (z = 0 ∨ z = 1 ∨ z = 2) → t123 n t i z q ≠ 0 →
    chk f (t.drop i.toNat) z.toNat q.toNat = (t123 n t i z q).toNat
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [t123] at h
  | n + 1, f, t, i, z, q, ht, hi, hf, hz, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t123] at h ⊢
    by_cases hlt : i < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [ite_eq_right hlt, List.drop_eq_nil_of_le (by omega)]; rfl
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro c; rw [ite_eq_left (bT c)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    have a2 := a.le
    have hz2 : z.toNat = 2 ↔ z = 2 := by rw [← UInt64.toNat_inj]; rfl
    have hz1 : z.toNat = 1 ↔ z = 1 := by rw [← UInt64.toNat_inj]; rfl
    rw [t4_eq t i _ ht a1 a2] at h ⊢
    -- the test of a name in a pattern
    generalize hg : (if (bget t i == 14) = true then (if (z == 2) = true then
        (if ((if slice t i.toNat (t0 t i).toNat = WILD then (1 : UInt64) else 0) == 1) = true then (0 : UInt64)
          else if (t125 t i == 1) = true then 1 else t122 16777216 t i (t0 t i) (t0 t i)) else 0) else 0) = g at h ⊢
    have g1 : g ≠ 1 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
    rw [ite_eq_right (bN g1)] at h ⊢
    have ng : ¬ (z.toNat = 2 ∧ (slice t i.toNat (t0 t i).toNat).head? = some 14 ∧ slice t i.toNat (t0 t i).toNat ≠ WILD ∧
        (slice t i.toNat (t0 t i).toNat ∈ ctors ∨ dup f (t.drop (t0 t i).toNat) (slice t i.toNat (t0 t i).toNat) = true)) := by
      rintro ⟨e1, e2, e3, e4⟩
      rw [ite_eq_left (bT (a.hd14.1 e2)), ite_eq_left (bT (hz2.1 e1)), ite_eq_right e3,
        ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at hg
      by_cases h5 : t125 t i = 1
      · rw [ite_eq_left (bT h5)] at hg; exact g1 hg.symm
      rw [ite_eq_right (bN h5)] at hg
      rcases e4 with e4 | e4
      · exact t125_sound t i _ _ ht hl (slice_app (Nat.le_of_lt a1)) h5 e4
      · rw [t122_sound _ f t i _ _ ht a1 a2 a2 (by omega) (by rw [hg]; exact g1)] at e4; cases e4
    generalize hZ : (if (bget t i == 18) = true then (2 : UInt64) else if (bget t i == 2) = true then 1
      else if (bget t i == 19) = true then 0 else if (bget t i == 9) = true then 0 else if (z == 2) = true then 2
      else if (bget t i == 6) = true then (if (z == 1) = true then 2 else 0) else 0) = Z at h ⊢
    simp only [lt73] at h ⊢
    generalize hQ : (if 70 < bget t i ∧ bget t i < 74 then (2 : UInt64) else if (bget t i == 8) = true then
      (if (t115 t (t0 t i) == 1) = true then 2 else q) else q) = Q at h ⊢
    have IH := t123_sound n f t (t0 t i) Z Q ht a2 (by omega) (by
      subst hZ; repeat' split
      all_goals simp) h
    have sp' := a.sp
    rw [head_bget t i hl] at sp' ⊢
    simp only [chk, sp']
    rw [ite_eq_right ng, ← IH]
    simp only [a.one 18 (by decide) (by decide), a.one 2 (by decide) (by decide), a.one 6 (by decide) (by decide),
      a.one 19 (by decide) (by decide), a.one 9 (by decide) (by decide), a.one 8 (by decide) (by decide), a.headD, hz1, hz2]
    congr 1
    · subst hZ
      by_cases k18 : bget t i = 18
      · simp [k18]
      by_cases k2 : bget t i = 2
      · simp [k2]
      by_cases k19 : bget t i = 19
      · simp [k19]
      by_cases k9 : bget t i = 9
      · simp [k9]
      by_cases z2 : z = 2
      · simp (config := {decide := true}) [k18, k2, k19, k9, z2]
      by_cases k6 : bget t i = 6
      · by_cases z1 : z = 1 <;> simp (config := {decide := true}) [k6, z1, z2]
      · simp [k18, k2, k19, k9, k6, z2]
    · subst hQ
      rw [t115_eq t _ ht a2]
      by_cases k70 : 70 < bget t i ∧ bget t i < 74
      · simp [k70]
      by_cases k8 : bget t i = 8
      · cases hK : hdK (t.drop (t0 t i).toNat) <;> simp (config := {decide := true}) [k8]
      · simp [k70, k8]

/-! ### the rewrite (t126) -/

/-- the words from `p` on that the mode reads: none while copying -/
def tyAt (t : Buf) (m p : UInt64) : List UInt64 := if m = 0 then [] else t.drop p.toNat
/-- the words after the typed group, if a name has been read -/
def grAt (t : Buf) (e : UInt64) : List UInt64 := if e = 0 then [] else t.drop e.toNat

theorem arrow_if (k : UInt64) {α : Type} (x y : α) :
    (if ((if (k == 71) = true then (19 : UInt64) else k) == 19) = true then x else y) = if k = 19 ∨ k = 71 then x else y := by
  by_cases k71 : k = 71 <;> by_cases k19 : k = 19 <;> simp_all

theorem t126_sound : ∀ (n f : Nat) (t : Buf) (i m p e : UInt64) (o : Buf), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → (m = 0 ∨ (0 < p.toNat ∧ p.toNat ≤ t.length)) → m.toNat ≤ 4 →
    (e = 0 ∨ (i.toNat < e.toNat ∧ e.toNat ≤ t.length)) → t126 n t i m p e o ≠ [] →
    ∃ out, fn f m.toNat (t.drop i.toNat) (tyAt t m p) (grAt t e) = some out ∧ t126 n t i m p e o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [t126, bnew] at h
  | n + 1, f, t, i, m, p, e, o, ht, hi, hf, hp, hm, he, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t126] at h ⊢
    have hmn : ∀ k : UInt64, m.toNat = k.toNat ↔ m = k := fun k => UInt64.toNat_inj
    have hm0 : m.toNat = 0 ↔ m = 0 := hmn 0
    have hm2 : m.toNat = 2 ↔ m = 2 := hmn 2
    have hm3 : m.toNat = 3 ↔ m = 3 := hmn 3
    have hm4 : m.toNat = 4 ↔ m = 4 := hmn 4
    have nb : ¬ (bnew : Buf) ≠ [] := fun c => c rfl
    by_cases hlt : i < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [ite_eq_right hlt] at h ⊢
      by_cases m0 : m = 0
      · rw [ite_eq_left (bT m0)]
        exact ⟨[], by rw [List.drop_eq_nil_of_le (by omega)]; simp [fn, m0], by simp⟩
      · rw [ite_eq_right (bN m0)] at h; exact absurd h nb
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro c; rw [ite_eq_left (bT c)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    have a2 := a.le
    have sp' := a.sp
    rw [head_bget t i hl] at sp' ⊢
    simp only [fn, sp', Option.bind_some, hm0, hm2, hm3, hm4, a.headD, a.hd14, a.one 18 (by decide) (by decide),
      a.one 6 (by decide) (by decide), a.one 19 (by decide) (by decide), a.one 8 (by decide) (by decide),
      a.one 71 (by decide) (by decide)]
    generalize hj : t0 t i = j at *
    have j1 : ∀ _ : j.toNat < t.length, (j + 1).toNat = j.toNat + 1 := fun _ => add1 (by omega)
    -- copying
    by_cases m0 : m = 0
    · subst m0
      simp only [beq_self_eq_true, ite_true] at h ⊢
      simp only [lt73] at h ⊢
      by_cases k70 : 70 < bget t i ∧ bget t i < 74
      · rw [ite_eq_left k70] at h; exact absurd h nb
      rw [ite_eq_right k70] at h ⊢
      rw [ite_eq_right k70]
      rw [t115_eq t j ht a2] at h ⊢
      by_cases k8 : bget t i = 8 ∧ hdK (t.drop j.toNat) = true
      · rw [ite_eq_left k8]
        simp only [k8.1, k8.2, beq_self_eq_true, ite_true] at h ⊢
        obtain ⟨b1, b2, b3, -⟩ := t113_sound 16777216 t j ht a2 (by omega)
        rw [b3]
        generalize t113 16777216 t j = s at *
        by_cases hs : s.toNat < t.length
        case neg =>
          exfalso
          have : aft (t.drop j.toNat) = [] := by rw [b3, List.drop_eq_nil_of_le (by omega)]
          have h2 := k8.2
          unfold hdK at h2; rw [this] at h2; cases h2
        rw [head_bget t s hs]
        by_cases h9 : bget t s = 9
        · simp only [h9, beq_self_eq_true, ite_true, List.head?_cons] at h ⊢
          have h2 : (s + 2).toNat = s.toNat + 2 := add2 (by omega)
          have hs1 : s.toNat + 1 < t.length := by
            have h3 := k8.2
            unfold hdK at h3
            rw [b3, head_bget t s hs, h9] at h3
            cases Nat.lt_or_ge (s.toNat + 1) t.length with
            | inl h' => exact h'
            | inr h' => rw [List.drop_eq_nil_of_le h'] at h3; cases h3
          obtain ⟨out, g1, g2⟩ := t126_sound n f t (s + 2) 1 j 0 o ht (by omega) (by omega) (.inr ⟨by omega, a2⟩) (by decide) (.inl rfl) h
          refine ⟨out, ?_, g2⟩
          rw [h2] at g1
          simp only [List.drop_succ_cons, List.drop_drop]
          exact g1
        · have : ¬ some (bget t s) = some 9 := by simpa using h9
          simp only [bF h9, Bool.false_eq_true, ite_false, List.head?_cons, this] at h ⊢
          obtain ⟨out, g1, g2⟩ := t126_sound n f t s 1 j 0 o ht (by omega) (by omega) (.inr ⟨by omega, a2⟩) (by decide) (.inl rfl) h
          exact ⟨out, by rw [← head_bget t s hs]; exact g1, g2⟩
      · rw [ite_eq_right k8]
        have : ¬ ((if (bget t i == 8) = true then (if hdK (t.drop j.toNat) = true then (1 : UInt64) else 0) else 0) == 1) = true := by
          by_cases k : bget t i = 8
          · have : ¬ hdK (t.drop j.toNat) = true := fun c => k8 ⟨k, c⟩
            simp (config := {decide := true}) [k, this]
          · simp (config := {decide := true}) [k]
        rw [ite_eq_right this] at h ⊢
        obtain ⟨out, g1, g2⟩ := t126_sound n f t j 0 0 0 _ ht a2 (by omega) (.inl rfl) (by decide) (.inl rfl) h
        refine ⟨slice t i.toNat j.toNat ++ out, ?_, ?_⟩
        · simp only [tyAt, grAt, ite_true, UInt64.toNat_zero] at g1; rw [g1]; rfl
        · rw [g2, t6_eq _ t _ _ _ ht a2 (by omega) (by omega)]; simp
    obtain ⟨p0, p1⟩ : 0 < p.toNat ∧ p.toNat ≤ t.length := by
      rcases hp with c | c
      · exact absurd c m0
      · exact c
    have hty : tyAt t m p = t.drop p.toNat := by unfold tyAt; rw [ite_eq_right m0]
    simp only [bF m0, m0, Bool.false_eq_true, ite_false, hty] at h ⊢
    -- a name
    by_cases k14 : bget t i = 14
    · simp only [k14, beq_self_eq_true, ite_true] at h ⊢
      generalize hq : t114 16777216 t p = q at *
      by_cases q0 : q = 0
      · rw [ite_eq_left (bT q0)] at h; exact absurd h nb
      rw [ite_eq_right (bN q0)] at h ⊢
      obtain ⟨b1, b2, b3⟩ := t114_some 16777216 t p ht p1 (by rw [hq]; exact q0)
      rw [hq] at b1 b2 b3
      have q1 : (q + 1).toNat = q.toNat + 1 := add1 (by omega)
      rw [b3, Option.bind_some]
      simp only []
      have em := t118_eq t i j p q o ht (by omega) a2 b1 (by omega)
      by_cases m3 : m = 3
      · subst m3
        simp only [beq_self_eq_true, ite_true] at h ⊢
        by_cases hc : t130 t p q (t116 16777216 t j) = 0
        · rw [ite_eq_left (bT hc)] at h; exact absurd h nb
        rw [ite_eq_right (bN hc)] at h ⊢
        have hu : (t116 16777216 t j).toNat ≤ t.length ∧ (t116 16777216 t j ≠ 0) := by
          by_cases u0 : t116 16777216 t j = 0
          · rw [u0] at hc; unfold t130 at hc; exact absurd rfl hc
          · exact ⟨(t116_sound 16777216 f t j ht a2 (by omega) u0).2.1, u0⟩
        obtain ⟨u1, u2, u3⟩ := t116_sound 16777216 f t j ht a2 (by omega) hu.2
        obtain ⟨v1, v2, v3, v4, v5⟩ := t130_sound t p q _ ht b1 b2 hu.1 hc
        generalize t130 t p q (t116 16777216 t j) = c at *
        obtain ⟨out, g1, g2⟩ := t126_sound n f t j 3 (q + 1) c _ ht a2 (by omega) (.inr ⟨by omega, by omega⟩) (by decide)
          (.inr ⟨by omega, v3⟩) h
        rw [u3, Option.bind_some, ite_eq_left v4, v5]
        refine ⟨_, by
          simp only [tyAt, grAt, show ¬ ((3 : UInt64) = 0) by decide, hc, ite_false, q1, show (3 : UInt64).toNat = 3 from rfl] at g1
          rw [g1]; rfl, ?_⟩
        rw [g2, em]; simp
      simp only [bF m3, m3, Bool.false_eq_true, ite_false] at h ⊢
      by_cases m4 : m = 4
      · subst m4
        simp only [beq_self_eq_true, ite_true] at h ⊢
        by_cases hjl : j.toNat < t.length
        case neg =>
          rw [bget_end (p := j) (by omega)] at h
          simp (config := {decide := true}) at h
        rw [head_bget t j hjl]
        by_cases v15 : bget t j = 15
        · have hj1 := j1 hjl
          have c0 : ¬ (j + 1 == 0) = true := by
            simp only [beq_iff_eq]; intro c; rw [c] at hj1; simp at hj1
          simp only [v15, beq_self_eq_true, ite_true] at h ⊢
          rw [ite_eq_right c0] at h ⊢
          obtain ⟨out, g1, g2⟩ := t126_sound n f t (j + 1) 4 (q + 1) 0 _ ht (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
            (by decide) (.inl rfl) h
          refine ⟨_, by
            simp only [tyAt, grAt, show ¬ ((4 : UInt64) = 0) by decide, ite_false, ite_true, q1, hj1,
              show (4 : UInt64).toNat = 4 from rfl] at g1
            rw [g1]; rfl, ?_⟩
          rw [g2, em]; simp
        · simp only [bF v15, Bool.false_eq_true, ite_false] at h ⊢
          by_cases v19 : bget t j = 19
          · have c0 : ¬ (j == 0) = true := by
              simp only [beq_iff_eq]; intro c; rw [c] at a1; simp at a1
            simp only [v19, beq_self_eq_true, ite_true] at h ⊢
            rw [ite_eq_right c0] at h ⊢
            obtain ⟨out, g1, g2⟩ := t126_sound n f t j 2 (q + 1) 0 _ ht (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
              (by decide) (.inl rfl) h
            rw [head_bget t j hjl, v19] at g1
            refine ⟨_, by
              simp only [tyAt, grAt, show ¬ ((2 : UInt64) = 0) by decide, ite_false, ite_true, q1,
                show (2 : UInt64).toNat = 2 from rfl] at g1
              rw [g1]; rfl, ?_⟩
            rw [g2, em]; simp
          · simp only [bF v19, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at h
            exact absurd h nb
      · have c0 : ¬ (j == 0) = true := by
          simp only [beq_iff_eq]; intro c; rw [c] at a1; simp at a1
        simp only [bF m4, m4, Bool.false_eq_true, ite_false] at h ⊢
        rw [ite_eq_right c0] at h ⊢
        obtain ⟨out, g1, g2⟩ := t126_sound n f t j 2 (q + 1) 0 _ ht (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
          (by decide) (.inl rfl) h
        refine ⟨_, by
          simp only [tyAt, grAt, show ¬ ((2 : UInt64) = 0) by decide, ite_false, ite_true, q1,
            show (2 : UInt64).toNat = 2 from rfl] at g1
          rw [g1]; rfl, ?_⟩
        rw [g2, em]; simp
    simp only [bF k14, k14, Bool.false_eq_true, ite_false] at h ⊢
    -- the `:` of a typed group
    by_cases m3 : m = 3
    · subst m3
      simp only [beq_self_eq_true, ite_true] at h ⊢
      by_cases k8 : bget t i = 8
      case neg => rw [ite_eq_right (bN k8)] at h; exact absurd h nb
      rw [ite_eq_left (bT k8)] at h ⊢
      by_cases e0 : e = 0
      · rw [ite_eq_left (bT e0)] at h; exact absurd h nb
      rw [ite_eq_right (bN e0)] at h ⊢
      obtain ⟨e1, e2⟩ : i.toNat < e.toNat ∧ e.toNat ≤ t.length := by
        rcases he with c | c
        · exact absurd c e0
        · exact c
      obtain ⟨out, g1, g2⟩ := t126_sound n f t e 2 p 0 o ht e2 (by omega) (.inr ⟨p0, p1⟩) (by decide) (.inl rfl) h
      have hge : grAt t e = t.drop e.toNat := by unfold grAt; rw [ite_eq_right e0]
      have hne : t.drop e.toNat ≠ [] := by
        intro c
        have : e.toNat = t.length := by
          have := congrArg List.length c; simp at this; omega
        obtain ⟨n, rfl⟩ | rfl : (∃ n', n = n' + 1) ∨ n = 0 := by cases n with
          | zero => exact .inr rfl
          | succ n => exact .inl ⟨n, rfl⟩
        · simp only [t126] at h
          rw [ite_eq_right ((not_congr (lt_bsize ht)).2 (by omega))] at h
          exact absurd h (by simp (config := {decide := true}) [bnew])
        · exact absurd h (by simp [t126, bnew])
      rw [hge, ite_eq_left ⟨k8, hne⟩]
      exact ⟨out, g1, g2⟩
    simp only [bF m3, m3, Bool.false_eq_true, ite_false] at h ⊢
    by_cases m4 : m = 4
    · rw [ite_eq_left (bT m4)] at h; exact absurd h nb
    simp only [bF m4, m4, Bool.false_eq_true, ite_false] at h ⊢
    -- `(`
    by_cases k6 : bget t i = 6
    · simp only [k6, beq_self_eq_true, ite_true] at h ⊢
      exact t126_sound n f t j 3 p 0 o ht a2 (by omega) (.inr ⟨p0, p1⟩) (by decide) (.inl rfl) h
    simp only [bF k6, k6, Bool.false_eq_true, ite_false] at h ⊢
    by_cases m2 : m = 2
    · subst m2
      simp only [beq_self_eq_true, ite_true] at h ⊢
      simp only [arrow_if] at h ⊢
      by_cases k : bget t i = 19 ∨ bget t i = 71
      case neg => rw [ite_eq_right k] at h; exact absurd h nb
      simp only [k, ite_true] at h ⊢
      have hhd : (t.drop j.toNat).headD 0 = bget t j := by
        by_cases hjl : j.toNat < t.length
        · rw [head_bget t j hjl]; rfl
        · rw [bget_end (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
      rw [hhd]
      simp only [funK] at h ⊢
      by_cases v : isFun (bget t j) = true
      · rw [ite_eq_left v] at h ⊢
        rw [ite_eq_left v]
        have hjl : j.toNat < t.length := bget_pos rfl (by intro c; rw [c] at v; exact absurd v (by decide))
        have hj1 := j1 hjl
        obtain ⟨out, g1, g2⟩ := t126_sound n f t (j + 1) 1 p 0 o ht (by omega) (by omega) (.inr ⟨p0, p1⟩) (by decide) (.inl rfl) h
        refine ⟨out, ?_, g2⟩
        rw [head_bget t j hjl, List.tail_cons, ← hj1]; exact g1
      · rw [ite_eq_right v] at h ⊢
        rw [ite_eq_right v]
        by_cases hq : t114 16777216 t p = 0
        case neg => rw [ite_eq_right (bN hq)] at h; exact absurd h nb
        rw [ite_eq_left (bT hq)] at h ⊢
        rw [ite_eq_left (t114_none 16777216 t p ht p0 p1 (by omega) hq)]
        obtain ⟨out, g1, g2⟩ := t126_sound n f t j 0 0 0 _ ht a2 (by omega) (.inl rfl) (by decide) (.inl rfl) h
        refine ⟨_, by
          simp only [tyAt, grAt, ite_true, UInt64.toNat_zero] at g1
          rw [g1]; rfl, ?_⟩
        rw [g2, t119_eq t p o ht p1]; simp
    simp only [bF m2, m2, Bool.false_eq_true, ite_false] at h ⊢
    -- equations
    by_cases k18 : bget t i = 18
    case neg => rw [ite_eq_right (bN k18)] at h; exact absurd h nb
    rw [ite_eq_left (bT k18)] at h ⊢
    by_cases hfl : t131 16777216 t j 0 = 0
    · rw [ite_eq_left (bT hfl)] at h; exact absurd h nb
    rw [ite_eq_right (bN hfl)] at h ⊢
    rw [ite_eq_left ⟨k18, t131_sound 16777216 f t j 0 ht a2 (by omega) (by simp) hfl⟩, ← t117_eq 16777216 f t j ht a2 (by omega) (by omega)]
    by_cases r1 : (t117 16777216 t j == 1) = true
    · rw [ite_eq_left r1] at h ⊢
      rw [ite_eq_left r1]
      exact t126_sound n f t j 4 p 0 o ht a2 (by omega) (.inr ⟨p0, p1⟩) (by decide) (.inl rfl) h
    · rw [ite_eq_right r1] at h ⊢
      rw [ite_eq_right r1]
      by_cases hc : (t121 t p o).1 = 0
      · rw [ite_eq_left (bT hc)] at h; exact absurd h nb
      rw [ite_eq_right (bN hc)] at h ⊢
      obtain ⟨w, w1, w2⟩ := t121_sound t p o ht p0 p1 hc
      obtain ⟨out, g1, g2⟩ := t126_sound n f t j 0 0 0 _ ht a2 (by omega) (.inl rfl) (by decide) (.inl rfl) h
      rw [w1, Option.bind_some]
      refine ⟨_, by
        simp only [tyAt, grAt, ite_true, UInt64.toNat_zero] at g1
        rw [g1]; rfl, ?_⟩
      rw [g2, w2]; simp

/-! ### sizes, and the stage (t127) -/

theorem tySeg_len : ∀ (l T r : List UInt64), tySeg l = some (T, r) → T.length + r.length + 1 = l.length
  | [], _, _, h => by simp [tySeg] at h
  | k :: l, T, r, h => by
    simp only [tySeg] at h
    split at h
    · cases h; simp
    split at h
    · obtain ⟨⟨T', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; have := tySeg_len l T' _ h1; simp; omega
    · cases h

theorem colon_len : ∀ (f : Nat) (l U : List UInt64), colon f l = some U → U.length + 1 ≤ l.length
  | 0, _, _, h => by simp [colon] at h
  | f + 1, l, U, h => by
    simp only [colon] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have := splitTok_len hs
    have el : l.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    simp only at h
    split at h
    · have := colon_len f r U h; omega
    split at h
    · cases h; omega
    · cases h

theorem res_len (l : List UInt64) : (res l).length ≤ l.length + 2 := by
  have : (l.takeWhile isTy).length ≤ l.length := (List.takeWhile_prefix isTy).length_le
  simp [res]; omega

theorem eqns_len {l w : List UInt64} (h : eqns l = some w) : w.length ≤ l.length + 80 := by
  unfold eqns at h
  obtain ⟨⟨T, t1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  have l1 := tySeg_len _ _ _ h1
  simp only at h
  split at h
  · cases h; have := res_len t1
    simp only [bndr, H2, MATCH, WITH, List.length_append, List.length_cons, List.length_nil]; omega
  · rename_i T' t2 h2
    have l2 := tySeg_len _ _ _ h2
    split at h
    · cases h; have := res_len t2
      simp only [bndr, H2, H3, MATCH, WITH, List.length_append, List.length_cons, List.length_nil]; omega
    · cases h

/-- the words `fn` writes: at most `c` per input word, when the types it reads are shorter than `c` -/
theorem fn_len (c : Nat) : ∀ (f m : Nat) (ts tys e out : List UInt64), ts.length + 90 ≤ c → tys.length + 90 ≤ c →
    e.length + 1 ≤ ts.length ∨ e = [] → fn f m ts tys e = some out → out.length ≤ ts.length * c
  | 0, _, _, _, _, _, _, _, _, h => by simp [fn] at h
  | f + 1, m, [], tys, e, out, _, _, _, h => by
    simp only [fn] at h; split at h
    · cases h; simp
    · cases h
  | f + 1, m, x :: xs, tys, e, out, hts, hty, he, h => by
    simp only [fn] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have ea := splitTok_app hs
    have la := splitTok_len hs
    have el : (x :: xs).length = a.length + r.length := by rw [ea]; simp
    rw [el] at hts he ⊢
    rw [Nat.add_mul]
    have hac : a.length ≤ a.length * c := Nat.le_mul_of_pos_right _ (by omega)
    have hcc : c ≤ a.length * c := Nat.le_mul_of_pos_left _ (by omega)
    -- `k` words written before the rest `r'`
    have step : ∀ (k : Nat) (r' o' : List UInt64), r'.length ≤ r.length → k ≤ a.length * c → o'.length ≤ r'.length * c →
        k + o'.length ≤ a.length * c + r.length * c := by
      intro k r' o' h1 h2 h3
      have := Nat.mul_le_mul_right c h1
      omega
    have hac2 : ∀ k, k ≤ 80 → a.length + k ≤ a.length * c := by
      intro k hk
      obtain ⟨b, hb⟩ : ∃ b, a.length = b + 1 := ⟨a.length - 1, by omega⟩
      rw [hb, Nat.add_mul]
      have : b ≤ b * c := Nat.le_mul_of_pos_right _ (by omega)
      omega
    by_cases m0 : m = 0
    · rw [ite_eq_left m0] at h
      split at h
      · cases h
      split at h
      · have h1 : (aft r).length ≤ r.length := (List.dropWhile_suffix isTy).length_le
        have h2 : (if (aft r).head? = some 9 then (aft r).drop 2 else aft r).length ≤ r.length := by
          split
          · simp; omega
          · exact h1
        have := fn_len c f 1 _ r [] out (by omega) (by omega) (.inr rfl) h
        have := step 0 _ out h2 (by omega) this
        omega
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := step a.length r o' (Nat.le_refl _) hac (fn_len c f 0 r [] [] o' (by omega) (by simp; omega) (.inr rfl) h1)
        simpa using this
    rw [ite_eq_right m0] at h
    split at h
    · obtain ⟨⟨T, tys'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have l1 := tySeg_len _ _ _ h1
      simp only at h
      -- the binder `( a : T )`
      have hb : (bndr a T).length ≤ a.length * c := by
        have e1 : (bndr a T).length = a.length + T.length + 3 := by simp [bndr]; omega
        obtain ⟨b, hb⟩ : ∃ b, a.length = b + 1 := ⟨a.length - 1, by omega⟩
        rw [e1, hb, Nat.add_mul]
        have : b ≤ b * c := Nat.le_mul_of_pos_right _ (by omega)
        omega
      split at h
      · obtain ⟨U, h2, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have lu := colon_len _ _ _ h2
          have := step (bndr a T).length r o' (Nat.le_refl _) hb (fn_len c f 3 r tys' _ o' (by omega) (by omega) (by
            left; simp; omega) h3)
          simpa using this
        · cases h
      split at h
      · split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have k := fn_len c f 4 _ tys' [] o' (by simp at hts; omega) (by omega) (.inr rfl) h3
          have := step (bndr a T).length _ o' (by simp) hb k
          simpa using this
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := step (bndr a T).length _ o' (Nat.le_refl _) hb (fn_len c f 2 _ tys' [] o' (by omega) (by omega) (.inr rfl) h3)
          simpa using this
        · cases h
      · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have := step (bndr a T).length r o' (Nat.le_refl _) hb (fn_len c f 2 r tys' [] o' (by omega) (by omega) (.inr rfl) h3)
        simpa using this
    split at h
    · split at h
      · rename_i hc
        have hel : e.length ≤ r.length := by
          rcases he with he | he
          · have : a.length = 1 := by rw [hc.1]; rfl
            omega
          · exact absurd he hc.2
        have := step 0 e out hel (by omega) (fn_len c f 2 e tys [] out (by omega) hty (.inr rfl) h)
        omega
      · cases h
    split at h
    · cases h
    split at h
    · have := step 0 r out (Nat.le_refl _) (by omega) (fn_len c f 3 r tys [] out (by omega) hty (.inr rfl) h)
      omega
    split at h
    · split at h
      · split at h
        · have hrt : r.tail.length ≤ r.length := by simp
          have := step 0 r.tail out hrt (by omega) (fn_len c f 1 r.tail tys [] out (by omega) hty (.inr rfl) h)
          omega
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := res_len tys
          have := step (res tys).length r o' (Nat.le_refl _) (by omega) (fn_len c f 0 r [] [] o' (by omega) (by simp; omega) (.inr rfl) h3)
          simpa using this
        · cases h
      · cases h
    split at h
    · split at h
      · have := step 0 r out (Nat.le_refl _) (by omega) (fn_len c f 4 r tys [] out (by omega) hty (.inr rfl) h)
        omega
      · obtain ⟨w, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have := eqns_len h2
        have := step w.length r o' (Nat.le_refl _) (by omega) (fn_len c f 0 r [] [] o' (by omega) (by simp; omega) (.inr rfl) h3)
        simpa using this
    · cases h

/-- **the definition-form stage meets its specification**; the output is shorter than 2^24 words -/
theorem t127_sound (t : Buf) (ht : t.length < 16777216) (h : t127 t ≠ []) :
    fnDs t = some (t127 t) ∧ (t127 t).length < 16777216 := by
  unfold t127 at h ⊢
  simp only [] at h ⊢
  have hk := t123_sound 16777216 (t.length + 1) t 0 0 1 ht (by simp) (by simp) (.inl rfl)
  simp only [UInt64.toNat_zero, List.drop_zero, show (1 : UInt64).toNat = 1 from rfl] at hk
  unfold fnDs
  by_cases k0 : t123 16777216 t 0 0 1 = 0
  · rw [ite_eq_left (bT k0)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k0)] at h ⊢
  rw [hk k0]
  have n0 : ¬ (t123 16777216 t 0 0 1).toNat = 0 := fun e => k0 (UInt64.toNat_inj.1 e)
  rw [ite_eq_right n0]
  by_cases k1 : t123 16777216 t 0 0 1 = 1
  · rw [ite_eq_left (bT k1), k1]; exact ⟨rfl, ht⟩
  rw [ite_eq_right (bN k1)] at h ⊢
  rw [ite_eq_right (show ¬ (t123 16777216 t 0 0 1).toNat = 1 from fun e => k1 (UInt64.toNat_inj.1 e))]
  have hne : t126 16777216 t 0 0 0 0 bnew ≠ [] := by
    intro e; rw [e] at h; simp [bsize] at h
  obtain ⟨out, g1, g2⟩ := t126_sound 16777216 (t.length + 1) t 0 0 0 0 bnew ht (by simp) (by simp) (.inl rfl) (by decide)
    (.inl rfl) hne
  simp only [tyAt, grAt, ite_true, UInt64.toNat_zero, List.drop_zero] at g1
  rw [g2] at h ⊢
  simp only [bnew, List.nil_append] at h ⊢
  have hl := fn_len (t.length + 90) _ _ _ _ _ _ (Nat.le_refl _) (by simp) (.inr rfl) g1
  have hl2 : out.length < 2 ^ 60 := by
    have : t.length * (t.length + 90) ≤ 16777216 * (16777216 + 90) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hO : bsize out < 16777216 := by
    cases Decidable.em (bsize out < 16777216) with
    | inl e => exact e
    | inr e => simp only [e, ite_false] at h; exact absurd rfl h
  have hO' : out.length < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt] at hO; simp [bsize] at hO; omega
  simp only [hO, ite_true]
  rw [g1, Option.bind_some, ite_eq_left hO']
  exact ⟨rfl, hO'⟩

end FunSpec

/- Nano/Lexer/CtrSound: the counter stage `C.t152` (Nano/Lexer/Dsg.lean) meets its specification `DsSpec.ctrDs` (`CtrSpec.go`):
`t152_sound : C.t152 t ≠ [] → DsSpec.ctrDs t = some (C.t152 t)`.  Testing/notes/COUNTER.md. -/
import Nano.Lexer.FunSound
import Nano.Lexer.SwapSound
namespace CtrSpec
open C DsSpec FunSpec

/-! ### tokens (t147, t141, t150) -/

theorem t147_some {t : Buf} {i : UInt64} (ht : t.length < 16777216) (h : t147 t i ≠ 0) :
    i.toNat < t.length ∧ t147 t i = t0 t i ∧ At t i (slice t i.toNat (t147 t i).toNat) := by
  unfold t147 at h ⊢
  by_cases hlt : i < bsize t
  · rw [ite_eq_left hlt] at h ⊢
    have hl := (lt_bsize ht).1 hlt
    exact ⟨hl, rfl, at_tok t i ht hl h⟩
  · rw [ite_eq_right hlt] at h; exact absurd rfl h

theorem t147_none {t : Buf} {i : UInt64} (ht : t.length < 16777216) (h : t147 t i = 0) : splitTok (t.drop i.toNat) = none := by
  unfold t147 at h
  by_cases hlt : i < bsize t
  · rw [ite_eq_left hlt] at h; exact t0_none t i ht ((lt_bsize ht).1 hlt) h
  · have := (not_congr (lt_bsize ht)).1 hlt
    rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem t141_eq (t : Buf) (i : UInt64) (ht : t.length < 16777216) : (t141 t i == 1) = plus (t.drop i.toNat) := by
  unfold t141 plus
  dsimp only
  by_cases h : t147 t i = 0
  · rw [t147_none ht h, ite_eq_left (bT h)]; rfl
  obtain ⟨hl, he, a⟩ := t147_some ht h
  have h' := h
  rw [he] at a h' ⊢
  rw [a.sp, ite_eq_right (bN h')]
  dsimp only
  have e14 : (slice t i.toNat (t0 t i).toNat).head? = some (bget t i) := a.hd
  have e10 := head_drop t (t0 t i) 10 (by decide)
  rw [e14]
  by_cases k14 : bget t i = 14
  · rw [ite_eq_left (bT k14), k14]
    by_cases k10 : bget t (t0 t i) = 10
    · rw [ite_eq_left (bT k10), e10.2 k10]; rfl
    · rw [ite_eq_right (bN k10)]
      have : ((t.drop (t0 t i).toNat).head? == some 10) = false := by simpa using fun e => k10 (e10.1 (by simpa using e))
      rw [this]; rfl
  · rw [ite_eq_right (bN k14)]
    have : (some (bget t i) == some (14 : UInt64)) = false := by simpa using k14
    rw [this]; rfl

theorem t150_eq (t : Buf) (i j x y : UInt64) (ht : t.length < 16777216) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ t.length)
    (hxy : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length) :
    t150 t i j x y = 1 ↔ slice t i.toNat j.toNat = slice t x.toNat y.toNat := by
  have s1 : (j - i).toNat = j.toNat - i.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hij)
  have s2 : (y - x).toNat = y.toNat - x.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hxy)
  unfold t150
  by_cases e : j - i = y - x
  · have e' : j.toNat - i.toNat = y.toNat - x.toNat := by rw [← s1, ← s2, e]
    rw [ite_eq_left (bT e)]
    have ey : x.toNat + (j.toNat - i.toNat) = y.toNat := by omega
    constructor
    · intro h; have := (t17_eq _ t i j x ht hij hj (by omega) h).2; rw [ey] at this; exact this
    · intro h; exact t17_one _ t i j x ht hij hj (by omega) (by omega) (by rw [ey]; exact h)
  · rw [ite_eq_right (bN e)]
    refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
    have := congrArg List.length h
    rw [slice_len hij hj, slice_len hxy hy] at this
    exact absurd (UInt64.toNat_inj.1 (by rw [s1, s2, this])) e

/-! ### the scanner (t140) -/

theorem t140_sound (c : UInt64) (c5 : c ≠ 5) (c14 : c ≠ 14) : ∀ (n f : Nat) (t : Buf) (i d : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → d.toNat ≤ i.toNat → t140 n t i c d ≠ 0 →
    i.toNat ≤ (t140 n t i c d).toNat ∧ (t140 n t i c d).toNat ≤ t.length ∧
      upto c f (t.drop i.toNat) d.toNat = some (slice t i.toNat (t140 n t i c d).toNat, t.drop (t140 n t i c d).toNat)
  | 0, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, t, i, d, ht, hi, hf, hd, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t140] at h ⊢
    by_cases hlt : i < bsize t
    case neg =>
      have e : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [ite_eq_right hlt]
      refine ⟨Nat.le_refl _, hi, ?_⟩
      rw [slice_self, e]; simp [upto]
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i ht hl c1
    have hdr0 : t.drop i.toNat = bget t i :: t.drop (i.toNat + 1) := head_bget t i hl
    have sp := a.sp
    by_cases k1 : bget t i = 1
    · rw [ite_eq_left (bT k1)]
      refine ⟨Nat.le_refl _, hi, ?_⟩
      rw [slice_self]
      rw [hdr0] at sp ⊢
      simp only [upto, sp, Option.bind_some, (a.one 1 (by decide) (by decide)).2 k1, true_or, ite_true]
    rw [ite_eq_right (bN k1)] at h ⊢
    have n1 : slice t i.toNat (t0 t i).toNat ≠ [1] := fun e => k1 ((a.one 1 (by decide) (by decide)).1 e)
    by_cases kc : bget t i = c ∧ d = 0
    · obtain ⟨k, rfl⟩ := kc
      rw [ite_eq_left (by rw [ite_eq_left (bT k)]; rfl)]
      refine ⟨Nat.le_refl _, hi, ?_⟩
      rw [slice_self]
      rw [hdr0] at sp ⊢
      simp only [upto, sp, Option.bind_some, (a.one c c5 c14).2 k, UInt64.toNat_zero, and_self, or_true, ite_true]
    have hc : ¬ ((if (bget t i == c) = true then d else 1) == 0) = true := by
      by_cases k : bget t i = c
      · rw [ite_eq_left (bT k)]; exact bN fun e => kc ⟨k, e⟩
      · rw [ite_eq_right (bN k)]; decide
    rw [ite_eq_right hc] at h ⊢
    have nc : ¬ (slice t i.toNat (t0 t i).toNat = [c] ∧ d.toNat = 0) := fun ⟨e, e0⟩ =>
      kc ⟨(a.one c c5 c14).1 e, UInt64.toNat_inj.1 e0⟩
    have a1 := a.lt
    have a2 := a.le
    have ed : (if (bget t i == 6) = true then d + 1 else if (bget t i == 7) = true then (if (d == 0) = true then 0 else d - 1) else d).toNat =
        (if slice t i.toNat (t0 t i).toNat = [6] then d.toNat + 1 else if slice t i.toNat (t0 t i).toNat = [7] then d.toNat - 1 else d.toNat) := by
      simp only [a.one 6 (by decide) (by decide), a.one 7 (by decide) (by decide), beq_iff_eq]
      by_cases k6 : bget t i = 6
      · simp only [k6, ite_true]; exact add1 (by omega)
      simp only [k6, ite_false]
      by_cases k7 : bget t i = 7
      · simp only [k7, ite_true]
        by_cases d0 : d = 0
        · subst d0; rfl
        · have hp : 1 ≤ d.toNat := by
            have : d.toNat ≠ 0 := fun e => d0 (UInt64.toNat_inj.1 e)
            omega
          simp only [d0, ite_false]
          rw [UInt64.toNat_sub_of_le d 1 (UInt64.le_iff_toNat_le.2 hp)]; rfl
      · simp only [k7, ite_false]
    have ed' : (if (bget t i == 6) = true then d + 1 else if (bget t i == 7) = true then (if (d == 0) = true then 0 else d - 1) else d).toNat ≤
        (t0 t i).toNat := by
      rw [ed]; split
      · omega
      split <;> omega
    obtain ⟨b1, b2, b3⟩ := t140_sound c c5 c14 n f t (t0 t i) _ ht a2 (by omega) ed' h
    rw [ed] at b3
    refine ⟨by omega, b2, ?_⟩
    rw [hdr0] at sp ⊢
    simp only [upto, sp, Option.bind_some, n1, nc, or_self, ite_false, b3, Option.map_some]
    rw [slice_split (Nat.le_of_lt a1) b1]

/-! ### the type of a group (t142) -/

theorem t142_sound : ∀ (n : Nat) (t : Buf) (p : UInt64), t.length < 16777216 → p.toNat ≤ t.length → t142 n t p ≠ 0 →
    p.toNat ≤ (t142 n t p).toNat ∧ (t142 n t p).toNat < t.length ∧
      tyT (t.drop p.toNat) = some (slice t p.toNat (t142 n t p).toNat, t.drop ((t142 n t p).toNat + 1))
  | 0, _, _, _, _, h => absurd rfl h
  | n + 1, t, p, ht, hp, h => by
    simp only [t142] at h ⊢
    by_cases hlt : p < bsize t
    case neg => rw [ite_eq_right hlt] at h; exact absurd rfl h
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt, t112_one] at h ⊢
    have h1 := add1 (p := p) (by omega)
    have h6 := head_drop t (p + 1) 6 (by decide)
    have h8 := head_drop t (p + 1) 8 (by decide)
    rw [h1] at h6 h8
    rw [head_bget t p hl]
    have hc : (t153 t p == 1) = true ↔ (bget t p = 7 ∧ ((t.drop (p.toNat + 1)).head? = some 6 ∨ (t.drop (p.toNat + 1)).head? = some 8)) := by
      rw [h6, h8]
      unfold t153
      by_cases k7 : bget t p = 7
      · by_cases k6 : bget t (p + 1) = 6
        · simp [k7, k6]
        · by_cases k8 : bget t (p + 1) = 8
          · simp [k7, k8]
          · simp [k7, k6, k8]
      · simp [k7]
    by_cases hh : bget t p = 7 ∧ ((t.drop (p.toNat + 1)).head? = some 6 ∨ (t.drop (p.toNat + 1)).head? = some 8)
    · rw [ite_eq_left (hc.2 hh)]
      refine ⟨Nat.le_refl _, hl, ?_⟩
      rw [tyT, ite_eq_left hh, slice_self]
    rw [ite_eq_right (fun e => hh (hc.1 e))] at h ⊢
    by_cases hk : isTy (bget t p) = true
    · rw [ite_eq_left hk] at h ⊢
      obtain ⟨a1, a2, a3⟩ := t142_sound n t (p + 1) ht (by omega) h
      rw [h1] at a1 a3
      refine ⟨by omega, a2, ?_⟩
      rw [tyT, ite_eq_right hh, ite_eq_left hk, a3, slice_cons (i := p.toNat) (by omega) (by omega), ← BufL.bget_eq_getD]; rfl
    · rw [ite_eq_right hk] at h; exact absurd rfl h

/-- a name at `p` -/
theorem name14 (t : Buf) (p : UInt64) (ht : t.length < 16777216) (h14 : bget t p = 14) : p.toNat < t.length ∧ (t.drop p.toNat).head? = some 14 ∧
    (t0 t p = 0 ∧ splitTok (t.drop p.toNat) = none ∨ t0 t p ≠ 0 ∧ p.toNat < (t0 t p).toNat ∧ (t0 t p).toNat ≤ t.length ∧
      splitTok (t.drop p.toNat) = some (slice t p.toNat (t0 t p).toNat, t.drop (t0 t p).toNat)) := by
  have hl : p.toNat < t.length := by
    apply Classical.byContradiction; intro h
    rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h14; exact absurd h14 (by decide)
  refine ⟨hl, (head_drop t p 14 (by decide)).2 h14, ?_⟩
  by_cases h0 : t0 t p = 0
  · exact .inl ⟨h0, t0_none t p ht hl h0⟩
  · obtain ⟨a1, a2, a3⟩ := t0_sound t p ht hl h0; exact .inr ⟨h0, a1, a2, a3⟩
theorem drop_hd {l : List UInt64} {i : Nat} {k : UInt64} (h : (l.drop i).head? = some k) : i < l.length ∧ l.drop i = k :: l.drop (i + 1) := by
  have hl : i < l.length := by apply Classical.byContradiction; intro h'; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  refine ⟨hl, ?_⟩
  rw [List.drop_eq_getElem_cons hl] at h ⊢; simp only [List.head?_cons, Option.some.injEq] at h; rw [h]
/-- the start of the type after an `Option` -/
theorem unO_at (t : Buf) (p : UInt64) (ht : t.length < 16777216) (hp : p.toNat ≤ t.length) : ∃ q, q = (if bget t p = 121 then p + 1 else p) ∧ unO (t.drop p.toNat) = t.drop q.toNat ∧ q.toNat ≤ t.length ∧
    ((q = p ∧ (t.drop p.toNat).take 1 ≠ [121]) ∨ (q.toNat = p.toNat + 1 ∧ p ≠ q ∧ t.drop p.toNat = 121 :: t.drop q.toNat)) := by
  by_cases h : bget t p = 121
  · have hd := (head_drop t p 121 (by decide)).2 h
    obtain ⟨hl, D⟩ := drop_hd hd
    have p1 := add1 (p := p) (by omega)
    refine ⟨p + 1, by rw [ite_eq_left h], by unfold unO; rw [ite_eq_left hd, List.tail_drop, p1], by omega, .inr ⟨p1, fun e => by have := congrArg UInt64.toNat e; omega, by rw [p1]; exact D⟩⟩
  · have hd : ¬ (t.drop p.toNat).head? = some 121 := fun e => h ((head_drop t p 121 (by decide)).1 e)
    refine ⟨p, by rw [ite_eq_right h], by unfold unO; rw [ite_eq_right hd], hp, .inl ⟨rfl, fun e => hd ?_⟩⟩
    cases e' : t.drop p.toNat with
    | nil => rw [e'] at e; simp at e
    | cons a l => rw [e'] at e; simp at e; rw [e]; rfl
/-- the words before the rest -/
theorem take_rest {t : Buf} {a b : UInt64} (h : a.toNat ≤ b.toNat) (hb : b.toNat ≤ t.length) : (t.drop a.toNat).take ((t.drop a.toNat).length - (t.drop b.toNat).length) = slice t a.toNat b.toNat := by
  unfold slice; congr 1; simp only [List.length_drop]; omega
theorem t154_sound (t : Buf) (p : UInt64) (ht : t.length < 16777216) (hp : p.toNat ≤ t.length) (h : t154 t p ≠ 0) :
    p.toNat ≤ (t154 t p).toNat ∧ (t154 t p).toNat < t.length ∧
      tyG (t.drop p.toNat) = some (slice t p.toNat (t154 t p).toNat, t.drop ((t154 t p).toNat + 1)) := by
  simp only [t154, beq_iff_eq] at h ⊢
  obtain ⟨q, hq, U, lq, K⟩ := unO_at t p ht hp
  rw [← hq] at h ⊢
  have pq : p.toNat ≤ q.toNat := by rcases K with ⟨rfl, _⟩ | ⟨h, _⟩ <;> omega
  by_cases h14 : bget t q = 14
  · obtain ⟨-, hd, H⟩ := name14 t q ht h14
    rw [ite_eq_left h14] at h ⊢
    rcases H with ⟨h0, -⟩ | ⟨h0, a1, a2, a3⟩
    · rw [ite_eq_left h0] at h; exact absurd rfl h
    rw [ite_eq_right h0] at h ⊢
    by_cases h7 : bget t (t0 t q) = 7
    · rw [ite_eq_left h7]
      have hd7 := (head_drop t (t0 t q) 7 (by decide)).2 h7
      have l7 : (t0 t q).toNat < t.length := by
        apply Classical.byContradiction; intro h; rw [List.drop_eq_nil_of_le (by omega)] at hd7; simp at hd7
      refine ⟨by omega, l7, ?_⟩
      unfold tyG; rw [U, ite_eq_left hd, a3, Option.bind_some]; simp only [hd7, ite_true, List.tail_drop]; rw [take_rest (by omega) a2]
    · rw [ite_eq_right h7] at h; exact absurd rfl h
  · rw [ite_eq_right h14] at h ⊢
    have n14 : ¬ (t.drop q.toNat).head? = some 14 := fun e => h14 ((head_drop t q 14 (by decide)).1 e)
    unfold tyG; rw [U, ite_eq_right n14]
    rcases K with ⟨rfl, k⟩ | ⟨k1, k2, k3⟩
    · rw [ite_eq_right k]; simp only [ite_true] at h ⊢; exact t142_sound 16777216 t q ht hp h
    · rw [ite_eq_right k2] at h ⊢
      have D : (t.drop p.toNat).take 1 = [121] := by rw [k3]; rfl
      simp only [D, ite_true]
      by_cases h3 : bget t q = 3
      rotate_left
      · rw [ite_eq_right h3] at h; exact absurd rfl h
      rw [ite_eq_left h3] at h ⊢
      by_cases h7 : bget t (q + 1) = 7
      rotate_left
      · rw [ite_eq_right h7] at h; exact absurd rfl h
      rw [ite_eq_left h7]
      have d3 := (head_drop t q 3 (by decide)).2 h3
      obtain ⟨l3, E1⟩ := drop_hd d3
      have q1 := add1 (p := q) (by omega)
      obtain ⟨l7, E2⟩ := drop_hd ((head_drop t (q + 1) 7 (by decide)).2 h7)
      rw [← q1] at E1
      refine ⟨by omega, l7, ?_⟩
      have E3 : t.drop p.toNat = 121 :: 3 :: 7 :: t.drop ((q + 1).toNat + 1) := by rw [k3, E1, E2]
      have E4 : slice t p.toNat (q + 1).toNat = [121, 3] := by unfold slice; rw [E3, show (q + 1).toNat - p.toNat = 2 by omega]; rfl
      rw [E4, E3]; rfl
theorem t155_sound (t : Buf) (p : UInt64) (ht : t.length < 16777216) (hp : p.toNat ≤ t.length) :
    (t155 t p).toNat ≤ t.length ∧ p.toNat ≤ (t155 t p).toNat ∧ (bget t (t155 t p) = 9 → tyR (t.drop p.toNat) = (slice t p.toNat (t155 t p).toNat, t.drop (t155 t p).toNat)) := by
  simp only [t155, beq_iff_eq]
  obtain ⟨q, hq, U, lq, K⟩ := unO_at t p ht hp
  rw [← hq]
  have pq : p.toNat ≤ q.toNat := by rcases K with ⟨rfl, _⟩ | ⟨h, _⟩ <;> omega
  by_cases h14 : bget t q = 14
  · obtain ⟨hl, hd, H⟩ := name14 t q ht h14
    rw [ite_eq_left h14]
    rcases H with ⟨h0, -⟩ | ⟨h0, a1, a2, a3⟩
    · rw [ite_eq_left h0]; exact ⟨lq, pq, fun h => by rw [h14] at h; exact absurd h (by decide)⟩
    · rw [ite_eq_right h0]; refine ⟨a2, by omega, fun _ => ?_⟩
      unfold tyR; rw [U, ite_eq_left hd, a3]; simp only [Option.getD_some]; rw [take_rest (by omega) a2]
  · rw [ite_eq_right h14]
    have : ¬ (t.drop q.toNat).head? = some 14 := fun e => h14 ((head_drop t q 14 (by decide)).1 e)
    obtain ⟨b1, b2, b3, b4⟩ := t113_sound 16777216 t q ht lq (by omega)
    refine ⟨b2, by omega, fun _ => ?_⟩
    unfold tyR; rw [U, ite_eq_right this, b3, take_rest (by omega) b2]

/-! ### the name of the counter in a body (t143, t145) -/

theorem t143_sound : ∀ (n f : Nat) (t : Buf) (x y i e : UInt64), t.length < 16777216 → x.toNat ≤ y.toNat → y.toNat ≤ t.length →
    i.toNat ≤ t.length → e.toNat ≤ t.length → t.length - i.toNat < f → t143 n t x y i e = 0 →
    occ (slice t x.toNat y.toNat) (t.length - e.toNat) f (t.drop i.toNat) = false
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => absurd h (show (1 : UInt64) ≠ 0 by decide)
  | n + 1, f, t, x, y, i, e, ht, hxy, hy, hi, he, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t143] at h
    simp only [occ, List.length_drop]
    by_cases hlt : i < e
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hlt
      rw [ite_eq_left (by omega)]
    have hl := UInt64.lt_iff_toNat_lt.1 hlt
    rw [ite_eq_left hlt] at h
    rw [ite_eq_right (by omega)]
    have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (bT e')] at h; exact absurd h (by decide)
    rw [ite_eq_right (bN c1)] at h
    have a := at_tok t i ht (by omega) c1
    rw [a.sp]
    dsimp only
    by_cases k1 : bget t i = 1
    · rw [ite_eq_left ((a.one 1 (by decide) (by decide)).2 k1)]
    rw [ite_eq_right (bN k1)] at h
    rw [ite_eq_right (fun e' => k1 ((a.one 1 (by decide) (by decide)).1 e'))]
    have a1 := a.lt
    have a2 := a.le
    by_cases k : t150 t i (t0 t i) x y = 1
    · rw [ite_eq_left (bT k)] at h; exact absurd h (by decide)
    rw [ite_eq_right (bN k)] at h
    have ne : (slice t i.toNat (t0 t i).toNat == slice t x.toNat y.toNat) = false := by
      simpa using fun e' => k ((t150_eq t i _ x y ht (Nat.le_of_lt a1) a2 hxy hy).2 e')
    rw [ne, Bool.false_or]
    exact t143_sound n f t x y _ e ht hxy hy a2 he (by omega) h

theorem t145_sound {t : Buf} {x y p b e : UInt64} (f : Nat) (ht : t.length < 16777216) (hxy : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length)
    (hp : p.toNat ≤ t.length) (hb : b.toNat ≤ t.length) (he : e.toNat ≤ t.length) (hf : t.length - b.toNat < f) (h : t145 t x y p b e ≠ 0) :
    ¬ (¬ (slice t x.toNat y.toNat ++ [10]).isPrefixOf (t.drop p.toNat) = true ∧
      occ (slice t x.toNat y.toNat) (t.length - e.toNat) f (t.drop b.toNat) = true) := by
  rintro ⟨h1, h2⟩
  unfold t145 at h
  by_cases k : ((if (t17 16777216 t x y p == 1) = true then bget t (p + (y - x)) else 0) == 10) = true
  · by_cases k17 : t17 16777216 t x y p = 1
    · rw [ite_eq_left (bT k17)] at k
      obtain ⟨b1, b2⟩ := t17_eq _ t x y p ht hxy hy hp k17
      have s2 : (y - x).toNat = y.toNat - x.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hxy)
      have s3 : (p + (y - x)).toNat = p.toNat + (y.toNat - x.toNat) := by rw [addU (by omega) (by omega), s2]
      apply h1
      have hd := (head_drop t (p + (y - x)) 10 (by decide)).2 (by simpa using k)
      rw [s3] at hd
      rw [b2, List.isPrefixOf_iff_prefix, slice_app (t := t) (i := p.toNat) (e := p.toNat + (y.toNat - x.toNat)) (by omega)]
      cases hh : t.drop (p.toNat + (y.toNat - x.toNat)) with
      | nil => rw [hh] at hd; cases hd
      | cons z zs =>
        rw [hh] at hd; simp only [List.head?_cons, Option.some.injEq] at hd; subst hd
        exact ⟨zs, by simp⟩
    · rw [ite_eq_right (bN k17)] at k; exact absurd k (by decide)
  · rw [ite_eq_right k] at h
    by_cases k3 : t143 16777216 t x y b e = 0
    · rw [t143_sound _ f t x y b e ht hxy hy hb he hf k3] at h2; cases h2
    · rw [ite_eq_right (bN k3)] at h; exact h rfl

/-! ### the header written anew (t144) -/

/-- what the code's `[p, q)` stands for (`q = 0`: the types) -/
def PP (t : Buf) (p q : UInt64) : Option (List UInt64) := if q = 0 then none else some (slice t p.toNat q.toNat)

theorem t144_sound {t : Buf} {p q x y : UInt64} (ht : t.length < 16777216) (hxy : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length)
    (hpq : p.toNat ≤ q.toNat) (hq : q.toNat ≤ t.length) : ∀ (n f : Nat) (i g z : UInt64) (o : Buf), i.toNat ≤ t.length → t.length - i.toNat < f →
    (g = 0 ∨ g = 1) → (z = 0 ∨ z = 1) → t144 n t i g z p q x y o ≠ [] →
    ∃ w, hdr (PP t p q) (slice t x.toNat y.toNat) f (t.drop i.toNat) (g == 1) (z == 1) = some w ∧ t144 n t i g z p q x y o = o ++ w
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, i, g, z, o, hi, hf, hg, hz, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have no : (bnew : Buf) ≠ [] → False := fun e => e rfl
    simp only [t144] at h ⊢
    by_cases hlt : i < bsize t
    case neg => rw [ite_eq_right hlt] at h; exact (no h).elim
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact no h
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    have a2 := a.le
    have IH := t144_sound ht hxy hy hpq hq n f
    simp only [hdr, a.sp, Option.bind_some, a.one 6 (by decide) (by decide), a.one 8 (by decide) (by decide), a.hd14]
    generalize hj : t0 t i = j at *
    rcases hg with rfl | rfl
    · -- outside a group
      simp only [beq_self_eq_true, ite_true, show ((0 : UInt64) == 1) = false from rfl] at h ⊢
      by_cases k6 : bget t i = 6
      · rw [ite_eq_left (bT k6)] at h ⊢
        by_cases k14 : bget t j = 14
        · rw [ite_eq_left (bT k14)] at h ⊢
          rw [ite_eq_left ⟨k6, (head_drop t j 14 (by decide)).2 k14⟩]
          exact IH j 1 z o a2 (by omega) (.inr rfl) hz h
        · rw [ite_eq_right (bN k14)] at h; exact (no h).elim
      rw [ite_eq_right (bN k6)] at h ⊢
      by_cases k8 : bget t i = 8
      case neg => rw [ite_eq_right (bN k8)] at h; exact (no h).elim
      rw [ite_eq_left (bT k8)] at h ⊢
      obtain ⟨b2, b1, b3⟩ := t155_sound t j ht a2
      generalize t155 t j = s at *
      by_cases k9 : bget t s = 9
      case neg => rw [ite_eq_right (bN k9)] at h; exact (no h).elim
      rw [ite_eq_left (bT k9)] at h ⊢
      rw [ite_eq_right (fun e => k6 e.1), b3 k9, ite_eq_left ⟨k8, (head_drop t s 9 (by decide)).2 k9⟩]
      by_cases q0 : q = 0
      · rw [ite_eq_left (bT q0), t6_eq _ t _ _ _ ht b2 b1 (by omega)]
        exact ⟨_, rfl, by simp [PP, q0]⟩
      · rw [ite_eq_right (bN q0)]
        exact ⟨_, rfl, by simp [PP, q0]⟩
    · -- in a group
      simp only [show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 1) = true from rfl, Bool.false_eq_true, ite_false] at h ⊢
      by_cases k14 : bget t i = 14
      · rw [ite_eq_left (bT k14)] at h ⊢
        rw [ite_eq_right (by decide), ite_eq_left k14]
        by_cases q0 : q = 0
        · rw [ite_eq_left (bT q0)] at h ⊢
          have hu : t116 16777216 t j ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact no h
          rw [ite_eq_right (bN hu)] at h ⊢
          obtain ⟨u1, u2, u3⟩ := t116_sound 16777216 f t j ht a2 (by omega) hu
          generalize t116 16777216 t j = u at *
          have hv : t154 t u ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact no h
          rw [ite_eq_right (bN hv)] at h ⊢
          obtain ⟨v1, v2, v3⟩ := t154_sound t u ht u2 hv
          generalize t154 t u = v at *
          obtain ⟨w, w1, w2⟩ := IH j 1 0 _ a2 (by omega) (.inr rfl) (.inl rfl) h
          refine ⟨slice t u.toNat v.toNat ++ [17] ++ w, ?_, ?_⟩
          · simp only [show ((1 : UInt64) == 1) = true from rfl, show ((0 : UInt64) == 1) = false from rfl] at w1
            have e : PP t p q = none := by simp [PP, q0]
            rw [e] at w1 ⊢
            simp only [u3, Option.bind_some, v3, w1, Option.map_some]
          · rw [w2, t6_eq _ t _ _ _ ht (by omega) v1 (by omega)]; simp [bpush]
        · rw [ite_eq_right (bN q0)] at h ⊢
          have e : PP t p q = some (slice t p.toNat q.toNat) := by simp [PP, q0]
          have key : ∀ (W : Buf) (A : List UInt64), W = (if (z == 1) = true then o else bpush o 15) ++ A →
              A = (if slice t i.toNat j.toNat = slice t x.toNat y.toNat then slice t p.toNat q.toNat else slice t i.toNat j.toNat) →
              t144 n t j 1 0 p q x y W ≠ [] → ∃ w, (hdr (PP t p q) (slice t x.toNat y.toNat) f (t.drop j.toNat) true false).map
                ((if (z == 1) = true then [] else [15]) ++
                  (if slice t i.toNat j.toNat = slice t x.toNat y.toNat then slice t p.toNat q.toNat else slice t i.toNat j.toNat) ++ ·) = some w ∧
                t144 n t j 1 0 p q x y W = o ++ w := by
            intro W A hW hA hn
            obtain ⟨w, w1, w2⟩ := IH j 1 0 W a2 (by omega) (.inr rfl) (.inl rfl) hn
            simp only [show ((1 : UInt64) == 1) = true from rfl, show ((0 : UInt64) == 1) = false from rfl] at w1
            refine ⟨_, by rw [w1]; rfl, ?_⟩
            rw [w2, hW, ← hA]
            rcases hz with rfl | rfl
            · simp [bpush]
            · simp
          rw [e] at key ⊢
          dsimp only
          have hE := t150_eq t i j x y ht (Nat.le_of_lt a1) a2 hxy hy
          by_cases k : t150 t i j x y = 1
          · rw [ite_eq_left (bT k)] at h ⊢
            exact key _ _ (t6_eq _ t _ _ _ ht hq hpq (by omega)) (by rw [ite_eq_left (hE.1 k)]) h
          · rw [ite_eq_right (bN k)] at h ⊢
            exact key _ _ (t6_eq _ t _ _ _ ht a2 (Nat.le_of_lt a1) (by omega)) (by rw [ite_eq_right (fun e' => k (hE.2 e'))]) h
      rw [ite_eq_right (bN k14)] at h ⊢
      rw [ite_eq_right (by decide), ite_eq_right k14]
      by_cases k8 : bget t i = 8
      case neg => rw [ite_eq_right (bN k8)] at h; exact (no h).elim
      rw [ite_eq_left (bT k8)] at h ⊢
      rw [ite_eq_left k8]
      have hv : t154 t j ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact no h
      rw [ite_eq_right (bN hv)] at h ⊢
      obtain ⟨v1, v2, v3⟩ := t154_sound t j ht a2 hv
      generalize t154 t j = v at *
      have hv1 := add1 (p := v) (by omega)
      obtain ⟨w, w1, w2⟩ := IH (v + 1) 0 z o (by omega) (by omega) (.inl rfl) hz h
      refine ⟨w, ?_, w2⟩
      simp only [show ((0 : UInt64) == 1) = false from rfl, hv1] at w1
      rw [v3, Option.bind_some]; exact w1

/-! ### sizes -/
theorem tyR_len (l : List UInt64) : (tyR l).1.length ≤ l.length := by
  unfold tyR; split <;> simp only [List.length_take] <;> omega

theorem colon_len' {f : Nat} {l U : List UInt64} (h : colon f l = some U) : U.length ≤ l.length := by
  have := colon_len f l U h; omega

theorem tyT_len : ∀ (l T r : List UInt64), tyT l = some (T, r) → T.length + r.length + 1 = l.length
  | [], _, _, h => by simp [tyT] at h
  | k :: l, T, r, h => by
    simp only [tyT] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    split at h
    · obtain ⟨⟨T', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      have := tyT_len l _ _ h1; simp; omega
    · cases h

theorem tyG_len (l T r : List UInt64) (h : tyG l = some (T, r)) : T.length + r.length + 1 = l.length := by
  have lu : (unO l).length ≤ l.length := by unfold unO; split <;> simp
  unfold tyG at h; split at h
  · obtain ⟨⟨a, r'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    have ea := congrArg List.length (splitTok_app h1); rw [List.length_append] at ea
    dsimp only at h; split at h
    · rename_i h7; cases h; cases r' with
      | nil => simp at h7
      | cons _ _ => simp only [List.length_take, List.length_cons, List.tail_cons] at ea ⊢; omega
    · cases h
  split at h
  · split at h
    · rename_i h1 h2; cases h
      have := congrArg List.length h1; have := congrArg List.length h2
      simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil] at *; omega
    · cases h
  · exact tyT_len l T r h

theorem hdr_len (P : Option (List UInt64)) (nm : List UInt64) (c : Nat) (hP : ∀ p, P = some p → p.length ≤ c) : ∀ (f : Nat) (ts : List UInt64) (g z : Bool)
    (w : List UInt64), ts.length ≤ c → hdr P nm f ts g z = some w → w.length ≤ ts.length * (c + 2)
  | 0, _, _, _, _, _, h => by simp [hdr] at h
  | f + 1, ts, g, z, w, hc, h => by
    simp only [hdr] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have ea := congrArg List.length (splitTok_app hs)
    have la := splitTok_len hs
    rw [List.length_append] at ea
    dsimp only at h
    have IH := hdr_len P nm c hP f
    have step : ∀ (A w' : List UInt64), A.length ≤ c + 1 → w'.length ≤ r.length * (c + 2) → (A ++ w').length ≤ ts.length * (c + 2) := by
      intro A w' h1 h2
      have : (r.length + 1) * (c + 2) ≤ ts.length * (c + 2) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      rw [List.length_append]; omega
    split at h
    · split at h
      · have := step [] w (by simp) (IH _ _ _ _ (by omega) h); simpa using this
      split at h
      · cases h
        have h1 := tyR_len r
        have h2 : (if P = none then (tyR r).1 else []).length ≤ c + 1 := by
          split
          · omega
          · simp
        have := step _ [] h2 (by simp)
        simpa using this
      · cases h
    split at h
    · split at h
      · obtain ⟨U, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨T, r'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨w', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have l1 := colon_len' h1
        have l2 := tyG_len _ _ _ h2
        exact step _ w' (by simp; omega) (IH _ _ _ _ (by omega) h3)
      · rename_i p _
        obtain ⟨w', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have l1 := hP p rfl
        exact step _ w' (by rw [List.length_append]; split <;> split <;> simp <;> omega) (IH _ _ _ _ (by omega) h3)
    split at h
    · obtain ⟨⟨T, r'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      have l2 := tyG_len _ _ _ h2
      dsimp only at h
      have l3 := IH _ _ _ _ (by omega) h
      have : r'.length * (c + 2) ≤ ts.length * (c + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    · cases h

/-! ### the def (t149, t148, t146) -/

theorem t156_sound : ∀ (n f : Nat) (t : Buf) (x y i : UInt64), t.length < 16777216 → x.toNat ≤ y.toNat → y.toNat ≤ t.length →
    i.toNat ≤ t.length → t.length - i.toNat < f → t156 n t x y i ≠ 1 → isStr (slice t x.toNat y.toNat) f (t.drop i.toNat) = false
  | 0, _, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, t, x, y, i, ht, hxy, hy, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t156] at h
    simp only [isStr]
    by_cases hlt : i < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [ite_eq_left (List.drop_eq_nil_of_le (by omega))]
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h
    rw [ite_eq_right (by intro e; have := congrArg List.length e; simp at this; omega)]
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    have a2 := a.le
    rw [a.sp]
    dsimp only
    by_cases k : (if ((if (bget t i == 107) = true then 105 else bget t i) == 105) = true then t150 t (t0 t i) (t147 t (t0 t i)) x y else 0) = 1
    · rw [ite_eq_left (bT k)] at h; exact absurd rfl h
    rw [ite_eq_right (bN k)] at h
    rw [t156_sound n f t x y _ ht hxy hy a2 (by omega) h, Bool.or_false]
    by_cases k5 : (if (bget t i == 107) = true then (105 : UInt64) else bget t i) = 105
    · rw [ite_eq_left (bT k5)] at k
      by_cases z : t147 t (t0 t i) = 0
      · rw [t147_none ht z]; simp
      · obtain ⟨b1, b2, b3⟩ := t147_some ht z
        rw [b3.sp]
        have ne : (slice t (t0 t i).toNat (t147 t (t0 t i)).toNat == slice t x.toNat y.toNat) = false := by
          simpa using fun e => k ((t150_eq t _ _ x y ht (by have := b3.lt; rw [← b2] at this; omega) (by have := b3.le; rw [← b2] at this; exact this) hxy hy).2 e)
        simp [ne]
    · have n1 : (slice t i.toNat (t0 t i).toNat == [105]) = false := by
        simpa using fun e => k5 (by rw [(a.one 105 (by decide) (by decide)).1 e]; rfl)
      have n2 : (slice t i.toNat (t0 t i).toNat == [107]) = false := by
        simpa using fun e => k5 (by rw [(a.one 107 (by decide) (by decide)).1 e]; rfl)
      rw [n1, n2]; rfl

theorem app_ne {o w : Buf} (h : ¬ (bsize (o ++ w) == 0) = true) : o ++ w ≠ [] := by
  intro e; rw [e] at h; exact h rfl

theorem t149_sound {t : Buf} {r x y p e u v : UInt64} {o : Buf} (f : Nat) (ht : t.length < 16777216) (hf : t.length - r.toNat < f) (hrp : r.toNat ≤ p.toNat)
    (hr : r.toNat ≤ t.length) (hxy : x.toNat < y.toNat) (hy : y.toNat ≤ t.length) (hxl : x.toNat < t.length)
    (hp : p.toNat ≤ e.toNat) (hpq : (e + 1).toNat ≤ u.toNat) (he : e.toNat < t.length) (hu : u.toNat < t.length) (huv : (u + 1).toNat ≤ v.toNat)
    (hv : v.toNat < t.length) (e0 : e ≠ 0) (v0 : v ≠ 0) (hol : o.length < 2 ^ 26)
    (P1 : List UInt64) (hP1 : P1 = slice t p.toNat e.toNat) (P2 : List UInt64) (hP2 : P2 = slice t (u + 1).toNat v.toNat)
    (B1 : List UInt64) (hB1 : B1 = slice t (e + 1).toNat u.toNat)
    (h : (t149 t r x y p e u v o).1 ≠ 0) :
    (t149 t r x y p e u v o).1 = v + 1 ∧ ∃ w, form t f (t.drop r.toNat)
      ⟨slice t x.toNat y.toNat, t.drop p.toNat, t.drop (e + 1).toNat, P1, B1, t.drop (u + 1).toNat, P2, t.drop (v + 1).toNat⟩ = some w ∧
      (t149 t r x y p e u v o).2 = o ++ w ∧ w.length < 2 ^ 52 := by
  have e1 := add1 (p := e) (by omega)
  have u1 := add1 (p := u) (by omega)
  have v1 := add1 (p := v) (by omega)
  unfold t149 at h ⊢
  by_cases k1 : ((if (bget t x == 14) = true then t4 t x y else 1) == 1) = true
  · rw [ite_eq_left k1] at h; exact absurd rfl h
  rw [ite_eq_right k1] at h ⊢
  by_cases k0 : (t156 16777216 t x y 0 == 1) = true
  · rw [ite_eq_left k0] at h; exact absurd rfl h
  rw [ite_eq_right k0] at h ⊢
  have nS := t156_sound 16777216 (t.length + 1) t x y 0 ht (Nat.le_of_lt hxy) hy (by simp) (by simp) (fun e => k0 (bT e))
  simp only [UInt64.toNat_zero, List.drop_zero] at nS
  by_cases k2 : (t145 t x y p (e + 1) u == 0) = true
  · rw [ite_eq_left k2] at h; exact absurd rfl h
  rw [ite_eq_right k2] at h ⊢
  by_cases k3 : (t145 t x y (u + 1) (v + 1) (bsize t) == 0) = true
  · rw [ite_eq_left k3] at h; exact absurd rfl h
  rw [ite_eq_right k3] at h ⊢
  dsimp only at h ⊢
  have hh : (slice t x.toNat y.toNat).head? = some (bget t x) := by rw [slice_head t _ _ hxy hy, BufL.bget_eq_getD]
  have c1 : ¬ ((slice t x.toNat y.toNat).head? ≠ some 14 ∨ slice t x.toNat y.toNat = WILD ∨ isStr (slice t x.toNat y.toNat) (t.length + 1) t = true) := by
    rw [hh, nS]
    by_cases k14 : bget t x = 14
    · rw [ite_eq_left (bT k14), t4_eq t x y ht hxy hy] at k1
      rintro (c | c | c)
      · exact c (by rw [k14])
      · rw [ite_eq_left c] at k1; exact k1 rfl
      · cases c
    · rw [ite_eq_right (bN k14)] at k1; exact absurd rfl k1
  have hbt : (bsize t).toNat = t.length := bsize_toNat ht
  have d2 := t145_sound f ht (Nat.le_of_lt hxy) hy (by omega) (by omega) (by omega) (by omega) (fun e => k2 (bT e))
  have d3 := t145_sound f ht (Nat.le_of_lt hxy) hy (by omega) (by omega) (by omega) (by omega) (fun e => k3 (bT e))
  have hlen : ∀ {P : Option (List UInt64)} {w : List UInt64}, (∀ p, P = some p → p.length ≤ t.length) →
      hdr P (slice t x.toNat y.toNat) f (t.drop r.toNat) false true = some w → w.length ≤ 2 ^ 49 := by
    intro P w hP hw
    have := hdr_len P _ t.length hP _ _ _ _ _ (by simp) hw
    have h2 : (t.drop r.toNat).length * (t.length + 2) ≤ 16777216 * (16777216 + 2) := Nat.mul_le_mul (by simp; omega) (by omega)
    omega
  have T : ∀ (p q : UInt64) (o : Buf), p.toNat ≤ q.toNat → q.toNat ≤ t.length → ¬ (bsize (t144 16777216 t r 0 1 p q x y o) == 0) = true →
      ∃ w, hdr (PP t p q) (slice t x.toNat y.toNat) f (t.drop r.toNat) false true = some w ∧ t144 16777216 t r 0 1 p q x y o = o ++ w ∧ w.length ≤ 2 ^ 49 := by
    intro p q o h1 h2 h3
    have hne : t144 16777216 t r 0 1 p q x y o ≠ [] := by intro c; rw [c] at h3; exact h3 rfl
    obtain ⟨w, w1, w2⟩ := t144_sound ht (Nat.le_of_lt hxy) hy h1 h2 16777216 f r 0 1 o hr (by omega) (.inl rfl) (.inr rfl) hne
    refine ⟨w, w1, w2, hlen ?_ w1⟩
    intro p' hp'; unfold PP at hp'; split at hp' <;> cases hp'
    rw [slice_len h1 h2]; omega
  by_cases k4 : (bsize (t144 16777216 t r 0 1 0 0 x y (bpush o 8)) == 0) = true
  · rw [ite_eq_left k4] at h; exact absurd rfl h
  rw [ite_eq_right k4] at h ⊢
  obtain ⟨A, A1, A2, A3⟩ := T 0 0 (bpush o 8) (Nat.le_refl _) (by simp) k4
  rw [A2] at h ⊢
  by_cases k5 : (bsize (t144 16777216 t r 0 1 p e x y (bpush (bpush o 8 ++ A) 18)) == 0) = true
  · rw [ite_eq_left k5] at h; exact absurd rfl h
  rw [ite_eq_right k5] at h ⊢
  obtain ⟨C1, C11, C12, C13⟩ := T p e _ hp (by omega) k5
  rw [C12, t6_eq _ t _ _ _ ht (by omega) hpq (by omega)] at h ⊢
  generalize hO : t26 (t26 (bpush (bpush o 8 ++ A) 18 ++ C1) 19 ++ slice t (e + 1).toNat u.toNat) 18 = O at h ⊢
  by_cases k6 : (bsize (t144 16777216 t r 0 1 (u + 1) v x y O) == 0) = true
  · rw [ite_eq_left k6] at h; exact absurd rfl h
  rw [ite_eq_right k6] at h ⊢
  obtain ⟨C2, C21, C22, C23⟩ := T (u + 1) v _ huv (by omega) k6
  rw [C22] at h ⊢
  refine ⟨rfl, [8] ++ A ++ [18] ++ C1 ++ [19] ++ B1 ++ [18] ++ C2 ++ [19], ?_, ?_, ?_⟩
  · have lb : (t.drop (e + 1).toNat).length - B1.length = t.length - u.toNat := by
      rw [hB1, slice_len hpq (by omega)]; simp; omega
    unfold form
    rw [ite_eq_right c1]
    dsimp only
    rw [lb]
    rw [hbt, Nat.sub_self] at d3
    rw [ite_eq_right (fun c => c.elim d2 d3)]
    have eP0 : PP t 0 0 = none := rfl
    have eP1 : PP t p e = some P1 := by simp [PP, e0, hP1]
    have eP2 : PP t (u + 1) v = some P2 := by simp [PP, v0, hP2]
    rw [eP0] at A1; rw [eP1] at C11; rw [eP2] at C21
    rw [A1, Option.bind_some, C11, Option.bind_some, C21, Option.map_some]
  · rw [← hO, hB1]; simp [bpush]
  · have : B1.length ≤ t.length := by rw [hB1, slice_len hpq (by omega)]; omega
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- what a run on a def's header (from `r`) says -/
def Out (t : Buf) (f : Nat) (r : UInt64) (o : Buf) (R : UInt64 × Buf) : Prop :=
  (R.1 = 1 ∧ R.2 = o ∧ parts f (t.drop r.toNat) = some none) ∨
  (R.1 ≠ 1 ∧ r.toNat ≤ R.1.toNat ∧ R.1.toNat ≤ t.length ∧ ∃ q w, parts f (t.drop r.toNat) = some (some q) ∧ form t f (t.drop r.toNat) q = some w ∧
    q.b2 = t.drop R.1.toNat ∧ R.2 = o ++ w ∧ w.length < 2 ^ 52)

theorem hd_iff {t : Buf} {e x : UInt64} (hx : x ≠ 0) : (t.drop e.toNat).head? ≠ some x ↔ bget t e ≠ x := not_congr (head_drop t e x hx)

theorem lt_of_hd {t : Buf} {e x : UInt64} (hx : x ≠ 0) (h : bget t e = x) : e.toNat < t.length := by
  cases Decidable.em (e.toNat < t.length) with
  | inl h => exact h
  | inr h' => rw [bget_end (by omega)] at h; exact absurd h.symm hx

theorem tail_drop {t : Buf} {e : UInt64} (ht : t.length < 16777216) (he : e.toNat < t.length) : (t.drop e.toNat).tail = t.drop (e + 1).toNat := by
  rw [List.tail_drop, add1 (by omega)]

theorem t146_sound {t : Buf} {r : UInt64} {o : Buf} (f : Nat) (ht : t.length < 16777216) (hf : t.length - r.toNat < f) (h0 : 0 < r.toNat)
    (hr : r.toNat ≤ t.length) (hol : o.length < 2 ^ 26) (h : (t146 t r o).1 ≠ 0) : Out t f r o (t146 t r o) := by
  have keep : ∀ {b : Buf}, b = o → parts f (t.drop r.toNat) = some none → Out t f r o (1, b) := fun e hp => .inl ⟨rfl, e, hp⟩
  have U : ∀ (c : UInt64) (i : UInt64), c ≠ 5 → c ≠ 14 → i.toNat ≤ t.length → r.toNat ≤ i.toNat → t140 16777216 t i c 0 ≠ 0 → _ := fun c i c5 c14 hi hri hn =>
    t140_sound c c5 c14 16777216 f t i 0 ht hi (by omega) (by simp) hn
  unfold t146 at h ⊢
  dsimp only at h ⊢
  by_cases k1 : t140 16777216 t r 9 0 = 0
  · rw [ite_eq_left (bT k1)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k1)] at h ⊢
  obtain ⟨a1, a2, a3⟩ := U 9 r (by decide) (by decide) hr (Nat.le_refl _) k1
  generalize t140 16777216 t r 9 0 = e at *
  rw [show (0 : UInt64).toNat = 0 from rfl] at a3
  by_cases k9 : bget t e = 9
  case neg =>
    rw [ite_eq_right (bN k9)]
    exact keep rfl (by unfold parts; rw [a3, Option.bind_some]; exact ite_eq_left ((hd_iff (by decide)).2 k9))
  rw [ite_eq_left (bT k9)] at h ⊢
  have le := lt_of_hd (by decide) k9
  have e1 := add1 (p := e) (by omega)
  by_cases k2 : t147 t (e + 1) = 0
  · rw [ite_eq_left (bT k2)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k2)] at h ⊢
  obtain ⟨b1, -, b3⟩ := t147_some ht k2
  have b4 := b3.lt
  have b5 := b3.le
  have b6 := b3.sp
  rw [← (t147_some ht k2).2.1] at b4 b5 b6
  generalize t147 t (e + 1) = x at *
  rw [t2_eq t _ _ ht b4 b5] at h ⊢
  have p1 : ∀ {Q}, (∀ m, m = slice t (e + 1).toNat x.toNat → (if m ≠ MATCH then some none else (splitTok (t.drop x.toNat)).bind fun (n, r2) =>
      (splitTok r2).bind fun (w, r3) => if w ≠ WITH ∨ r3.head? ≠ some 18 then some none else
      (upto 19 f r3.tail 0).bind fun (P1, e1) => if e1.head? ≠ some 19 then some none else
      (upto 18 f e1.tail 0).bind fun (B1, e2) => if e2.head? ≠ some 18 then some none else
      (upto 19 f e2.tail 0).bind fun (P2, e3) => if e3.head? ≠ some 19 ∨ (plus r3.tail = false ∧ plus e2.tail = false) then some none else
      some (some (⟨n, r3.tail, e1.tail, P1, B1, e2.tail, P2, e3.tail⟩ : Parts))) = Q) → parts f (t.drop r.toNat) = Q := by
    intro Q hQ
    unfold parts
    rw [a3, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => (hd_iff (by decide)).1 c k9), tail_drop ht le, b6, Option.bind_some]
    exact hQ _ rfl
  by_cases km : slice t (e + 1).toNat x.toNat = MATCH
  case neg =>
    rw [ite_eq_right (by rw [ite_eq_right km]; decide)]
    exact keep rfl (p1 fun m hm => by rw [hm, ite_eq_left km])
  rw [ite_eq_left (by rw [ite_eq_left km]; rfl)] at h ⊢
  by_cases k3 : t147 t x = 0
  · rw [ite_eq_left (bT k3)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k3)] at h ⊢
  obtain ⟨c1, c2, c3⟩ := t147_some ht k3
  have c4 := c3.lt
  have c5 := c3.le
  have c6 := c3.sp
  rw [← c2] at c4 c5 c6
  generalize t147 t x = y at *
  by_cases k4 : t147 t y = 0
  · rw [ite_eq_left (bT k4)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k4)] at h ⊢
  obtain ⟨d1, d2, d3⟩ := t147_some ht k4
  have d4 := d3.lt
  have d5 := d3.le
  have d6 := d3.sp
  rw [← d2] at d4 d5 d6
  generalize t147 t y = w at *
  rw [t3_eq t _ _ ht d4 d5] at h ⊢
  by_cases kw : slice t y.toNat w.toNat = WITH ∧ bget t w = 18
  case neg =>
    have cw : ¬ ((if ((if slice t y.toNat w.toNat = WITH then (1 : UInt64) else 0) == 1) = true then bget t w else 0) == 18) = true := by
      by_cases k : slice t y.toNat w.toNat = WITH
      · rw [ite_eq_left k, ite_eq_left (by rfl)]; exact bN fun e => kw ⟨k, e⟩
      · rw [ite_eq_right k, ite_eq_right (by decide)]; decide
    rw [ite_eq_right cw]
    refine keep rfl (p1 fun m hm => ?_)
    rw [ite_eq_right (by rw [hm, km]; exact fun c => c rfl), c6, Option.bind_some]; dsimp only; rw [d6, Option.bind_some]
    refine ite_eq_left ?_
    rw [hd_iff (by decide)]
    by_cases k : slice t y.toNat w.toNat = WITH
    · exact .inr fun e => kw ⟨k, e⟩
    · exact .inl k
  obtain ⟨kw, k18⟩ := kw
  rw [ite_eq_left (by rw [ite_eq_left kw, ite_eq_left (by rfl)]; exact bT k18)] at h ⊢
  have lw := lt_of_hd (by decide) k18
  have w1 := add1 (p := w) (by omega)
  have p2 : ∀ {Q}, (((upto 19 f (t.drop (w + 1).toNat) 0).bind fun (P1, e1) => if e1.head? ≠ some 19 then some none else
      (upto 18 f e1.tail 0).bind fun (B1, e2) => if e2.head? ≠ some 18 then some none else
      (upto 19 f e2.tail 0).bind fun (P2, e3) => if e3.head? ≠ some 19 ∨ (plus (t.drop (w + 1).toNat) = false ∧ plus e2.tail = false) then some none else
      some (some (⟨slice t x.toNat y.toNat, t.drop (w + 1).toNat, e1.tail, P1, B1, e2.tail, P2, e3.tail⟩ : Parts))) = Q) → parts f (t.drop r.toNat) = Q := by
    intro Q hQ
    refine p1 fun m hm => ?_
    rw [ite_eq_right (by rw [hm, km]; exact fun c => c rfl), c6, Option.bind_some]; dsimp only; rw [d6, Option.bind_some]
    rw [ite_eq_right (by rintro (c | c); exact c kw; exact (hd_iff (by decide)).1 c k18), tail_drop ht lw]
    exact hQ
  unfold t148 at h ⊢
  dsimp only at h ⊢
  generalize hP : w + 1 = p at *
  by_cases k5 : t140 16777216 t p 19 0 = 0
  · rw [ite_eq_left (bT k5)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k5)] at h ⊢
  obtain ⟨g1, g2, g3⟩ := U 19 p (by decide) (by decide) (by omega) (by omega) k5
  rw [show (0 : UInt64).toNat = 0 from rfl] at g3
  generalize t140 16777216 t p 19 0 = i at *
  rw [g3] at p2
  simp only [Option.bind_some] at p2
  by_cases k19 : bget t i = 19
  case neg =>
    rw [ite_eq_right (bN k19)]
    exact keep rfl (p2 (ite_eq_left ((hd_iff (by decide)).2 k19)))
  rw [ite_eq_left (bT k19)] at h ⊢
  have li := lt_of_hd (by decide) k19
  have i1 := add1 (p := i) (by omega)
  simp only [show ¬ (t.drop i.toNat).head? ≠ some 19 from fun c => (hd_iff (by decide)).1 c k19, ite_false, tail_drop ht li] at p2
  by_cases k6 : t140 16777216 t (i + 1) 18 0 = 0
  · rw [ite_eq_left (bT k6)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k6)] at h ⊢
  obtain ⟨m1, m2, m3⟩ := U 18 (i + 1) (by decide) (by decide) (by omega) (by omega) k6
  rw [show (0 : UInt64).toNat = 0 from rfl] at m3
  generalize t140 16777216 t (i + 1) 18 0 = u at *
  rw [m3] at p2
  simp only [Option.bind_some] at p2
  by_cases k18' : bget t u = 18
  case neg =>
    rw [ite_eq_right (bN k18')]
    exact keep rfl (p2 (ite_eq_left ((hd_iff (by decide)).2 k18')))
  rw [ite_eq_left (bT k18')] at h ⊢
  have lu := lt_of_hd (by decide) k18'
  have u1 := add1 (p := u) (by omega)
  simp only [show ¬ (t.drop u.toNat).head? ≠ some 18 from fun c => (hd_iff (by decide)).1 c k18', ite_false, tail_drop ht lu] at p2
  by_cases k7 : t140 16777216 t (u + 1) 19 0 = 0
  · rw [ite_eq_left (bT k7)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k7)] at h ⊢
  obtain ⟨n1, n2, n3⟩ := U 19 (u + 1) (by decide) (by decide) (by omega) (by omega) k7
  rw [show (0 : UInt64).toNat = 0 from rfl] at n3
  generalize t140 16777216 t (u + 1) 19 0 = v at *
  rw [n3] at p2
  simp only [Option.bind_some] at p2
  rw [← t141_eq t p ht, ← t141_eq t (u + 1) ht] at p2
  simp only [hd_iff (t := t) (e := v) (x := 19) (by decide)] at p2
  have cc : ((if (bget t v == 19) = true then (if (t141 t p == 1) = true then 1 else t141 t (u + 1)) else 0) == 1) = true ↔
      ¬ (bget t v ≠ 19 ∨ ((t141 t p == 1) = false ∧ (t141 t (u + 1) == 1) = false)) := by
    by_cases k : bget t v = 19
    · rw [ite_eq_left (bT k)]
      by_cases k' : t141 t p = 1
      · simp [k, k']
      · rw [ite_eq_right (bN k')]; simp [k, k']
    · rw [ite_eq_right (bN k)]; simp [k]
  by_cases kk : bget t v ≠ 19 ∨ ((t141 t p == 1) = false ∧ (t141 t (u + 1) == 1) = false)
  · rw [ite_eq_right (fun c => cc.1 c kk)]
    exact keep rfl (p2 (ite_eq_left kk))
  rw [ite_eq_left (cc.2 kk)] at h ⊢
  have kv : bget t v = 19 := Decidable.of_not_not fun c => kk (.inl c)
  have lv := lt_of_hd (by decide) kv
  have v1 := add1 (p := v) (by omega)
  obtain ⟨z1, W, z2, z3, z4⟩ := t149_sound (o := o) f ht hf (by omega) hr c4 c5 c1 g1 m1 li lu n1 lv k5 k7 hol _ rfl _ rfl _ rfl h
  refine .inr ⟨?_, ?_, ?_, _, W, p2 (by rw [ite_eq_right kk, tail_drop ht lv]), z2, ?_, z3, z4⟩
  · rw [z1]; intro c
    have := congrArg UInt64.toNat c
    rw [v1] at this; simp at this; omega
  · rw [z1]; omega
  · rw [z1]; omega
  · rw [z1]

/-! ### the walk (t151) and the stage (t152) -/

theorem bs62 {o : Buf} (h : o.length < 2 ^ 62) (hb : bsize o < 16777216) : o.length < 16777216 := by
  rw [UInt64.lt_iff_toNat_lt] at hb; simp [bsize] at hb; omega

theorem t151_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64) (o : Buf), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f →
    o.length < 2 ^ 62 → t151 n t i o ≠ [] → ∃ w, go t f (t.drop i.toNat) = some w ∧ t151 n t i o = o ++ w ∧ (o ++ w).length < 16777216
  | 0, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, t, i, o, ht, hi, hf, ho, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have no : (bnew : Buf) ≠ [] → False := fun e => e rfl
    simp only [t151] at h ⊢
    by_cases hb : bsize o < 16777216
    case neg => rw [ite_eq_right hb] at h; exact (no h).elim
    rw [ite_eq_left hb] at h ⊢
    have ho := bs62 ho hb
    by_cases hlt : i < bsize t
    case neg =>
      rw [ite_eq_right hlt]
      have := (not_congr (lt_bsize ht)).1 hlt
      exact ⟨[], by rw [List.drop_eq_nil_of_le (by omega)]; rfl, by simp, by simpa using ho⟩
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at h; exact no h
    rw [ite_eq_right (bN c1)] at h ⊢
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    have a2 := a.le
    have hd : ∀ {Q}, ((if slice t i.toNat (t0 t i).toNat = [1] then (splitTok (t.drop (t0 t i).toNat)).bind fun (nm, r1) =>
        (parts f r1).bind fun q => match q with
          | none => (go t f r1).map (slice t i.toNat (t0 t i).toNat ++ nm ++ ·)
          | some q => (form t f r1 q).bind fun w => (go t f q.b2).map (slice t i.toNat (t0 t i).toNat ++ nm ++ w ++ ·)
        else (go t f (t.drop (t0 t i).toNat)).map (slice t i.toNat (t0 t i).toNat ++ ·)) = Q) → go t (f + 1) (t.drop i.toNat) = Q := by
      intro Q hQ
      have sp := a.sp
      rw [head_bget t i hl] at sp ⊢
      simp only [go, sp, Option.bind_some]; exact hQ
    generalize t0 t i = j at *
    have cp : ∀ (e : UInt64), i.toNat ≤ e.toNat → e.toNat ≤ t.length → t6 16777216 t i e o = o ++ slice t i.toNat e.toNat ∧
        (o ++ slice t i.toNat e.toNat).length < 2 ^ 26 := fun e h1 h2 =>
      ⟨t6_eq _ t _ _ _ ht h2 h1 (by omega), by rw [List.length_append, slice_len h1 h2]; omega⟩
    by_cases k1 : bget t i = 1
    case neg =>
      rw [ite_eq_right (bN k1)] at h ⊢
      obtain ⟨q1, q2⟩ := cp j (by omega) a2
      rw [q1] at h ⊢
      obtain ⟨w, w1, w2, w3⟩ := t151_sound n f t j _ ht a2 (by omega) (by omega) h
      refine ⟨slice t i.toNat j.toNat ++ w, hd ?_, by rw [w2]; simp, by simpa using w3⟩
      rw [ite_eq_right (fun e => k1 ((a.one 1 (by decide) (by decide)).1 e)), w1]; rfl
    rw [ite_eq_left (bT k1)] at h ⊢
    by_cases k2 : t147 t j = 0
    · rw [ite_eq_left (bT k2)] at h; exact (no h).elim
    rw [ite_eq_right (bN k2)] at h ⊢
    obtain ⟨b1, b2, b3⟩ := t147_some ht k2
    have b4 := b3.lt
    have b5 := b3.le
    have b6 := b3.sp
    rw [← b2] at b4 b5 b6
    generalize t147 t j = r at *
    obtain ⟨q1, q2⟩ := cp r (by omega) b5
    rw [q1] at h ⊢
    have hs : slice t i.toNat r.toNat = slice t i.toNat j.toNat ++ slice t j.toNat r.toNat := slice_split (by omega) (by omega)
    have S := t146_sound (r := r) (o := o ++ slice t i.toNat r.toNat) f ht (by omega) (by omega) b5 q2
    have hd' : ∀ {Q}, ((parts f (t.drop r.toNat)).bind fun q => match q with
          | none => (go t f (t.drop r.toNat)).map (slice t i.toNat j.toNat ++ slice t j.toNat r.toNat ++ ·)
          | some q => (form t f (t.drop r.toNat) q).bind fun w => (go t f q.b2).map (slice t i.toNat j.toNat ++ slice t j.toNat r.toNat ++ w ++ ·)) = Q →
        go t (f + 1) (t.drop i.toNat) = Q := by
      intro Q hQ
      refine hd ?_
      rw [ite_eq_left ((a.one 1 (by decide) (by decide)).2 k1), b6, Option.bind_some]; exact hQ
    generalize t146 t r (o ++ slice t i.toNat r.toNat) = R at h S ⊢
    obtain ⟨b, o1⟩ := R
    dsimp only at h S ⊢
    by_cases k3 : b = 0
    · rw [ite_eq_left (bT k3)] at h; exact (no h).elim
    rw [ite_eq_right (bN k3)] at h ⊢
    rcases S k3 with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3, q, W, z4, z5, z6, z7, z8⟩
    · dsimp only at z1 z2
      rw [ite_eq_left (bT z1), z2] at h ⊢
      obtain ⟨w, w1, w2, w3⟩ := t151_sound n f t r _ ht b5 (by omega) (by omega) h
      refine ⟨slice t i.toNat j.toNat ++ slice t j.toNat r.toNat ++ w, hd' ?_, by rw [w2, hs]; simp, by rw [← List.append_assoc, ← hs]; exact w3⟩
      rw [z3, Option.bind_some]; dsimp only; rw [w1]; rfl
    · dsimp only at z1 z2 z3 z6 z7
      rw [ite_eq_right (bN z1), z7] at h ⊢
      obtain ⟨w, w1, w2, w3⟩ := t151_sound n f t b _ ht z3 (by omega) (by rw [List.length_append]; omega) h
      refine ⟨slice t i.toNat j.toNat ++ slice t j.toNat r.toNat ++ W ++ w, hd' ?_, by rw [w2, hs]; simp, by rw [hs] at w3; simpa using w3⟩
      rw [z4, Option.bind_some]; dsimp only; rw [z5, Option.bind_some, z6, w1]; rfl

/-- `t11` is exact -/
theorem t11_none : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < n →
    t11 n t i ≠ 1 → noMatch f (t.drop i.toNat) = false
  | 0, _, _, _, _, _, hn, _ => by omega
  | _ + 1, 0, _, _, _, _, _, _ => rfl
  | n + 1, f + 1, t, i, ht, hi, hn, h => by
    simp only [t11] at h
    by_cases hlt : i < bsize t
    case neg => rw [ite_eq_right hlt] at h; exact absurd rfl h
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt] at h
    by_cases c1 : t0 t i = 0
    · have sp := t0_none t i ht hl c1
      rw [head_bget t i hl] at sp ⊢
      simp only [noMatch, sp]
    rw [ite_eq_right (bN c1)] at h
    have a := at_tok t i ht hl c1
    have a1 := a.lt
    rw [t2_eq t i _ ht a.lt a.le, t3_eq t i _ ht a.lt a.le] at h
    have sp := a.sp
    rw [head_bget t i hl] at sp ⊢
    simp only [noMatch, sp]
    by_cases k : slice t i.toNat (t0 t i).toNat = MATCH
    · simp [k]
    by_cases k' : slice t i.toNat (t0 t i).toNat = WITH
    · simp [k']
    rw [ite_eq_right k, ite_eq_right k', ite_eq_right (by decide), ite_eq_right (by decide)] at h
    rw [t11_none n f t _ ht a.le (by omega) h, Bool.and_false]

/-- **the counter stage meets its specification**; the output is shorter than 2^24 words -/
theorem t152_sound (t : Buf) (ht : t.length < 16777216) (h : t152 t ≠ []) : ctrDs t = some (t152 t) ∧ (t152 t).length < 16777216 := by
  unfold t152 at h ⊢
  unfold ctrDs
  by_cases k : t11 16777216 t 0 = 1
  · rw [ite_eq_left (bT k)]
    have := t11_sound 16777216 (t.length + 1) t 0 ht (by simp) (by simp) k
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [ite_eq_left this]; exact ⟨rfl, ht⟩
  rw [ite_eq_right (bN k)] at h ⊢
  have n0 := t11_none 16777216 (t.length + 1) t 0 ht (by simp) (by simpa using ht) k
  obtain ⟨w, w1, w2, w3⟩ := t151_sound 16777216 (t.length + 1) t 0 bnew ht (by simp) (by simp) (by simp [bnew]) h
  simp only [UInt64.toNat_zero, List.drop_zero] at n0 w1
  rw [show (bnew : Buf) ++ w = w from rfl] at w2 w3
  rw [n0, ite_eq_right (by decide), w1, Option.bind_some, ite_eq_left (by simpa using w3), w2]
  exact ⟨rfl, w3⟩

end CtrSpec

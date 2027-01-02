/- Nano/Lexer/PropSound: the pass of the propositional spellings `C.t138` (Nano/Lexer/Dsg.lean) meets its specification `PropSpec.props`
(Nano/Lexer/PropSpec.lean): `t138_sound`.  The words stay as they are. -/
import Nano.Lexer.CmpSound
namespace PropSpec
open C DsSpec

theorem t139_eq (k : UInt64) : (t139 k).toNat = fam k ∧ (t139 k).toNat ≤ 2 := by
  unfold t139 fam
  by_cases a : k = 64 <;> by_cases b : k = 65 <;> by_cases c : k = 80 <;> by_cases d : k = 81 <;> simp_all

/-- the tokens that end a condition outside parentheses -/
theorem t345_eq (k : UInt64) : (t345 k == 1) = decide (k = 9 ∨ k = 13 ∨ k = 18 ∨ k = 19 ∨ k = 33 ∨ k = 34) := by
  unfold t345
  by_cases a : k = 9 <;> by_cases b : k = 13 <;> by_cases c : k = 18 <;> by_cases d : k = 19 <;> by_cases e : k = 33 <;> by_cases f : k = 34 <;> simp_all

/-- a token that is no special one passes: a numeral, a name, or one word below 64 -/
theorem one_id {A : List UInt64} {k : UInt64} (hh : A.head? = some k) (d m : Nat) (hm : m ≤ 2) (h : k < 64)
    (h6 : k ≠ 6) (h7 : k ≠ 7) (h1 : k ≠ 1) (h32 : k ≠ 32) (h5 : k = 5 ∨ k = 14 ∨ A = [k]) :
    one A d m = some (A, d, if d = 0 ∧ (t345 k == 1) = true then 0 else m) := by
  have hf : fam k = 0 := by
    unfold fam; rw [UInt64.lt_iff_toNat_lt] at h
    rw [ite_eq_right (by rintro (rfl | rfl) <;> simp at h), ite_eq_right (by rintro (rfl | rfl) <;> simp at h)]
  have h84 : k ≠ 84 := by rintro rfl; exact absurd h (by decide)
  have h85 : k ≠ 85 := by rintro rfl; exact absurd h (by decide)
  have single : one [k] d m = some ([k], d, if d = 0 ∧ (t345 k == 1) = true then 0 else m) := by
    simp only [one, h6, h7, h1, h32, h84, h85, hf, ite_false, false_or, ite_true, t345_eq, decide_eq_true_eq]
    rw [ite_eq_right (by omega)]
    split <;> rename_i z
    · rw [z.1]
    · rfl
  match A, hh with
  | [x], hh => obtain rfl : x = k := by simpa using hh
               exact single
  | x :: y :: l, hh =>
    obtain rfl : x = k := by simpa using hh
    have : (t345 x == 1) = false := by
      rcases h5 with rfl | rfl | h5
      · rfl
      · rfl
      · cases h5
    simp [one, this]

theorem t138_sound : ∀ (n : Nat) (t : Buf) (i d m : UInt64) (f : Nat), t.length < 16777216 → i.toNat ≤ t.length → d.toNat ≤ i.toNat →
    m.toNat ≤ 2 → t.length - i.toNat < f → t138 n t i d m ≠ [] →
    ∃ out, go f (t.drop i.toNat) d.toNat m.toNat = some out ∧ t138 n t i d m = t.take i.toNat ++ out ∧ out.length = t.length - i.toNat
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [t138, bnew] at h
  | n + 1, t, i, d, m, f, ht, hi, hd, hm, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t138, ite_eq_right hlt]
      exact ⟨[], by rw [this]; simp [go], by rw [this]; simp, by simp [this]⟩
    have hl := (lt_bsize ht).1 hlt
    simp only [t138, ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (bT e')] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h ⊢
    obtain ⟨e1, e2, e3, hsg, hh⟩ := tok_at t i ht hl c1
    have hsl := slice_app (t := t) (Nat.le_of_lt e1)
    have hln := slice_len (t := t) (Nat.le_of_lt e1) e2
    -- a token that is copied, with the new depth and family
    have keep : ∀ d' m' : UInt64, d'.toNat ≤ (t0 t i).toNat → m'.toNat ≤ 2 →
        one (slice t i.toNat (t0 t i).toNat) d.toNat m.toNat = some (slice t i.toNat (t0 t i).toNat, d'.toNat, m'.toNat) →
        t138 n t (t0 t i) d' m' ≠ [] →
        ∃ out, go (f + 1) (t.drop i.toNat) d.toNat m.toNat = some out ∧ t138 n t (t0 t i) d' m' = t.take i.toNat ++ out ∧
          out.length = t.length - i.toNat := by
      intro d' m' hd' hm' ho hn
      obtain ⟨out, g1, g2, g3⟩ := t138_sound n t (t0 t i) d' m' f ht e2 hd' hm' (by omega) hn
      refine ⟨slice t i.toNat (t0 t i).toNat ++ out, ?_, ?_, by simp [hln, g3]; omega⟩
      · rw [drop_cons' hl] at e3 ⊢
        simp only [go, e3, Option.bind_some, ho, g1, Option.map_some]
      · rw [g2, ← List.append_assoc]; congr 1
        have := List.take_add (l := t) (i := i.toNat) (j := (t0 t i).toNat - i.toNat)
        rw [show i.toNat + ((t0 t i).toNat - i.toNat) = (t0 t i).toNat by omega] at this; exact this
    generalize hk : bget t i = k at *
    have hA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → k = x → slice t i.toNat (t0 t i).toNat = [x] := fun x a b e => by
      subst e; exact hsg a b
    by_cases k6 : k = 6
    · rw [ite_eq_left (bT k6)] at h ⊢
      refine keep _ _ (by rw [add1 (by omega)]; omega) hm ?_ h
      rw [hA 6 (by decide) (by decide) k6, add1 (by omega)]; rfl
    rw [ite_eq_right (bN k6)] at h ⊢
    by_cases k7 : k = 7
    · rw [ite_eq_left (bT k7)] at h ⊢
      have hd1 : (if (d == 0) = true then (0 : UInt64) else d - 1).toNat = d.toNat - 1 := by
        by_cases d0 : d = 0
        · subst d0; rfl
        · have : d.toNat ≠ 0 := fun e => d0 (UInt64.toNat_inj.1 e)
          rw [ite_eq_right (bN d0), UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
      refine keep _ _ (by rw [hd1]; omega) hm ?_ h
      rw [hA 7 (by decide) (by decide) k7, hd1]; rfl
    rw [ite_eq_right (bN k7)] at h ⊢
    by_cases k1 : k = 1
    · rw [ite_eq_left (bT k1)] at h ⊢
      refine keep _ _ (by simp) (by simp) ?_ h
      rw [hA 1 (by decide) (by decide) k1]; rfl
    rw [ite_eq_right (bN k1)] at h ⊢
    by_cases k32 : k = 32
    · rw [ite_eq_left (bT k32)] at h ⊢
      have hm1 : (if (d == 0) = true then (0 : UInt64) else m).toNat = if d.toNat = 0 then 0 else m.toNat := by
        by_cases d0 : d = 0
        · subst d0; rfl
        · have : d.toNat ≠ 0 := fun e => d0 (UInt64.toNat_inj.1 e)
          rw [ite_eq_right (bN d0), ite_eq_right this]
      refine keep _ _ (by omega) (by rw [hm1]; split <;> omega) ?_ h
      rw [hA 32 (by decide) (by decide) k32, hm1]; rfl
    rw [ite_eq_right (bN k32)] at h ⊢
    by_cases k64 : k < 64
    · rw [ite_eq_left k64] at h ⊢
      have hm1 : (if ((if (d == 0) = true then t345 k else 0) == 1) = true then (0 : UInt64) else m).toNat = if d.toNat = 0 ∧ (t345 k == 1) = true then 0 else m.toNat := by
        by_cases d0 : d = 0
        · subst d0; simp only [beq_self_eq_true, ite_true, UInt64.toNat_zero, true_and]; split <;> rfl
        · have : d.toNat ≠ 0 := fun e => d0 (UInt64.toNat_inj.1 e)
          rw [ite_eq_right (bN d0), ite_eq_right (by decide), ite_eq_right (fun e => this e.1)]
      refine keep _ _ (by omega) (by rw [hm1]; split <;> omega) ?_ h
      rw [hm1]
      refine one_id hh _ _ hm k64 k6 k7 k1 k32 ?_
      by_cases a : k = 5
      · exact .inl a
      · by_cases b : k = 14
        · exact .inr (.inl b)
        · exact .inr (.inr (hsg a b))
    rw [ite_eq_right k64] at h ⊢
    by_cases kb : 85 < k
    · rw [ite_eq_left kb] at h ⊢
      refine keep _ _ (by omega) hm ?_ h
      have n5 : k ≠ 5 := by rintro rfl; exact k64 (by decide)
      have n14 : k ≠ 14 := by rintro rfl; exact k64 (by decide)
      have kn := UInt64.lt_iff_toNat_lt.1 kb; simp only [UInt64.reduceToNat] at kn
      have f0 : fam k = 0 := by
        have : ∀ q : UInt64, q.toNat < 84 → k ≠ q := fun q hq e => by subst e; omega
        simp [fam, this 64 (by decide), this 65 (by decide), this 80 (by decide), this 81 (by decide)]
      have k84 : k ≠ 84 := by rintro rfl; exact absurd kb (by decide)
      have k85 : k ≠ 85 := by rintro rfl; exact absurd kb (by decide)
      have brkF : (k = 9 ∨ k = 13 ∨ k = 18 ∨ k = 19 ∨ k = 33 ∨ k = 34) = False := eq_false (by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact absurd kb (by decide))
      rw [hsg n5 n14]
      simp only [one, k6, k7, k1, k32, k84, k85, f0, ite_false, ite_true, false_or, show ¬ (0 + m.toNat = 3) by omega, brkF, and_false]
    rw [ite_eq_right kb] at h ⊢
    have n5 : k ≠ 5 := by rintro rfl; exact k64 (by decide)
    have n14 : k ≠ 14 := by rintro rfl; exact k64 (by decide)
    obtain ⟨hv, hv2⟩ := t139_eq k
    have hs : (t139 k + m).toNat = fam k + m.toNat := by rw [UInt64.toNat_add, hv]; omega
    by_cases k3 : t139 k + m = 3
    · rw [ite_eq_left (bT k3)] at h; exact absurd rfl h
    have k3' : ¬ fam k + m.toNat = 3 := by rw [← hs]; exact fun e => k3 (UInt64.toNat_inj.1 e)
    rw [ite_eq_right (bN k3)] at h ⊢
    have hm2 : (if (t139 k == 0) = true then m else t139 k).toNat = if fam k = 0 then m.toNat else fam k := by
      by_cases a : t139 k = 0
      · rw [ite_eq_left (bT a), ite_eq_left (by rw [← hv, a]; rfl)]
      · rw [ite_eq_right (bN a), ite_eq_right (by rw [← hv]; exact fun e => a (UInt64.toNat_inj.1 e)), hv]
    have hm3 : (if (t139 k == 0) = true then m else t139 k).toNat ≤ 2 := by rw [hm2]; split <;> omega
    have brkF : (k = 9 ∨ k = 13 ∨ k = 18 ∨ k = 19 ∨ k = 33 ∨ k = 34) = False := eq_false (by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact k64 (by decide))
    by_cases k83 : 83 < k
    · rw [ite_eq_left k83] at h; exact absurd rfl h
    rw [ite_eq_right k83] at h ⊢
    have k84 : k ≠ 84 := by rintro rfl; exact k83 (by decide)
    have k85 : k ≠ 85 := by rintro rfl; exact k83 (by decide)
    refine keep _ _ (by omega) hm3 ?_ h
    rw [hsg n5 n14, hm2]
    simp only [one, k6, k7, k1, k32, k84, k85, k3', brkF, and_false, ite_false, false_or]

/-- **the pass meets its specification** -/
theorem t138_props (t : Buf) (ht : t.length < 16777216) (h : t138 16777216 t 0 0 0 ≠ []) :
    props t = some (t138 16777216 t 0 0 0) ∧ (t138 16777216 t 0 0 0).length < 16777216 := by
  obtain ⟨out, g1, g2, g3⟩ := t138_sound 16777216 t 0 0 0 (t.length + 1) ht (by simp) (by simp) (by simp) (by simp) h
  have e : t138 16777216 t 0 0 0 = out := by simpa using g2
  exact ⟨by rw [e]; simpa [props] using g1, by rw [e, g3]; simpa using ht⟩

end PropSpec

/- Nano/Lexer/HoleSound: the `_` step `C.t80` (Nano/Lexer/Dsg.lean) meets its specification `DsSpec.holes`, and with
`tF_sound` (WildSound.lean: stages 1-7) the whole stage meets `DsSpec.ds`: `t10_sound : C.t10 t ≠ [] → DsSpec.ds t = some (C.t10 t)`.
Testing/notes/LEX_KEYWORDS.md. -/
import Nano.Lexer.WildSound
import Nano.Lexer.NameSound
import Nano.Lexer.AscSound
import Nano.Lexer.PropSound
namespace DsSpec
open C

/-- `_` is overwritten in place: the words before `i + 4` and after -/
theorem set_hole {t : List UInt64} {i : Nat} (h : t.drop i = WILD ++ t.drop (i + 4)) (hi : i + 4 ≤ t.length) :
    (t.set (i + 2) 35).take (i + 4) = t.take i ++ HOLE ∧ (t.set (i + 2) 35).drop (i + 4) = t.drop (i + 4) := by
  have e : t = t.take i ++ (WILD ++ t.drop (i + 4)) := by rw [← h]; simp
  have hl : (t.take i).length = i := by simp; omega
  have e2 : t.set (i + 2) 35 = (t.take i ++ HOLE) ++ t.drop (i + 4) := by
    conv => lhs; rw [e]
    rw [List.set_append_right _ _ (by omega), hl]; simp [WILD, HOLE]
  have h4 : (t.take i ++ HOLE).length = i + 4 := by simp only [List.length_append, hl]; rfl
  constructor
  · rw [e2, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [e2]; exact List.drop_left' h4

theorem t80_sound : ∀ (n : Nat) (t : Buf) (i p : UInt64) (f : Nat), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t80 n t i p ≠ [] →
    ∃ out, holes f (t.drop i.toNat) p.toNat = some out ∧ t80 n t i p = t.take i.toNat ++ out
  | 0, _, _, _, _, _, _, _, h => by simp [t80, bnew] at h
  | n + 1, t, i, p, f, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t80, ite_eq_right hlt]
      exact ⟨[], by rw [this]; simp [holes], by rw [this]; simp⟩
    have hl := (lt_bsize ht).1 hlt
    simp only [t80, ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (bT e')] at h; exact h rfl
    rw [ite_eq_right (bN c1)] at h ⊢
    obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
    have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
      fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
    rw [t4_eq t i _ ht e1 e2] at h ⊢
    have hsl := slice_app (t := t) (Nat.le_of_lt e1)
    have hln := slice_len (t := t) (Nat.le_of_lt e1) e2
    generalize t0 t i = E at *
    generalize slice t i.toNat E.toNat = A at *
    have e3' := e3
    rw [drop_cons' hl] at e3' ⊢
    simp only [holes, e3', Option.bind_some]
    by_cases hw : A = WILD
    · subst hw
      have e4 : E.toNat = i.toNat + 4 := by simp [WILD] at hln; omega
      by_cases hp : p = 1
      · subst hp
        simp only [ite_true, b11] at h ⊢
        have hj2 : (i + 2).toNat = i.toNat + 2 := add2 (by omega)
        have hst : bset t (i + 2) 35 = t.set (i.toNat + 2) 35 := by simp [bset, hj2]
        obtain ⟨s1, s2⟩ := set_hole (t := t) (i := i.toNat) (by rw [← e4]; exact hsl) (by omega)
        have hsz : (bset t (i + 2) 35).length = t.length := by rw [hst]; simp
        obtain ⟨out, g1, g2⟩ := t80_sound n (bset t (i + 2) 35) E 1 f (by omega) (by omega) (by omega) h
        rw [hst, e4, s2, ← e4] at g1
        refine ⟨HOLE ++ out, ?_, ?_⟩
        · rw [show (1 : UInt64).toNat = 1 from rfl] at g1 ⊢
          rw [ite_eq_left rfl, g1]; rfl
        · rw [g2, hst, e4, s1]; simp
      · simp only [ite_true, b11, bF hp, Bool.false_eq_true, ite_false] at h
        exact absurd rfl h
    · simp only [hw, ite_false, b01, Bool.false_eq_true] at h ⊢
      obtain ⟨out, g1, g2⟩ := t80_sound n t E _ f ht e2 (by omega) h
      refine ⟨A ++ out, ?_, ?_⟩
      · rw [show zone A p.toNat = (if bget t i == 1 then 2 else if bget t i == 2 then 1 else if bget t i == 18 then 1
          else if bget t i == 9 then 0 else if bget t i == 19 then 0 else if p == 2 then 1 else p : UInt64).toNat by
            have hp2 : p.toNat = 2 ↔ p = 2 := by rw [← UInt64.toNat_inj]; rfl
            simp only [zone, single 1 (by decide) (by decide), single 2 (by decide) (by decide),
              single 18 (by decide) (by decide), single 9 (by decide) (by decide), single 19 (by decide) (by decide),
              beq_iff_eq, hp2]
            split
            · rfl
            by_cases a2 : bget t i = 2
            · simp [a2]
            by_cases a18 : bget t i = 18
            · simp [a18]
            by_cases a9 : bget t i = 9
            · simp [a9]
            by_cases a19 : bget t i = 19
            · simp [a19]
            simp only [a2, a18, a9, a19, or_self, ite_false]
            split <;> rfl]
        rw [g1]; rfl
      · rw [g2]
        have : t.take E.toNat = t.take i.toNat ++ A := by
          have h1 := List.take_append_drop E.toNat t
          have h2 := List.take_append_drop i.toNat t
          rw [hsl, ← List.append_assoc] at h2
          exact List.append_cancel_right (h1.trans h2.symm)
        rw [this, List.append_assoc]

/-- `holes` keeps the number of words -/
theorem holes_len : ∀ (f : Nat) (ts : List UInt64) (p : Nat) (o : List UInt64), holes f ts p = some o →
    o.length = ts.length
  | 0, _, _, _, h => by simp [holes] at h
  | f + 1, [], _, _, h => by simp only [holes] at h; cases h; rfl
  | f + 1, x :: xs, p, o, h => by
    simp only [holes] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    rw [splitTok_app hs]
    split at h
    · rename_i ha
      split at h
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        simp [holes_len f r 1 o' h1, ha, HOLE, WILD]
      · cases h
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [holes_len f r _ o' h1]

/-- a text without `_` is unchanged -/
theorem holes_noWild : ∀ (f : Nat) (ts : List UInt64) (p : Nat), noWild f ts = true → holes f ts p = some ts
  | 0, _, _, h => by simp [noWild] at h
  | f + 1, [], _, _ => rfl
  | f + 1, x :: xs, p, h => by
    simp only [noWild] at h
    split at h
    · cases h
    rename_i a r hs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [holes, hs, Option.bind_some]
    rw [ite_eq_right h.1, holes_noWild f r _ h.2, splitTok_app hs]; rfl

/-- the desugaring before the def-name check meets `dsN`, and its output is below 2^24 words -/
theorem t92_sound (t : Buf) (ht : t.length < 16777216) (h : t92 t ≠ []) :
    dsN t = some (t92 t) ∧ (t92 t).length < 16777216 := by
  unfold t92 at h ⊢
  have hF : t54 (t58 (t50 t)) ≠ [] := by
    intro e; rw [e, show t80 16777216 [] 0 0 = [] by simp [t80, bsize]] at h; exact h rfl
  obtain ⟨hm, hl⟩ := tF_sound t ht hF
  obtain ⟨out, g1, g2⟩ := t80_sound 16777216 (t54 (t58 (t50 t))) 0 0 ((t54 (t58 (t50 t))).length + 1) hl (by simp)
    (by simp) h
  have g1' : holes ((t54 (t58 (t50 t))).length + 1) (t54 (t58 (t50 t))) 0 = some out := by simpa using g1
  have e : t80 16777216 (t54 (t58 (t50 t))) 0 0 = out := by simpa using g2
  refine ⟨?_, ?_⟩
  · unfold dsN
    rw [hm, Option.bind_some, g1', e]
  · rw [e, holes_len _ _ _ _ g1']; exact hl

/-- **the desugar stage meets its specification**: if `C.t10` accepts a token buffer (below 2^24 words), its output is
the desugaring `ds` of the buffer: the propositional spellings (`PropSpec.t140_props`), `dsN` (`t92_sound`), the ascription stage (`t137_sound`), with no def named like a
root name (`NameSpec.j10_sound`) -/
theorem t10_sound (t : Buf) (ht : t.length < 16777216) (h : t10 t ≠ []) : ds t = some (t10 t) := by
  unfold t10 at h ⊢
  simp only at h ⊢
  by_cases hj : j10 (t137 (t92 (t140 16777216 t 0 0 0))) = 1
  · rw [ite_eq_left (by simp [hj])] at h ⊢
    have h92 : t92 (t140 16777216 t 0 0 0) ≠ [] := by
      intro e; rw [e] at h; exact h (by simp [t137, t133, bsize])
    have h140 : t140 16777216 t 0 0 0 ≠ [] := by
      intro e; rw [e] at h92; exact h92 (by decide)
    obtain ⟨hp, hl0⟩ := PropSpec.t140_props t ht h140
    obtain ⟨hm, hl⟩ := t92_sound _ hl0 h92
    obtain ⟨ha, hl2⟩ := t137_sound _ hl h
    unfold ds; rw [hp, Option.bind_some, hm, Option.bind_some, ha, Option.bind_some]
    unfold NameSpec.keep; rw [ite_eq_left (NameSpec.j10_sound _ (by omega) hj)]
  · rw [ite_eq_right (by simp [hj])] at h; exact absurd rfl h

end DsSpec

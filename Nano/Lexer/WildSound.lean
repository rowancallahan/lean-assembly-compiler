/- Nano/Lexer/WildSound: the wildcard step `C.t54` (Nano/Lexer/Dsg.lean) meets its specification `DsSpec.dsW`, and
with `t50_sound` (PipeSound.lean) and `t58_sound` (SwapSound.lean) the whole stage meets `DsSpec.ds`:
`t10_sound : C.t10 t ≠ [] → DsSpec.ds t = some (C.t10 t)`.  Testing/notes/FE_FUEL.md. -/
import Nano.Lexer.SwapSound
import Nano.Lexer.PipeSound
import Nano.Lexer.NameSound
namespace DsSpec
open C

/-! ### no wildcard (t51) -/

theorem t51_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t51 n t i = 1 → noWild f (t.drop i.toNat) = true
  | 0, _, _, _, _, _, _, h => by simp [t51] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t51] at h
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt] at h
      have hl := (lt_bsize ht).1 hlt
      have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
      rw [ite_eq_right (by simpa using c1)] at h
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      rw [t4_eq t i _ ht e1 e2] at h
      have nm : slice t i.toNat (t0 t i).toNat ≠ WILD := by
        intro e'; rw [ite_eq_left e'] at h; simp at h
      rw [ite_eq_right nm] at h
      simp only [show ¬ ((0 : UInt64) == 1) = true by decide] at h
      have IH := t51_sound n f t (t0 t i) ht e2 (by omega) h
      rw [drop_cons' hl]
      rw [drop_cons' hl] at e3
      simp only [noWild, e3, IH, Bool.and_true]
      simpa using nm
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noWild]

/-- on a text without `_`, a successful run of `wild` copies it -/
theorem wild_noWild : ∀ (f g : Nat) (ts : List UInt64) (p : Bool) (j : Nat) (out : List UInt64), noWild g ts = true →
    wild f ts p j = some out → out = ts
  | 0, _, _, _, _, _, _, h => by simp [wild] at h
  | f + 1, g, [], p, j, out, _, h => by
    simp only [wild] at h; cases h; rfl
  | f + 1, 0, _ :: _, _, _, _, hn, _ => by simp [noWild] at hn
  | f + 1, g + 1, x :: xs, p, j, out, hn, h => by
    simp only [noWild] at hn
    split at hn
    · cases hn
    rename_i a r hs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
    obtain ⟨hm, hr⟩ := hn
    have ea := splitTok_app hs
    simp only [wild, hs, Option.bind_some] at h
    have nw : ¬ (p = true ∧ a = WILD) := fun e => hm e.2
    rw [ite_eq_right nw] at h
    by_cases h18 : a = [18]
    · rw [ite_eq_left h18] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [wild_noWild f g r true 0 o' hr h1, ea, h18]; rfl
    rw [ite_eq_right h18] at h
    by_cases h19 : a = [19]
    · rw [ite_eq_left h19] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [wild_noWild f g r false 0 o' hr h1, ea, h19]; rfl
    rw [ite_eq_right h19] at h
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [wild_noWild f g r p j o' hr h1, ea]

/-! ### the dollar signs (t52) -/

theorem dollars_len : ∀ (j : Nat), (dollars j).length = 2 * j + 1
  | 0 => rfl
  | j + 1 => by simp only [dollars, List.length_cons, dollars_len j]; omega

theorem t52_eq : ∀ (n : Nat) (j : UInt64) (o : Buf), j.toNat ≤ n → t52 n j o ++ [0] = o ++ dollars j.toNat
  | 0, j, o, h => by
    have : j.toNat = 0 := by omega
    rw [this]; simp [t52, dollars]
  | n + 1, j, o, h => by
    simp only [t52]
    by_cases h0 : j = 0
    · subst h0; simp [dollars]
    · rw [ite_eq_right (bN h0)]
      have hp : 0 < j.toNat := by
        rcases Nat.eq_zero_or_pos j.toNat with e | e
        · exact absurd (UInt64.toNat_inj.1 (by simpa using e)) h0
        · exact e
      have hj : (j - 1).toNat = j.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
      rw [t52_eq n (j - 1) _ (by omega), hj]
      obtain ⟨m, hm⟩ : ∃ m, j.toNat = m + 1 := ⟨j.toNat - 1, by omega⟩
      rw [hm]; simp [dollars, bpush]

/-! ### the wildcards of fuel clauses (t53) -/

theorem t53_sound : ∀ (n : Nat) (t : Buf) (i p j : UInt64) (o : Buf) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f → (p = 0 ∨ p = 1) → j.toNat ≤ i.toNat →
    t53 n t i p j o ≠ [] →
    ∃ out, wild f (t.drop i.toNat) (p == 1) j.toNat = some out ∧ t53 n t i p j o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [t53, bnew] at h
  | n + 1, t, i, p, j, o, f, ht, hi, hf, hp, hj, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t53, ite_eq_right hlt]
      exact ⟨[], by rw [this]; simp [wild], by simp⟩
    have hl := (lt_bsize ht).1 hlt
    simp only [t53, ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by
      intro e'; simp only [e', beq_self_eq_true, ite_true, ite_true] at h; exact h rfl
    simp only [bF c1, Bool.false_eq_true, ite_false, ite_false] at h ⊢
    obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
    have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
      fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
    rw [t4_eq t i _ ht e1 e2] at h ⊢
    generalize hE : t0 t i = E at *
    generalize hA : slice t i.toNat E.toNat = A at *
    have e3' := e3
    rw [drop_cons' hl] at e3' ⊢
    simp only [wild, e3', Option.bind_some]
    by_cases k18 : bget t i = 18
    · have a18 : A = [18] := (single 18 (by decide) (by decide)).2 k18
      simp only [bT k18, ite_true, ite_true, a18] at h ⊢
      obtain ⟨out, g1, g2⟩ := t53_sound n t E 1 0 _ f ht e2 (by omega) (.inr rfl) (by simp) h
      refine ⟨_, by simp only [b11, UInt64.toNat_zero] at g1; rw [g1]; rfl, ?_⟩
      rw [g2]; simp [bpush]
    have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
    simp only [bF k18, Bool.false_eq_true, ite_false, ite_false, nA18] at h ⊢
    by_cases k19 : bget t i = 19
    · have a19 : A = [19] := (single 19 (by decide) (by decide)).2 k19
      simp only [bT k19, ite_true, ite_true, a19] at h ⊢
      obtain ⟨out, g1, g2⟩ := t53_sound n t E 0 0 _ f ht e2 (by omega) (.inl rfl) (by simp) h
      refine ⟨_, by simp only [b01, UInt64.toNat_zero] at g1; rw [g1]; rfl, ?_⟩
      rw [g2]; simp [bpush]
    have nA19 : A ≠ [19] := fun e' => k19 ((single 19 (by decide) (by decide)).1 e')
    simp only [bF k19, Bool.false_eq_true, ite_false, ite_false, nA19] at h ⊢
    -- the copy step: continue at E with the token copied
    have copyIH : t53 n t E p j (t6 16777216 t i E o) ≠ [] →
        ∃ out, (wild f (t.drop E.toNat) (p == 1) j.toNat).map (A ++ ·) = some out ∧
          t53 n t E p j (t6 16777216 t i E o) = o ++ out := by
      intro hn'
      obtain ⟨out, h1, h2⟩ := t53_sound n t E p j _ f ht e2 (by omega) hp (by omega) hn'
      refine ⟨A ++ out, by rw [h1]; rfl, ?_⟩
      rw [h2, t6_eq _ t _ _ _ ht e2 (by omega) (by omega), hA]; simp
    rcases hp with rfl | rfl
    · simp only [b01, Bool.false_eq_true, ite_false, ite_false, false_and] at h ⊢
      exact copyIH h
    simp only [b11, ite_true, ite_true, true_and] at h ⊢
    by_cases hw : A = WILD
    · simp only [hw, ite_true, ite_true, b11] at h ⊢
      have e4 : E.toNat = i.toNat + 4 := by
        have := congrArg List.length hA
        rw [slice_len (Nat.le_of_lt e1) e2, hw] at this
        simp [WILD] at this; omega
      have hj1 : (j + 1).toNat = j.toNat + 1 := add1 (by omega)
      have hj2 : (j + 2).toNat = j.toNat + 2 := add2 (by omega)
      obtain ⟨out, g1, g2⟩ := t53_sound n t E 1 (j + 1) _ f ht e2 (by omega) (.inr rfl) (by omega) h
      refine ⟨_, by simp only [b11, hj1] at g1; rw [g1]; rfl, ?_⟩
      rw [g2]
      have := t52_eq 16777216 (j + 2) (bpush o 14) (by omega)
      simp only [bpush] at this ⊢
      rw [this, hj2]; simp [wname]
    · simp only [hw, ite_false, ite_false, b01, Bool.false_eq_true] at h ⊢
      exact copyIH h

/-! ### the wildcard step (t54) and the whole stage (t10) -/

/-- the words `wild` writes: at most `c` per input word, when every wildcard binder it writes has at most `c` words -/
theorem wild_len (c : Nat) : ∀ (f : Nat) (ts : List UInt64) (p : Bool) (j : Nat) (out : List UInt64),
    2 * (j + ts.length) + 6 ≤ c → wild f ts p j = some out → out.length ≤ ts.length * c
  | 0, _, _, _, _, _, h => by simp [wild] at h
  | f + 1, [], p, j, out, _, h => by simp only [wild] at h; cases h; simp
  | f + 1, x :: xs, p, j, out, hc, h => by
    simp only [wild] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have ea := splitTok_app hs
    have la := splitTok_len hs
    have el : (x :: xs).length = a.length + r.length := by rw [ea]; simp
    rw [el] at hc ⊢
    rw [Nat.add_mul]
    have hac : a.length ≤ a.length * c := Nat.le_mul_of_pos_right _ (by omega)
    have hcc : c ≤ a.length * c := Nat.le_mul_of_pos_left _ (by omega)
    by_cases h18 : a = [18]
    · rw [ite_eq_left h18] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := wild_len c f r true 0 o' (by omega) h1
      subst h18; simp at hac ⊢; omega
    rw [ite_eq_right h18] at h
    by_cases h19 : a = [19]
    · rw [ite_eq_left h19] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := wild_len c f r false 0 o' (by omega) h1
      subst h19; simp at hac ⊢; omega
    rw [ite_eq_right h19] at h
    by_cases hw : p = true ∧ a = WILD
    · rw [ite_eq_left hw] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have la4 : a.length = 4 := by rw [hw.2]; rfl
      have := wild_len c f r true (j + 1) o' (by omega) h1
      simp only [List.length_append, wname, List.length_cons, dollars_len]
      omega
    · rw [ite_eq_right hw] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := wild_len c f r p j o' (by omega) h1
      simp only [List.length_append]
      omega

theorem t54_sound (t : Buf) (ht : t.length < 16777216) (h : t54 t ≠ []) : dsW t = some (t54 t) := by
  unfold t54 at h ⊢
  unfold dsW
  by_cases h31 : t51 16777216 t 0 = 1
  · rw [ite_eq_left (bT h31)]
    have := t51_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h31
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [ite_eq_left this]
  simp only [bF h31, Bool.false_eq_true, ite_false, ite_false] at h ⊢
  have hne : t53 16777216 t 0 0 0 bnew ≠ [] := by
    intro e; rw [e] at h; simp [bsize] at h
  obtain ⟨out, g1, g2⟩ := t53_sound 16777216 t 0 0 0 bnew (t.length + 1) ht (by simp) (by simp) (.inl rfl) (by simp) hne
  simp only [UInt64.toNat_zero, List.drop_zero, b01] at g1
  rw [g2] at h ⊢
  simp only [bnew, List.nil_append] at h ⊢
  have hl := wild_len (2 * t.length + 6) _ _ _ _ _ (by omega) g1
  have hl2 : out.length < 2 ^ 60 := by
    have : t.length * (2 * t.length + 6) ≤ 16777216 * (2 * 16777216 + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hO : bsize out < 16777216 := by
    cases Decidable.em (bsize out < 16777216) with
    | inl e => exact e
    | inr e => simp only [e, ite_false, ite_false] at h; exact absurd rfl h
  have hO' : out.length < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt] at hO; simp [bsize] at hO; omega
  simp only [hO, ite_true, ite_true]
  by_cases hm : noWild (t.length + 1) t = true
  · rw [ite_eq_left hm, wild_noWild _ _ t false 0 out hm g1]
  · rw [ite_eq_right hm, g1]; simp [hO']

/-- the match desugaring gives fewer than 2^24 words -/
theorem ds0_len {ts o : List UInt64} (h : ds0 ts = some o) : o.length < 2 ^ 24 := by
  unfold ds0 at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; assumption
    · split at h
      · cases h
      obtain ⟨o', -, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · cases h2; assumption
      · cases h2
  · cases h

theorem t54_nil : t54 [] = [] := by simp [t54, t51, bsize]

/-- **the desugar stage meets its specification** -/
theorem t80_sound (t : Buf) (ht : t.length < 16777216) (h : t80 t ≠ []) : dsN t = some (t80 t) := by
  unfold t80 at h ⊢
  have h38 : t58 (t50 t) ≠ [] := by intro e; rw [e, t54_nil] at h; exact h rfl
  have h30 : t50 t ≠ [] := by intro e; rw [e, t58_nil] at h38; exact h38 rfl
  have hm := t50_sound t ht h30
  obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.1 (by unfold dsM at hm; exact hm)
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨c', -, hc'⟩ := Option.bind_eq_some_iff.1 hc
  have l30 := ds0_len hc'
  have hs := t58_sound _ (by omega) h38
  have l38 := dsS_len hs
  unfold dsN
  rw [hm, Option.bind_some, hs, Option.bind_some]
  exact t54_sound _ (by omega) h

theorem dsN_len {ts o : List UInt64} (h : dsN ts = some o) : o.length < 2 ^ 24 := by
  unfold dsN at h
  obtain ⟨b, hb, hw⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.1 hb
  unfold dsM at ha
  obtain ⟨f, -, hf⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨c2, -, hc2⟩ := Option.bind_eq_some_iff.1 hc
  have l1 := ds0_len hc2
  have l2 := dsS_len hs
  unfold dsW at hw
  split at hw
  · cases hw; omega
  · obtain ⟨o', -, ho⟩ := Option.bind_eq_some_iff.1 hw
    split at ho <;> cases ho
    assumption

/-- **the desugaring stage is sound**: if `C.t10` accepts a token buffer (below 2^24 words), its output is the
desugaring `ds` of the buffer: `dsN` (`t80_sound`), with no def named like a root name (`NameSpec.j10_sound`) -/
theorem t10_sound (t : Buf) (ht : t.length < 16777216) (h : t10 t ≠ []) : ds t = some (t10 t) := by
  unfold t10 at h ⊢
  simp only at h ⊢
  by_cases hj : j10 (t80 t) = 1
  · rw [ite_eq_left (by simp [hj])] at h ⊢
    have hm := t80_sound t ht h
    have hl : (t80 t).length < 2 ^ 24 := dsN_len hm
    unfold ds; rw [hm, Option.bind_some]
    unfold NameSpec.keep; rw [ite_eq_left (NameSpec.j10_sound _ (by omega) hj)]
  · rw [ite_eq_right (by simp [hj])] at h; exact absurd rfl h

end DsSpec

/- Nano/Lexer/SmlSound8: the code of the small forms (Nano/Lexer/Sml4.lean) against `SmlSpec`, part 8: the tuple types of a text (`t537_sound`). -/
import Nano.Lexer.SmlSound7
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t w : Buf}

/-! ### a declaration -/
/-- what the last words say: no type -/
theorem ty_none (T : t.length < 16777216) {e j h : UInt64} (he : e.toNat ≤ t.length) {L : List W} {tb : Tab} (hi : TokIn t e j L) (ht : Tks L) (hw : w.length < 2 ^ 60) (hw0 : 0 < w.length) (hr : RT w h tb.reverse)
    (hx : ty (2 * L.length + 2) true tb L = none) (hne : t528 16777216 t e j w h 0 (bsize w) 0 ≠ []) :
    ∃ X, t528 16777216 t e j w h 0 (bsize w) 0 = w ++ X ++ [0] ∧ (w ++ X).length < 2 ^ 60 := by
  have z := szN (w := w) (by omega)
  have := ty_ok T he (2 * L.length + 2) true L tb 16777216 j h 0 (bsize w) w [] hi ht hw hw0 hr (by rw [ite_eq_left rfl]; omega) (by omega) (by rw [z]; unfold slice; simp) (fun _ => rfl) (fun x => absurd rfl x) hne
  rw [hx] at this; exact this
/-- a type: its words, the place behind it, the table -/
theorem ty_some (T : t.length < 16777216) {e j h : UInt64} (he : e.toNat ≤ t.length) {L : List W} {tb : Tab} (hi : TokIn t e j L) (ht : Tks L) (hw : w.length < 2 ^ 60) (hw0 : 0 < w.length) (hr : RT w h tb.reverse)
    {A r : List W} {T1 : Tab} (hx : ty (2 * L.length + 2) true tb L = some (A, T1, r)) (hne : t528 16777216 t e j w h 0 (bsize w) 0 ≠ []) :
    ∃ X h' c i, t528 16777216 t e j w h 0 (bsize w) 0 = w ++ X ++ [h', c, i] ∧ (w ++ X).length < 2 ^ 60 ∧ RT (w ++ X) h' T1.reverse ∧ TokIn t e i r ∧ c.toNat ≤ (w ++ X).length ∧
      slice (w ++ X) c.toNat (w ++ X).length = A.flatten ∧ i ≠ 0 ∧ Tks A ∧ Tks r ∧ r.length < L.length := by
  have z := szN (w := w) (by omega)
  have := ty_ok T he (2 * L.length + 2) true L tb 16777216 j h 0 (bsize w) w [] hi ht hw hw0 hr (by rw [ite_eq_left rfl]; omega) (by omega) (by rw [z]; unfold slice; simp) (fun _ => rfl) (fun x => absurd rfl x) hne
  rw [hx] at this
  obtain ⟨⟨n', X, h', c', i', g1, g2, g3, g4, g5, g6, gi⟩, hA, -, hr1, hl1, h16⟩ := this
  rw [g1] at hne ⊢
  obtain ⟨L2, m, rfl⟩ := gd g2 hne
  rw [s_end L2 (mt (hd_eq T g4 (c := 16) (by decide) (by decide) (by decide)).1 (h16 rfl))]
  exact ⟨X, h', c', i', rfl, g2, g3, g4, g5, by simpa using g6, gi, hA, hr1, hl1⟩

theorem last3 {Y : Buf} {a b c : UInt64} (L : (Y ++ [a, b, c]).length < 16777216) : bget (Y ++ [a, b, c]) (bsize (Y ++ [a, b, c]) - 1) = c ∧ bget (Y ++ [a, b, c]) (bsize (Y ++ [a, b, c]) - 2) = b ∧
    bget (Y ++ [a, b, c]) (bsize (Y ++ [a, b, c]) - 3) = a ∧ (bsize (Y ++ [a, b, c]) - 3).toNat = Y.length := by
  have z := szN (w := Y ++ [a, b, c]) (by omega)
  have l : (Y ++ [a, b, c]).length = Y.length + 3 := by simp
  have s : ∀ k : UInt64, k.toNat ≤ 3 → (bsize (Y ++ [a, b, c]) - k).toNat = Y.length + 3 - k.toNat := fun k hk => by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), z, l]
  refine ⟨?_, ?_, ?_, s 3 (by decide)⟩
  · rw [bget_at (j := 2) (s 1 (by decide))]; rfl
  · rw [bget_at (j := 1) (s 2 (by decide))]; rfl
  · rw [bget_at (j := 0) (s 3 (by decide))]; rfl
theorem last1 {Y : Buf} {a : UInt64} (L : (Y ++ [a]).length < 16777216) : bget (Y ++ [a]) (bsize (Y ++ [a]) - 1) = a := by
  have z := szN (w := Y ++ [a]) (by omega)
  rw [bget_at (j := 0) (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [z]; simp)), z]; simp)]; rfl

theorem t530_ok (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (L : List W) (i h : UInt64) (w o : Buf) (tb : Tab), TokIn t e i L → Tks L → w.length < 2 ^ 60 → 0 < w.length → RT w h tb.reverse →
    L.length ≤ f → (t530 n t e i w h o).2.1 ≠ [] →
    ∃ w' h', t530 n t e i w h o = (o ++ (tys f tb L).1.flatten, w', h') ∧ w'.length < 2 ^ 60 ∧ 0 < w'.length ∧ RT w' h' (tys f tb L).2.reverse ∧ Tks (tys f tb L).1 ∧ (tys f tb L).1.flatten.length ≤ 2 ^ 25 * L.length
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, [], i, h, w, o, tb, hi, _, hw, hw0, hr, _, _ => by
    have hi : i = e := hi
    subst hi
    have e0 : tys f tb [] = ([], tb) := by cases f <;> rfl
    rw [t530, ite_eq_right (UInt64.lt_irrefl i), e0]; exact ⟨w, h, by simp, hw, hw0, hr, tks_nil, by simp⟩
  | n + 1, 0, a :: L, _, _, _, _, _, _, _, _, _, _, hf, _ => by simp at hf
  | n + 1, f + 1, a :: L, i, h, w, o, tb, hi, ht, hw, hw0, hr, hf, hne => by
    obtain ⟨ta, tl⟩ := tks_cons.1 ht
    have h1 := hi.2.2.2.2
    simp only [List.length_cons] at hf
    rw [t530, ite_eq_left hi.lt] at hne ⊢; dsimp only at hne ⊢
    rw [tok_cp T hi] at hne ⊢
    have cc : ((if bget t i == 8 then k1 else if bget t i == 17 then 1 else 0) == 1) = true ↔ (a = [8] ∨ a = [17]) := by
      rw [hi.one T 8 (by decide) (by decide), hi.one T 17 (by decide) (by decide)]
      by_cases x : bget t i = 8
      · simp [x, k1]
      · by_cases y : bget t i = 17 <;> simp [x, y]
    have al : a.length < 16777216 := by rw [hi.2.2.2.1, slice_len (by have := hi.2.1; omega) hi.2.2.1]; have := hi.2.2.1; omega
    simp only [List.length_cons]
    -- the token alone
    have alone : ∀ (w1 : Buf), w1.length < 2 ^ 60 → 0 < w1.length → RT w1 h tb.reverse → (t530 n t e (t0 t i) w1 h (o ++ a)).2.1 ≠ [] →
        ∃ w' h', t530 n t e (t0 t i) w1 h (o ++ a) = (o ++ (a :: (tys f tb L).1).flatten, w', h') ∧ w'.length < 2 ^ 60 ∧ 0 < w'.length ∧ RT w' h' (tys f tb L).2.reverse ∧ Tks (a :: (tys f tb L).1) ∧ (a :: (tys f tb L).1).flatten.length ≤ 2 ^ 25 * (L.length + 1) := by
      intro w1 q1 q2 q3 q4
      obtain ⟨w', h', p1, p2, p3, p4, p5, p6⟩ := t530_ok T he n f L _ h w1 _ tb h1 tl q1 q2 q3 (by omega) q4
      exact ⟨w', h', by rw [p1]; simp, p2, p3, p4, tks_cons.2 ⟨ta, p5⟩, by rw [List.flatten_cons, List.length_append]; omega⟩
    rw [tys]
    by_cases c : ¬ (a = [8] ∨ a = [17])
    · rw [ite_eq_right (mt cc.1 c)] at hne ⊢
      rw [ite_eq_right c]
      exact alone w hw hw0 hr hne
    have c := Decidable.not_not.1 c
    rw [ite_eq_left (cc.2 c)] at hne ⊢
    rw [ite_eq_left c]
    -- the guard
    have g : t528 16777216 t e (t0 t i) w h 0 (bsize w) 0 ≠ [] ∧ bsize (t528 16777216 t e (t0 t i) w h 0 (bsize w) 0) < 16777216 ∧
        ¬ ((if bsize (t528 16777216 t e (t0 t i) w h 0 (bsize w) 0) < 16777216 then bsize (t528 16777216 t e (t0 t i) w h 0 (bsize w) 0) else 0) == 0) = true := by
      by_cases x : ((if bsize (t528 16777216 t e (t0 t i) w h 0 (bsize w) 0) < 16777216 then bsize (t528 16777216 t e (t0 t i) w h 0 (bsize w) 0) else 0) == 0) = true
      · rw [ite_eq_left x] at hne; exact absurd rfl hne
      · refine ⟨fun y => x (by rw [y]; rfl), ?_, x⟩
        by_cases y : bsize (t528 16777216 t e (t0 t i) w h 0 (bsize w) 0) < 16777216
        · exact y
        · rw [ite_eq_right y] at x; exact absurd rfl x
    obtain ⟨g1, g2, g3⟩ := g
    rw [ite_eq_right g3] at hne ⊢
    cases hx : ty (2 * L.length + 2) true tb L with
    | none =>
      obtain ⟨X, x1, x2⟩ := ty_none T he h1 tl hw hw0 hr hx g1
      rw [x1] at hne g2 ⊢
      have l1 : (w ++ X ++ [0]).length < 2 ^ 63 := by rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
      have l2 : (w ++ X ++ [0]).length < 16777216 := by have := UInt64.lt_iff_toNat_lt.1 g2; rw [szN l1] at this; exact this
      rw [last1 l2, ite_eq_left (by rfl)] at hne ⊢
      exact alone _ (by omega) (by simp; omega) (by rw [List.append_assoc]; exact hr.app _ (by omega)) hne
    | some v =>
      obtain ⟨A, T1, r⟩ := v
      obtain ⟨X, h', c', i', x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := ty_some T he h1 tl hw hw0 hr hx g1
      rw [x1] at hne g2 ⊢
      have l1 : (w ++ X ++ [h', c', i']).length < 2 ^ 63 := by rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
      have l2 : (w ++ X ++ [h', c', i']).length < 16777216 := by have := UInt64.lt_iff_toNat_lt.1 g2; rw [szN l1] at this; exact this
      obtain ⟨y1, y2, y3, y4⟩ := last3 l2
      have l3 : (w ++ X).length ≤ (w ++ X ++ [h', c', i']).length := by simp
      rw [y1, y2, y3, ite_eq_right (by simpa using x7), t6_eq _ _ _ _ _ l2 (by rw [y4]; exact l3) (by rw [y4]; exact x5) (by rw [y4]; omega), y4, slice_old (Nat.le_refl _), x6] at hne ⊢
      obtain ⟨w', h2, p1, p2, p3, p4, p5, p6⟩ := t530_ok T he n f r i' h' _ _ T1 x4 x9 (by omega) (by simp; omega) (x3.app _ (by omega)) (by omega) hne
      exact ⟨w', h2, by rw [p1]; simp, p2, p3, p4, by simp only [List.cons_append, tks_cons, tks_app]; exact ⟨ta, x8, p5⟩, by
        have Al : A.flatten.length ≤ (w ++ X).length := by rw [← x6]; unfold slice; simp
        simp only [List.cons_append, List.flatten_cons, List.flatten_append, List.length_append] at Al l2 ⊢; omega⟩

/-- the next declaration -/
def notDecl (a : W) : Bool := !DECL.contains a
theorem t531_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L : List W) (i : UInt64), TokIn t e i L → L.length < n →
    TokIn t (t531 n t e i) i (L.takeWhile notDecl) ∧ TokIn t e (t531 n t e i) (L.dropWhile notDecl)
  | 0, _, _, _, h => by omega
  | n + 1, [], i, h, _ => by have h : i = e := h; subst h; rw [t531, ite_eq_right (UInt64.lt_irrefl i)]; exact ⟨rfl, rfl⟩
  | n + 1, a :: L, i, h, hn => by
    have cc : ((if bget t i == 1 then k1 else if bget t i == 105 then k1 else if bget t i == 107 then 1 else 0) == 1) = true ↔ ¬ notDecl a = true := by
      unfold notDecl; simp only [DECL, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq]
      rw [h.one T 1 (by decide) (by decide), h.one T 105 (by decide) (by decide), h.one T 107 (by decide) (by decide)]
      by_cases x : bget t i = 1; · simp [x, k1]
      by_cases y : bget t i = 105; · simp [y, k1]
      by_cases z : bget t i = 107 <;> simp [x, y, z]
    rw [t531, ite_eq_left h.lt]
    by_cases c : notDecl a = true
    · rw [ite_eq_right (fun x => cc.1 x c), List.takeWhile_cons_of_pos c, List.dropWhile_cons_of_pos c]
      obtain ⟨h1, h2⟩ := t531_sound T n L _ h.2.2.2.2 (by simp at hn; omega)
      exact ⟨consm h h1, h2⟩
    · rw [ite_eq_left (cc.2 c), List.takeWhile_cons_of_neg c, List.dropWhile_cons_of_neg c]; exact ⟨rfl, h⟩

/-! ### the structures -/
theorem t532_sound (L : w.length < 16777216) : ∀ (T : Tab) (n : Nat) (h j : UInt64), RT w h T → T.length < n → j ≠ 0 →
    match T.reverse[j.toNat - 1]? with
    | some (A, B) => t532 n w h j ≠ 0 ∧ Rg w (bget w (t532 n w h j + 2)) (bget w (t532 n w h j + 3)) A.flatten ∧ Rg w (bget w (t532 n w h j + 4)) (bget w (t532 n w h j + 5)) B.flatten
    | none => t532 n w h j = 0
  | _, 0, _, _, _, h, _ => by omega
  | [], n + 1, h, j, r, _, _ => by have r : h = 0 := r; subst r; rw [t532, ite_eq_left (by rfl)]; rfl
  | (A, B) :: T, n + 1, h, j, r, hn, j0 => by
    have j1 : 1 ≤ j.toNat := by rcases Nat.eq_zero_or_pos j.toNat with x | x; exact absurd (UInt64.toNat_inj.1 x) j0; exact x
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := r
    have ih := t532_sound L T n _ j h8 (by simp at hn; omega) j0
    rw [t532, ite_eq_right (by simpa using h0), List.reverse_cons]
    by_cases c : bget w (h + 1) = j
    · rw [ite_eq_left (bT c)]
      rw [c] at h2
      rw [List.getElem?_append_right (by simp; omega), show j.toNat - 1 - T.reverse.length = 0 by simp; omega]
      exact ⟨h0, h3, h4⟩
    · rw [ite_eq_right (by simpa using c)]
      have c' : j.toNat ≠ T.length + 1 := fun x => c (UInt64.toNat_inj.1 (by rw [h2, x]))
      by_cases y : j.toNat - 1 < T.reverse.length
      · rw [List.getElem?_append_left y]; exact ih
      · rw [List.length_reverse] at y
        rw [List.getElem?_eq_none (by simp; omega)] at ih
        rw [List.getElem?_eq_none (by simp; omega)]; exact ih

theorem fa_eq (o : W) : t260 6 8315200602638 o = o ++ FA := by simp [t260, t26, bpush, FA]
theorem fb_eq (o : W) : t260 6 8383920079374 o = o ++ FB := by simp [t260, t26, bpush, FB]
theorem strs_step (T : Tab) (i : Nat) : strs T i = match T[i]? with | some (A, B) => [[105], tn i, [106], FA, [8]] ++ A ++ [FB, [8]] ++ B ++ strs T (i + 1) | none => [] := by
  unfold strs
  cases h : T[i]? with
  | none => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl
  | some p =>
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.drop_eq_getElem_cons (by simpa using hl), List.flatMap_cons]
    simp [e]
theorem t533_sound (L : w.length < 16777216) {T : Tab} {h : UInt64} (r : RT w h T) : ∀ (n : Nat) (j : UInt64) (o : Buf), j ≠ 0 → T.length + 2 - j.toNat ≤ n → T.length + 1 < 2 ^ 62 → t533 n w h j o = o ++ (strs T.reverse (j.toNat - 1)).flatten
  | 0, j, o, _, hn, _ => by
    rw [strs_step, List.getElem?_eq_none (by simp; omega)]; simp [t533]
  | n + 1, j, o, j0, hn, hT => by
    have j1 : 1 ≤ j.toNat := by rcases Nat.eq_zero_or_pos j.toNat with x | x; exact absurd (UInt64.toNat_inj.1 x) j0; exact x
    have q := t532_sound L T 16777216 h j r (by have := r.len; omega) j0
    rw [t533]; dsimp only
    rw [strs_step]
    cases hx : T.reverse[j.toNat - 1]? with
    | none => rw [hx] at q; have q : t532 16777216 w h j = 0 := q; rw [q, ite_eq_left (by rfl)]; simp
    | some v =>
      obtain ⟨A, B⟩ := v
      rw [hx] at q
      obtain ⟨q0, q1, q2⟩ := q
      have jl : j.toNat - 1 < T.length := by have := (List.getElem?_eq_some_iff.1 hx).1; simpa using this
      have rl := r.len
      have e1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have c1 := fun o => t6_eq 16777216 w _ _ o L q1.2.1 q1.1 (by have := q1.2.1; omega)
      have c2 := fun o => t6_eq 16777216 w _ _ o L q2.2.1 q2.1 (by have := q2.2.1; omega)
      rw [ite_eq_right (by simpa using q0), t533_sound L r n (j + 1) _ (fun y => by rw [y] at e1; simp at e1) (by omega) hT, c2, q2.2.2, c1, q1.2.2, fa_eq, fb_eq, t527_eq (k := j.toNat - 1) (by omega) (by omega), e1]
      simp [t26, bpush]
      congr 3; try omega

theorem strs_tks {T : Tab} (h : ∀ p ∈ T, Tks p.1 ∧ Tks p.2) (i : Nat) : Tks (strs T i) := by
  have fa : TkW FA := fun r => by simp [FA, splitTok, identTok]
  have fb : TkW FB := fun r => by simp [FB, splitTok, identTok]
  have o := fun (c : UInt64) (h1 : c ≠ 5) (h2 : c ≠ 14) => tkW_one h1 h2
  intro a ha
  unfold strs at ha
  simp only [List.mem_flatMap] at ha
  obtain ⟨⟨⟨A, B⟩, k⟩, h1, h2⟩ := ha
  have h3 := h _ (List.fst_mem_of_mem_zipIdx (List.mem_of_mem_drop h1))
  have : Tks ([[105], tn k, [106], FA, [8]] ++ A ++ [FB, [8]] ++ B) := by
    simp only [tks_app, tks_cons]
    exact ⟨⟨⟨⟨o 105 (by decide) (by decide), tk_tn k, o 106 (by decide) (by decide), fa, o 8 (by decide) (by decide), tks_nil⟩, h3.1⟩, fb, o 8 (by decide) (by decide), tks_nil⟩, h3.2⟩
  exact this a h2
theorem RT.tks : ∀ {T : Tab} {h : UInt64}, RT w h T → ∀ p ∈ T, Tks p.1 ∧ Tks p.2
  | [], _, _, p, hp => by cases hp
  | (A, B) :: T, h, ⟨_, _, _, _, _, h5, h6, _, h8⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨h5, h6⟩
    · exact h8.tks p hp
theorem RT.small {T : Tab} {h : UInt64} (r : RT w h T) (hT : w.length < 2 ^ 60) : T.length + 1 < 2 ^ 62 := by have := r.len; omega

/-- a whole buffer -/
theorem cp_all {d : Buf} (L : d.length < 16777216) (o : Buf) : t6 16777216 d 0 (bsize d) o = o ++ d := by
  have dz := szN (w := d) (by omega)
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [t6_eq 16777216 d 0 (bsize d) o L (by omega) (by omega) (by omega), dz, z]; unfold slice; rw [List.drop_zero, Nat.sub_zero, List.take_length]

theorem RT.sz : ∀ {T : Tab} {h : UInt64}, RT w h T → ∀ p ∈ T, p.1.flatten.length ≤ w.length ∧ p.2.flatten.length ≤ w.length
  | [], _, _, p, hp => by cases hp
  | (A, B) :: T, h, ⟨_, _, _, h3, h4, _, _, _, h8⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · dsimp only; rw [← h3.2.2, ← h4.2.2]; simp [slice]; omega
    · exact h8.sz p hp
theorem sum_len {α : Type} (g : α → List W) (K : Nat) : ∀ (l : List α), (∀ a ∈ l, (g a).flatten.length ≤ K) → (l.flatMap g).flatten.length ≤ l.length * K
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp); have h2 := sum_len g K l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons, List.flatten_append, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem tn_sz (k : Nat) : (tn k).length = 2 * k + 6 := by simp [tn, T0]; omega
theorem strs_len {T : Tab} {K : Nat} (h : ∀ p ∈ T, p.1.flatten.length ≤ K ∧ p.2.flatten.length ≤ K) (i : Nat) : (strs T i).flatten.length ≤ T.length * (2 * T.length + 2 * K + 30) := by
  unfold strs
  refine Nat.le_trans (sum_len _ (2 * T.length + 2 * K + 30) _ ?_) (Nat.mul_le_mul_right _ (by simp))
  rintro ⟨⟨A, B⟩, k⟩ hm
  have hm := List.mem_of_mem_drop hm
  have h3 := h _ (List.fst_mem_of_mem_zipIdx hm)
  have hk : k < T.length := by have := List.snd_lt_of_mem_zipIdx hm; simpa using this
  have := tn_sz k
  simp [FA, FB]; simp at h3; omega

/-! ### all declarations -/
theorem span_loop (p : W → Bool) : ∀ (L acc : List W), List.span.loop p L acc = (acc.reverse ++ L.takeWhile p, L.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | a :: L, acc => by
    rw [List.span.loop]
    cases h : p a with
    | true => simp only [span_loop p L, List.takeWhile_cons_of_pos h, List.dropWhile_cons_of_pos h, List.reverse_cons, List.append_assoc]; rfl
    | false =>
      have h : ¬ p a = true := by simp [h]
      simp only [List.takeWhile_cons_of_neg h, List.dropWhile_cons_of_neg h, List.append_nil]
theorem span_eq (L : List W) : L.span (!DECL.contains ·) = (L.takeWhile notDecl, L.dropWhile notDecl) := by
  show List.span.loop notDecl L [] = _
  rw [span_loop]; rfl
theorem t534_ok (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (L : List W) (i h : UInt64) (w o : Buf) (tb : Tab), TokIn t e i L → Tks L → w.length < 2 ^ 60 → 0 < w.length → RT w h tb.reverse →
    L.length ≤ f → o.length < 2 ^ 60 → t534 n t e i w h o ≠ [] → t534 n t e i w h o = o ++ (tups f tb L).flatten ∧ Tks (tups f tb L) ∧ (t534 n t e i w h o).length < 2 ^ 60
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, f, [], i, h, w, o, tb, hi, _, hw, hw0, hr, _, ho, _ => by
    have hi : i = e := hi
    subst hi
    have e0 : tups f tb [] = [] := by cases f <;> rfl
    rw [t534, ite_eq_right (UInt64.lt_irrefl i), e0]; exact ⟨by simp, tks_nil, ho⟩
  | n + 1, 0, a :: L, _, _, _, _, _, _, _, _, _, _, hf, _, _ => by simp at hf
  | n + 1, f + 1, a :: L, i, h, w, o, tb, hi, ht, hw, hw0, hr, hf, ho, hne => by
    obtain ⟨ta, tl⟩ := tks_cons.1 ht
    have h1 := hi.2.2.2.2
    simp only [List.length_cons] at hf
    have lL := len_lt T h1 he
    obtain ⟨d1, d2⟩ := t531_sound T 16777216 L (t0 t i) h1 (by omega)
    rw [t534, ite_eq_left hi.lt] at hne ⊢; dsimp only at hne ⊢
    rw [tups, span_eq]
    have ud := (List.takeWhile_append_dropWhile (p := notDecl) (l := L))
    generalize L.takeWhile notDecl = D at d1 ud ⊢
    generalize L.dropWhile notDecl = R at d2 ud ⊢
    generalize t531 16777216 t e (t0 t i) = u at d1 d2 hne ⊢
    have ul : D.length + R.length = L.length := by rw [← ud, List.length_append]
    have tD : Tks D := fun x hx => tl x (by rw [← ud]; exact List.mem_append_left _ hx)
    have tR : Tks R := fun x hx => tl x (by rw [← ud]; exact List.mem_append_right _ hx)
    have hu : u.toNat ≤ t.length := by have := d2.le; omega
    have k := fun z => t530_ok T hu 16777216 (D.length + 1) D (t0 t i) h w bnew tb d1 tD hw hw0 hr (by omega) z
    have g0 : (if h == 0 then 1 else bget w (h + 1) + 1).toNat = tb.length + 1 := by
      have q := hr.num; have q' := hr.small hw; rw [List.length_reverse] at q q'
      by_cases y : (h == 0) = true
      · rw [ite_eq_left y] at q ⊢; rw [← q]; rfl
      · rw [ite_eq_right y] at q ⊢; rw [UInt64.toNat_add, q]; simp; omega
    generalize (if h == 0 then 1 else bget w (h + 1) + 1) = G at g0 hne ⊢
    generalize t530 16777216 t u (t0 t i) w h bnew = res at k hne ⊢
    obtain ⟨d, w1, q⟩ := res
    simp only at k hne ⊢
    by_cases c : ¬ ((if bsize w1 == 0 then 0 else if bsize w1 < 16777216 then (if bsize d < 16777216 then (if bsize o < 16777216 then 1 else 0) else 0) else 0) == 1) = true
    · rw [ite_eq_right c] at hne; exact absurd rfl hne
    have c := Decidable.not_not.1 c
    rw [ite_eq_left c] at hne ⊢
    have w1n : w1 ≠ [] := by rintro rfl; rw [ite_eq_left (by rfl)] at c; exact absurd c (by decide)
    obtain ⟨w', h', k1, k2, k3, k4, k5, k6⟩ := k w1n
    simp only [Prod.mk.injEq] at k1
    obtain ⟨rfl, rfl, rfl⟩ := k1
    have lds : bsize w1 < 16777216 ∧ bsize ((bnew : Buf) ++ (tys (D.length + 1) tb D).1.flatten) < 16777216 ∧ bsize o < 16777216 := by
      by_cases y : (bsize w1 == 0) = true
      · rw [ite_eq_left y] at c; exact absurd c (by decide)
      rw [ite_eq_right y] at c
      by_cases y1 : bsize w1 < 16777216
      · rw [ite_eq_left y1] at c
        by_cases y2 : bsize ((bnew : Buf) ++ (tys (D.length + 1) tb D).1.flatten) < 16777216
        · rw [ite_eq_left y2] at c
          by_cases y3 : bsize o < 16777216
          · exact ⟨y1, y2, y3⟩
          · rw [ite_eq_right y3] at c; exact absurd c (by decide)
        · rw [ite_eq_right y2] at c; exact absurd c (by decide)
      · rw [ite_eq_right y1] at c; exact absurd c (by decide)
    obtain ⟨lw, ld, lo⟩ := lds
    have lo : o.length < 16777216 := by have := UInt64.lt_iff_toNat_lt.1 lo; rw [szN (by omega)] at this; exact this
    have lk : (tys (D.length + 1) tb D).1.flatten.length < 2 ^ 60 := by omega
    have e0 : ((bnew : Buf) ++ (tys (D.length + 1) tb D).1.flatten) = (tys (D.length + 1) tb D).1.flatten := rfl
    rw [e0] at ld hne ⊢
    generalize hT : tys (D.length + 1) tb D = Z at ld lk k4 k5 hne ⊢
    obtain ⟨d', t'⟩ := Z
    simp only at ld lk k4 k5 hne ⊢
    have dz := szN (w := d'.flatten) (by omega)
    have ld' : d'.flatten.length < 16777216 := by have := UInt64.lt_iff_toNat_lt.1 ld; rw [dz] at this; exact this
    have cd := fun o => cp_all ld' o
    have q' := k4.small k2
    have lw : w1.length < 16777216 := by have := UInt64.lt_iff_toNat_lt.1 lw; rw [szN (by omega)] at this; exact this
    have st := fun o => t533_sound lw k4 16777216 G o (fun y => by rw [y] at g0; simp at g0) (by have := k4.len; omega) q'
    rw [List.reverse_reverse, g0, show tb.length + 1 - 1 = tb.length by omega] at st
    rw [cd, tok_cp T hi, st] at hne ⊢
    have ls : (strs t' tb.length).flatten.length ≤ 2 ^ 50 := by
      have h1 := strs_len (T := t') (fun p hp => k4.sz p (List.mem_reverse.2 hp)) tb.length
      have h2 := k4.len; rw [List.length_reverse] at h2
      refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (show t'.length < 2 ^ 22 by omega)) (show _ ≤ 2 ^ 28 by omega)) (by decide))
    have la : a.length < 16777216 := by rw [hi.2.2.2.1, slice_len (by have := hi.2.1; omega) hi.2.2.1]; have := hi.2.2.1; omega
    obtain ⟨z1, z2, z3⟩ := t534_ok T he n f R u q w1 _ t' d2 tR k2 k3 k4 (by omega) (by simp only [List.length_append]; omega) hne
    refine ⟨by rw [z1]; simp, ?_, z3⟩
    have tt := strs_tks (T := t') (fun p hp => k4.tks p (List.mem_reverse.2 hp)) tb.length
    simp only [tks_app, tks_cons]
    exact ⟨⟨tt, ta, k5⟩, z2⟩

/-! ### does a text need it? -/
/-- words in the middle of a buffer -/
theorem tokIn_rg (L : w.length < 16777216) : ∀ (A : List W) (a b : UInt64), Tks A → Rg w a b A.flatten → TokIn w b a A
  | [], a, b, _, ⟨h1, h2, h3⟩ => by
    have := congrArg List.length h3; rw [slice_len h1 h2] at this; simp at this; exact UInt64.toNat_inj.1 (by omega)
  | x :: A, a, b, hA, ⟨h1, h2, h3⟩ => by
    obtain ⟨tx, tA⟩ := tks_cons.1 hA
    have l := congrArg List.length h3
    rw [slice_len h1 h2, List.flatten_cons, List.length_append] at l
    have xl := List.length_pos_iff.2 (tkW_ne tx)
    have hl : a.toNat < w.length := by omega
    have d : w.drop a.toNat = x ++ (A.flatten ++ w.drop b.toNat) := by rw [slice_app h1, h3]; simp
    have sp : splitTok (w.drop a.toNat) = some (x, A.flatten ++ w.drop b.toNat) := by rw [d]; exact tx _
    have h0 : t0 w a ≠ 0 := fun h0 => by rw [DsSpec.t0_none w a L hl h0] at sp; cases sp
    obtain ⟨g3, g4, g5⟩ := t0_sound w a L hl h0
    rw [g5] at sp; simp only [Option.some.injEq, Prod.mk.injEq] at sp
    have e1 : (t0 w a).toNat = a.toNat + x.length := by have := congrArg List.length sp.1; rw [slice_len (by omega) g4] at this; omega
    refine ⟨hl, g3, g4, sp.1.symm, tokIn_rg L A _ b tA ⟨by omega, h2, ?_⟩⟩
    have : slice w a.toNat b.toNat = x ++ slice w (t0 w a).toNat b.toNat := by rw [slice_split (by omega : a.toNat ≤ (t0 w a).toNat) (by omega : (t0 w a).toNat ≤ b.toNat), sp.1]
    rw [this, List.flatten_cons] at h3; exact List.append_cancel_left h3

/-- a name that is the number of a pair -/
theorem pfx (L : w.length < 16777216) {b i : UInt64} {a : W} {A : List W} (h : TokIn w b i (a :: A)) (ht : Tks (a :: A)) (c14 : bget w i = 14) :
    T0.isPrefixOf a = (bget w (i + 1) == 1 && bget w (i + 2) == 37) := by
  have hl := h.1
  have h0 : t0 w i ≠ 0 := by have := h.2.1; intro z; rw [z] at this; simp at this
  have sp := (t0_sound w i L hl h0).2.2
  rw [← h.2.2.2.1, drop_cons' hl, ← BufL.bget_eq_getD, c14] at sp
  have b1 : bget w (i + 1) = (w.drop (i.toNat + 1)).getD 0 0 := by rw [BufL.bget_eq_getD, add1 (by omega)]; simp [List.getD_eq_getElem?_getD]
  have b2 : bget w (i + 2) = (w.drop (i.toNat + 1)).getD 1 0 := by rw [BufL.bget_eq_getD, add2 (by omega)]; simp [List.getD_eq_getElem?_getD]
  rw [b1, b2]
  generalize w.drop (i.toNat + 1) = D at sp
  simp only [splitTok] at sp
  rw [ite_eq_right (by decide), ite_eq_left trivial, Option.map_eq_some_iff] at sp
  obtain ⟨⟨v, r⟩, h1, h2⟩ := sp
  simp only [Prod.mk.injEq] at h2; rw [← h2.1]
  match D, h1 with
  | [], h1 => simp [identTok] at h1
  | 0 :: l, h1 => simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h1; rw [← h1.1]; simp [T0]; try decide
  | [x], h1 =>
    by_cases x0 : x = 0
    · subst x0; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h1; rw [← h1.1]; decide
    · rw [identTok.eq_def] at h1; split at h1 <;> simp_all
  | x :: b :: l, h1 =>
    by_cases x0 : x = 0
    · subst x0; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h1; rw [← h1.1]; simp [T0]; try decide
    by_cases x1 : x = 1
    · subst x1; simp only [identTok, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨⟨v', r'⟩, -, h4, -⟩ := h1
      rw [← h4]; simp only [T0, List.isPrefixOf, List.getD_cons_zero, List.getD_cons_succ, beq_self_eq_true, Bool.true_and, Bool.and_true]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    · rw [identTok.eq_def] at h1; split at h1 <;> simp_all
def badW (a : W) : Bool := a == [113] || (isNm a && !T0.isPrefixOf a)
theorem t535_sound (L : w.length < 16777216) {b : UInt64} : ∀ (n : Nat) (A : List W) (i : UInt64), TokIn w b i A → Tks A → A.length < n → ((t535 n w b i == 1) = true ↔ A.any badW = true)
  | 0, _, _, _, _, h => by omega
  | n + 1, [], i, h, _, _ => by have h : i = b := h; subst h; rw [t535, ite_eq_right (UInt64.lt_irrefl i)]; simp
  | n + 1, a :: A, i, h, ht, hn => by
    have ih := t535_sound L n A _ h.2.2.2.2 (tks_cons.1 ht).2 (by simp at hn; omega)
    rw [t535, ite_eq_left h.lt, List.any_cons]
    have o := h.one L 113 (by decide) (by decide)
    by_cases c : bget w i = 113
    · rw [ite_eq_left (bT c), o.2 c]; simp [badW]
    rw [ite_eq_right (by simpa using c)]
    have na : (a == [113]) = false := by simpa using mt o.1 c
    have nm := isNm_iff h
    have key : ((if bget w i == 14 then (if bget w (i + 1) == 1 then (if bget w (i + 2) == 37 then 0 else 1) else 1) else 0) == 1) = true ↔ badW a = true := by
      unfold badW; rw [na]
      by_cases c14 : bget w i = 14
      · rw [ite_eq_left (bT c14), nm.2 c14]
        simp only [Bool.false_or, Bool.true_and]
        rw [pfx L h ht c14]
        by_cases x : bget w (i + 1) = 1 <;> by_cases y : bget w (i + 2) = 37 <;> simp [x, y]
      · have : isNm a = false := by simpa using mt nm.1 c14
        rw [ite_eq_right (by simpa using c14), this]; simp
    by_cases x : badW a = true
    · rw [ite_eq_left (key.2 x), x]; simp
    · rw [ite_eq_right (mt key.1 x), ih]; simp at x; simp [x]

theorem t536_sound (L : w.length < 16777216) : ∀ (T : Tab) (n : Nat) (h : UInt64), RT w h T → T.length < n → ((t536 n w h == 1) = true ↔ T.any (fun (A, B) => (A ++ B).any badW) = true)
  | _, 0, _, _, h => by omega
  | [], n + 1, h, r, _ => by have r : h = 0 := r; subst r; rw [t536, ite_eq_left (by rfl)]; simp
  | (A, B) :: T, n + 1, h, r, hn => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := r
    have ih := t536_sound L T n _ h8 (by simp at hn; omega)
    have ka := tokIn_rg L A _ _ h5 h3; have kb := tokIn_rg L B _ _ h6 h4
    have qa := t535_sound L 16777216 A _ ka h5 (by have := ka.le; have := h3.2.1; omega)
    have qb := t535_sound L 16777216 B _ kb h6 (by have := kb.le; have := h4.2.1; omega)
    rw [t536, ite_eq_right (by simpa using h0), List.any_cons]
    simp only [List.any_append]
    by_cases x : A.any badW = true
    · rw [ite_eq_left (qa.2 x), x]; simp
    rw [ite_eq_right (mt qa.1 x)]
    by_cases y : B.any badW = true
    · rw [ite_eq_left (qb.2 y), y]; simp
    rw [ite_eq_right (mt qb.1 y), ih]; simp only [Bool.not_eq_true] at x y; simp [x, y]

/-- what the stage does with the tokens of a text -/
def tupled (L : List W) : List W := if nomT L then tups (L.length + 1) [] L else L
/-- **the tuple types: if `t537` gives anything, it is the text of `tupled`** -/
theorem t537_sound {L : List W} (hL : Tks L) (T : L.flatten.length < 16777216) (hne : (t537 L.flatten).1 ≠ []) :
    (t537 L.flatten).1 = (tupled L).flatten ∧ Tks (tupled L) ∧ (t537 L.flatten).1.length < 2 ^ 60 ∧ ((t537 L.flatten).2 == 1) = nomT L := by
  have z := szN (w := L.flatten) (by omega)
  have hi := tokIn_all hL T (e := bsize L.flatten) z
  have he : (bsize L.flatten).toNat ≤ L.flatten.length := by omega
  have b0 : bpush bnew 0 = [0] := rfl
  have r0 : RT [0] 0 ([] : Tab).reverse := rfl
  have k := t530_ok T he 16777216 (L.length + 1) L 0 0 [0] bnew [] hi hL (by decide) (by decide) r0 (by omega)
  unfold t537 at hne ⊢; dsimp only at hne ⊢
  rw [b0] at hne ⊢
  generalize t530 16777216 L.flatten (bsize L.flatten) 0 [0] 0 bnew = res at k hne ⊢
  obtain ⟨d, w1, q⟩ := res
  simp only at k hne ⊢
  by_cases c : ((if bsize w1 < 16777216 then bsize w1 else 0) == 0) = true
  · rw [ite_eq_left c] at hne; exact absurd rfl hne
  rw [ite_eq_right c] at hne ⊢
  obtain ⟨w', h', k1, k2, k3, k4, k5, k6⟩ := k (by rintro rfl; exact c (by rfl))
  simp only [Prod.mk.injEq] at k1
  obtain ⟨-, rfl, rfl⟩ := k1
  have lw : w1.length < 16777216 := by
    by_cases y : bsize w1 < 16777216
    · have := UInt64.lt_iff_toNat_lt.1 y; rw [szN (by omega)] at this; exact this
    · rw [ite_eq_right y] at c; exact absurd rfl c
  have bad := t536_sound lw _ 16777216 _ k4 (by have := k4.len; omega)
  have nom : nomT L = true ↔ (tys (L.length + 1) [] L).2.reverse.any (fun (A, B) => (A ++ B).any badW) = true := by rw [List.any_reverse]; rfl
  unfold tupled
  by_cases x : nomT L = true
  · rw [ite_eq_left (bad.2 (nom.1 x))] at hne ⊢; rw [ite_eq_left x]
    obtain ⟨z1, z2⟩ := t534_ok T he 16777216 (L.length + 1) L 0 0 [0] bnew [] hi hL (by decide) (by decide) r0 (by omega) (by decide) hne
    exact ⟨by rw [z1]; rfl, z2.1, z2.2, by rw [x]; rfl⟩
  · rw [ite_eq_right (mt (fun y => nom.2 (bad.1 y)) x)]; rw [ite_eq_right x]
    have q := cp_all T bnew
    exact ⟨q, hL, by dsimp only; rw [q]; show L.flatten.length < 2 ^ 60; omega, by rw [Bool.not_eq_true] at x; rw [x]; rfl⟩
end SmlSpec

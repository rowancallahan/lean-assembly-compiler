-- uses: MemStore
/-! ### Tidying up: what is in use moves into the other half -/
/-- `IsV` with any set P of places -/
def IsR (h : Buf) (P : UInt64 → UInt64 → Prop) (k a b : UInt64) : Val → Prop
  | .none => k = 1
  | .num n => k = 2 ∧ IsNum a n
  | .str w => k = 3 ∧ Str h a b w ∧ P a b
  | .field w => k = 4 ∧ Str h a b w ∧ P a b
theorem isV_R (s : Mem) (k a b x) : IsV s k a b x ↔ IsR s.h (Live s) k a b x := by cases x <;> exact Iff.rfl
/-- a cell; z: for a variable, there 0 is one that never got a value -/
def VarR (z : Prop) (h : Buf) (P : UInt64 → UInt64 → Prop) (k a b : UInt64) (x : Val) : Prop := (z ∧ k = 0 ∧ x = .none) ∨ IsR h P k a b x
theorem VarR.mono {h h' : Buf} {P Q : UInt64 → UInt64 → Prop} {z k a b x} (V : VarR z h P k a b x) (q : ∀ w, Str h a b w → P a b → Str h' a b w ∧ Q a b) : VarR z h' Q k a b x := by
  rcases V with V | V
  · exact .inl V
  · right; cases x with
    | none => exact V
    | num => exact V
    | str w => exact ⟨V.1, q w V.2.1 V.2.2⟩
    | field w => exact ⟨V.1, q w V.2.1 V.2.2⟩
/-- the text of a value: there is one, or the value has none -/
theorem VarR.cases {z h P k a b x} (V : VarR z h P k a b x) : (k < 3 ∧ ∀ h' Q a' b', a' = a → VarR z h' Q k a' b' x) ∨ (¬ k < 3 ∧ ∃ w, Str h a b w ∧ P a b ∧ ∀ h' (Q : UInt64 → UInt64 → Prop) a' b', Str h' a' b' w → Q a' b' → VarR z h' Q k a' b' x) := by
  rcases V with ⟨y, rfl, V⟩ | V
  · exact .inl ⟨by decide, fun _ _ _ _ _ => .inl ⟨y, rfl, V⟩⟩
  · cases x with
    | none => have : k = 1 := V; subst this; exact .inl ⟨by decide, fun _ _ _ _ _ => .inr rfl⟩
    | num => obtain ⟨rfl, V⟩ := V; exact .inl ⟨by decide, fun _ _ _ _ e => .inr ⟨rfl, e ▸ V⟩⟩
    | str w => obtain ⟨rfl, V, l⟩ := V; exact .inr ⟨by decide, w, V, l, fun _ _ _ _ s q => .inr ⟨rfl, s, q⟩⟩
    | field w => obtain ⟨rfl, V, l⟩ := V; exact .inr ⟨by decide, w, V, l, fun _ _ _ _ s q => .inr ⟨rfl, s, q⟩⟩
/-- what can be moved: numbers below 3 say that there is no text; else a and b are the ends of one -/
def Moves (W : Buf → (UInt64 → UInt64 → Prop) → UInt64 → UInt64 → UInt64 → α → Prop) : Prop :=
  ∀ h P k a b x, W h P k a b x → (k < 3 ∧ ∀ h' Q a' b', a' = a → W h' Q k a' b' x) ∨ (¬ k < 3 ∧ ∃ w, Str h a b w ∧ P a b ∧ ∀ h' (Q : UInt64 → UInt64 → Prop) a' b', Str h' a' b' w → Q a' b' → W h' Q k a' b' x)
theorem Moves.mono {W : Buf → (UInt64 → UInt64 → Prop) → UInt64 → UInt64 → UInt64 → α → Prop} (M : Moves W) {h h' : Buf} {P Q : UInt64 → UInt64 → Prop} {k a b x} (V : W h P k a b x) (q : ∀ w, Str h a b w → P a b → Str h' a b w ∧ Q a b) : W h' Q k a b x := by
  rcases M _ _ _ _ _ _ V with ⟨_, g⟩ | ⟨_, w, g1, g2, g3⟩
  · exact g _ _ _ _ rfl
  · obtain ⟨a1, a2⟩ := q w g1 g2; exact g3 _ _ _ _ a1 a2
/-- three numbers in v: a variable, the value of an element, or a tag with the text behind it -/
inductive Item where
  | var (k : UInt64) (x : Val)
  | val (x : Val)
  | tag (t : UInt64) (w : Bytes)
def ItemR (h : Buf) (P : UInt64 → UInt64 → Prop) (k a b : UInt64) : Item → Prop
  | .var k' x => k = k' ∧ VarR True h P k a b x
  | .val x => VarR False h P k a b x
  | .tag t w => k = t ∧ ¬ t < 3 ∧ Str h a b w ∧ P a b
theorem item_moves : Moves ItemR := by
  intro h P k a b x V
  cases x with
  | var k' x =>
    obtain ⟨rfl, V⟩ := V
    exact V.cases.imp (fun ⟨h1, h2⟩ => ⟨h1, fun _ _ _ _ e => ⟨rfl, h2 _ _ _ _ e⟩⟩) fun ⟨h1, w, h2, h3, h4⟩ => ⟨h1, w, h2, h3, fun _ _ _ _ a b => ⟨rfl, h4 _ _ _ _ a b⟩⟩
  | val x => exact VarR.cases V
  | tag t w => obtain ⟨rfl, h1, h2, h3⟩ := V; exact .inr ⟨h1, w, h2, h3, fun _ _ _ _ a b => ⟨rfl, h1, a, b⟩⟩
/-- constants end at u; the old half is lo .. p, the new one P .. e -/
def OldP (u lo p : Nat) (a b : UInt64) : Prop := b.toNat ≤ u ∨ lo ≤ a.toNat ∧ b.toNat ≤ p
/-- what was moved is below t -/
def NewP (u P t : Nat) (a b : UInt64) : Prop := b.toNat ≤ u ∨ P ≤ a.toNat ∧ b.toNat ≤ t
/-- the halves lie side by side -/
def Apart (u lo p P e : Nat) : Prop := u ≤ lo ∧ u ≤ P ∧ (p ≤ P ∨ e ≤ lo)
theorem OldP.keep {u lo p P e t h h' a b w} (A : Apart u lo p P e) (k : Keep h h' t e) (ht : P ≤ t) (o : OldP u lo p a b) (s : Str h a b w) : Str h' a b w := by
  have := s.le; unfold Apart OldP at *; exact k.str s (by omega)
theorem getD_set' (b : Buf) (i c : UInt64) (k : Nat) (hi : i.toNat < b.length) : (bset b i c).getD k 0 = if i.toNat = k then c else b.getD k 0 := by
  unfold bset; simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases q : i.toNat = k
  · subst q; simp [hi]
  · simp [q]
section
variable {Z : Prop} {u lo p P : Nat} {cc e : UInt64} (hc : cc.toNat = u) (A : Apart u lo p P e.toNat)
include hc A
theorem moveV_eq {W : Buf → (UInt64 → UInt64 → Prop) → UInt64 → UInt64 → UInt64 → α → Prop} (M : Moves W) (xs : List α) : ∀ (n : Nat) (i m t : UInt64) (b h : Buf), m.toNat = i.toNat + 3 * xs.length → m.toNat ≤ b.length → b.length < 2 ^ 40 → h.length < 2 ^ 32 → e.toNat ≤ h.length → P ≤ t.toNat → t.toNat ≤ e.toNat → xs.length < n →
    (∀ (j : Nat) x, xs[j]? = some x → W h (OldP u lo p) (b.getD (i.toNat + 3 * j) 0) (b.getD (i.toNat + 3 * j + 1) 0) (b.getD (i.toNat + 3 * j + 2) 0) x) →
    (moveV n i m cc e t b h).ok = 0 ∨ (moveV n i m cc e t b h).ok = 1 ∧ Keep h (moveV n i m cc e t b h).h t.toNat (moveV n i m cc e t b h).t.toNat ∧ t.toNat ≤ (moveV n i m cc e t b h).t.toNat ∧ (moveV n i m cc e t b h).t.toNat ≤ e.toNat ∧ Keep b (moveV n i m cc e t b h).b i.toNat m.toNat ∧
      ∀ (j : Nat) x, xs[j]? = some x → W (moveV n i m cc e t b h).h (NewP u P (moveV n i m cc e t b h).t.toNat) ((moveV n i m cc e t b h).b.getD (i.toNat + 3 * j) 0) ((moveV n i m cc e t b h).b.getD (i.toNat + 3 * j + 1) 0) ((moveV n i m cc e t b h).b.getD (i.toNat + 3 * j + 2) 0) x := by
  induction xs with
  | nil =>
    intro n i m t b h hm _ _ _ _ _ te hn _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [moveV, if_pos (by rw [Bool.not_eq_true', decide_eq_false_iff_not, lt64]; simp at hm; omega)]
    exact .inr ⟨rfl, Keep.refl _ _ _, Nat.le_refl _, te, Keep.refl _ _ _, fun j x hx => by simp at hx⟩
  | cons x xs ih =>
    intro n i m t b h hm hb hb2 hh he hP te hn V
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [List.length_cons] at hm hn
    obtain ⟨i1, i2, i3⟩ := add3 (t := i) (by omega)
    have V0 := V 0 x rfl
    simp only [Nat.mul_zero, Nat.add_zero] at V0
    rw [moveV, if_neg (by rw [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, lt64]; omega)]; dsimp only
    unfold bget; rw [i1, i2]
    have next : ∀ (j : Nat) y, xs[j]? = some y → W h (OldP u lo p) (b.getD ((i + 3).toNat + 3 * j) 0) (b.getD ((i + 3).toNat + 3 * j + 1) 0) (b.getD ((i + 3).toNat + 3 * j + 2) 0) y := by
      intro j y hy; have := V (j + 1) y (by simpa using hy); rw [i3]; rwa [show i.toNat + 3 * (j + 1) = i.toNat + 3 + 3 * j by omega] at this
    by_cases stay : (decide (b.getD i.toNat 0 < 3) || decide (b.getD (i.toNat + 2) 0 ≤ cc)) = true
    · rw [if_pos stay]
      rcases ih n (i + 3) m t b h (by omega) hb hb2 hh he hP te (by omega) next with z | ⟨z1, z2, z3, z4, z5, z6⟩
      · exact .inl z
      · rw [i3] at z5 z6
        refine .inr ⟨z1, z2, z3, z4, z5.wide _ _ (by omega) (Nat.le_refl _), fun j y hy => ?_⟩
        cases j with
        | zero =>
          cases hy
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [z5.cells (.inl (by omega)), z5.cells (.inl (by omega)), z5.cells (.inl (by omega))]
          rcases M _ _ _ _ _ _ V0 with ⟨_, g⟩ | ⟨g0, w, g1, g2, g3⟩
          · exact g _ _ _ _ rfl
          · have low : (b.getD (i.toNat + 2) 0).toNat ≤ u := by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at stay
              rcases stay with q | q
              · exact absurd q g0
              · rw [UInt64.le_iff_toNat_le, hc] at q; exact q
            exact g3 _ _ _ _ (OldP.keep A (z2.wide _ _ (Nat.le_refl _) z4) hP g2 g1) (.inl low)
        | succ j => have := z6 j y (by simpa using hy); rwa [show i.toNat + 3 + 3 * j = i.toNat + 3 * (j + 1) by omega] at this
    · rw [if_neg stay]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at stay
      obtain ⟨g0, g4⟩ := stay
      rcases M _ _ _ _ _ _ V0 with ⟨g, _⟩ | ⟨_, w, g1, g2, g3⟩
      · exact absurd g g0
      generalize b.getD (i.toNat + 1) 0 = a at g1 g2 ⊢
      generalize b.getD (i.toNat + 2) 0 = d at g1 g2 g4 ⊢
      have l1 := g1.le; have l2 := g1.len
      by_cases rm : d - a < e - t
      rotate_left
      · rw [if_pos (by simpa using rm)]; exact .inl rfl
      rw [if_neg (by simpa using rm)]
      rw [lt64, l2, sub_nat _ _ te] at rm
      obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
      rw [hN]
      have q1 : (t + (d - a)).toNat = t.toNat + w.length := by rw [add_nat _ _ (by omega), l2]
      have ap : d.toNat ≤ t.toNat ∨ t.toNat + w.length ≤ a.toNat := by
        have g2' := g2; rw [UInt64.le_iff_toNat_le, hc] at g4; unfold OldP Apart at *; omega
      obtain ⟨r1, r2⟩ := again_eq w N a d t h g1 (by omega) hh (by omega) ap _ q1
      have B : ∀ k, (bset (bset b (i + 1) t) (i + 2) (t + (d - a))).getD k 0 = if k = i.toNat + 2 then t + (d - a) else if k = i.toNat + 1 then t else b.getD k 0 := by
        intro k; rw [getD_set' _ _ _ _ (by rw [bset_len]; omega), getD_set' _ _ _ _ (by omega), i1, i2]
        by_cases q : k = i.toNat + 2
        · rw [if_pos q.symm, if_pos q]
        · rw [if_neg (Ne.symm q), if_neg q]; by_cases q' : k = i.toNat + 1
          · rw [if_pos q'.symm, if_pos q']
          · rw [if_neg (Ne.symm q'), if_neg q']
      have bl : (bset (bset b (i + 1) t) (i + 2) (t + (d - a))).length = b.length := by rw [bset_len, bset_len]
      generalize bset (bset b (i + 1) t) (i + 2) (t + (d - a)) = b' at B bl ⊢
      rcases ih n (i + 3) m (t + (d - a)) b' _ (by omega) (by rw [bl]; exact hb) (by rw [bl]; exact hb2) (by rw [r2.1]; exact hh) (by rw [r2.1]; exact he) (by omega) (by omega) (by omega) (fun j y hy => by
          rw [B, B, B, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact M.mono (next j y hy) fun w s o => ⟨OldP.keep A (r2.wide _ _ (Nat.le_refl _) (by omega)) hP o s, o⟩) with z | ⟨z1, z2, z3, z4, z5, z6⟩
      · exact .inl z
      · rw [i3] at z5 z6
        refine .inr ⟨z1, r2.then z2 (by omega) z3, by omega, z4, ⟨z5.1.trans bl, fun k hk => by rw [z5.2 k (by omega), B, if_neg (by omega), if_neg (by omega)]⟩, fun j y hy => ?_⟩
        cases j with
        | zero =>
          cases hy
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [z5.cells (.inl (by omega)), z5.cells (.inl (by omega)), z5.cells (.inl (by omega)), B, B, B, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
          exact g3 _ _ _ _ (z2.str r1 (.inl (Nat.le_refl _))) (.inr ⟨hP, z3⟩)
        | succ j => have := z6 j y (by simpa using hy); rwa [show i.toNat + 3 + 3 * j = i.toNat + 3 * (j + 1) by omega] at this
/-- the same in h; the cells are in the new half, below t -/
theorem moveF_eq (xs : List Val) : ∀ (n : Nat) (i m t : UInt64) (h : Buf), m.toNat = i.toNat + 3 * xs.length → P ≤ i.toNat → m.toNat ≤ t.toNat → h.length < 2 ^ 32 → e.toNat ≤ h.length → t.toNat ≤ e.toNat → xs.length < n →
    (∀ (j : Nat) x, xs[j]? = some x → VarR Z h (OldP u lo p) (h.getD (i.toNat + 3 * j) 0) (h.getD (i.toNat + 3 * j + 1) 0) (h.getD (i.toNat + 3 * j + 2) 0) x) →
    (moveF n i m cc e t h).ok = 0 ∨ (moveF n i m cc e t h).ok = 1 ∧ (moveF n i m cc e t h).h.length = h.length ∧ (∀ k, k < i.toNat ∨ m.toNat ≤ k ∧ k < t.toNat ∨ e.toNat ≤ k → (moveF n i m cc e t h).h.getD k 0 = h.getD k 0) ∧ t.toNat ≤ (moveF n i m cc e t h).t.toNat ∧ (moveF n i m cc e t h).t.toNat ≤ e.toNat ∧
      ∀ (j : Nat) x, xs[j]? = some x → VarR Z (moveF n i m cc e t h).h (NewP u P (moveF n i m cc e t h).t.toNat) ((moveF n i m cc e t h).h.getD (i.toNat + 3 * j) 0) ((moveF n i m cc e t h).h.getD (i.toNat + 3 * j + 1) 0) ((moveF n i m cc e t h).h.getD (i.toNat + 3 * j + 2) 0) x := by
  induction xs with
  | nil =>
    intro n i m t h hm _ _ _ _ te hn _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [moveF, if_pos (by rw [Bool.not_eq_true', decide_eq_false_iff_not, lt64]; simp at hm; omega)]
    exact .inr ⟨rfl, rfl, fun _ _ => rfl, Nat.le_refl _, te, fun j x hx => by simp at hx⟩
  | cons x xs ih =>
    intro n i m t h hm hP mt hh he te hn V
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [List.length_cons] at hm hn
    obtain ⟨i1, i2, i3⟩ := add3 (t := i) (by omega)
    have V0 := V 0 x rfl
    simp only [Nat.mul_zero, Nat.add_zero] at V0
    rw [moveF, if_neg (by rw [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, lt64]; omega)]; dsimp only
    unfold bget; rw [i1, i2]
    -- an old text is still there after a step that changes cells and texts of the new half only
    have old : ∀ {h1 h2 : Buf} {a b : UInt64} {w}, h2.length = h1.length → (∀ k, k < i.toNat ∨ e.toNat ≤ k → h2.getD k 0 = h1.getD k 0) → OldP u lo p a b → Str h1 a b w → Str h2 a b w := by
      intro h1 h2 a b w hl hk o s
      exact OldP.keep A (t := i.toNat) ⟨hl, hk⟩ hP o s
    have next : ∀ (j : Nat) y, xs[j]? = some y → VarR Z h (OldP u lo p) (h.getD ((i + 3).toNat + 3 * j) 0) (h.getD ((i + 3).toNat + 3 * j + 1) 0) (h.getD ((i + 3).toNat + 3 * j + 2) 0) y := by
      intro j y hy; have := V (j + 1) y (by simpa using hy); rw [i3]; rwa [show i.toNat + 3 * (j + 1) = i.toNat + 3 + 3 * j by omega] at this
    by_cases stay : (decide (h.getD i.toNat 0 < 3) || decide (h.getD (i.toNat + 2) 0 ≤ cc)) = true
    · rw [if_pos stay]
      rcases ih n (i + 3) m t h (by omega) (by omega) mt hh he te (by omega) next with z | ⟨z1, z2, z3, z4, z5, z6⟩
      · exact .inl z
      · rw [i3] at z3 z6
        refine .inr ⟨z1, z2, fun k hk => z3 k (by omega), z4, z5, fun j y hy => ?_⟩
        cases j with
        | zero =>
          cases hy
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [z3 _ (.inl (by omega)), z3 _ (.inl (by omega)), z3 _ (.inl (by omega))]
          rcases V0.cases with ⟨_, g⟩ | ⟨g0, w, g1, g2, g3⟩
          · exact g _ _ _ _ rfl
          · have low : (h.getD (i.toNat + 2) 0).toNat ≤ u := by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at stay
              rcases stay with q | q
              · exact absurd q g0
              · rw [UInt64.le_iff_toNat_le, hc] at q; exact q
            exact g3 _ _ _ _ (old z2 (fun k hk => z3 k (by omega)) g2 g1) (.inl low)
        | succ j => have := z6 j y (by simpa using hy); rwa [show i.toNat + 3 + 3 * j = i.toNat + 3 * (j + 1) by omega] at this
    · rw [if_neg stay]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at stay
      obtain ⟨g0, g4⟩ := stay
      rcases V0.cases with ⟨g, _⟩ | ⟨_, w, g1, g2, g3⟩
      · exact absurd g g0
      generalize ha : h.getD (i.toNat + 1) 0 = a at g1 g2 ⊢
      generalize hd : h.getD (i.toNat + 2) 0 = d at g1 g2 g4 ⊢
      have l1 := g1.le; have l2 := g1.len
      by_cases rm : d - a < e - t
      rotate_left
      · rw [if_pos (by simpa using rm)]; exact .inl rfl
      rw [if_neg (by simpa using rm)]
      rw [lt64, l2, sub_nat _ _ te] at rm
      obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
      rw [hN]
      have q1 : (t + (d - a)).toNat = t.toNat + w.length := by rw [add_nat _ _ (by omega), l2]
      have ap : d.toNat ≤ t.toNat ∨ t.toNat + w.length ≤ a.toNat := by
        have g2' := g2; rw [UInt64.le_iff_toNat_le, hc] at g4; unfold OldP Apart at *; omega
      have B : ∀ k, (bset (bset h (i + 1) t) (i + 2) (t + (d - a))).getD k 0 = if k = i.toNat + 2 then t + (d - a) else if k = i.toNat + 1 then t else h.getD k 0 := by
        intro k; rw [getD_set' _ _ _ _ (by rw [bset_len]; omega), getD_set' _ _ _ _ (by omega), i1, i2]
        by_cases q : k = i.toNat + 2
        · rw [if_pos q.symm, if_pos q]
        · rw [if_neg (Ne.symm q), if_neg q]; by_cases q' : k = i.toNat + 1
          · rw [if_pos q'.symm, if_pos q']
          · rw [if_neg (Ne.symm q'), if_neg q']
      have bl : (bset (bset h (i + 1) t) (i + 2) (t + (d - a))).length = h.length := by rw [bset_len, bset_len]
      generalize bset (bset h (i + 1) t) (i + 2) (t + (d - a)) = b' at B bl ⊢
      have g1' : Str b' a d w := old bl (fun k hk => by rw [B, if_neg (by omega), if_neg (by omega)]) g2 g1
      obtain ⟨r1, r2⟩ := again_eq w N a d t b' g1' (by omega) (by rw [bl]; exact hh) (by omega) ap _ q1
      have hl2 := r2.1.trans bl
      have C : ∀ k, k < t.toNat ∨ e.toNat ≤ k → k ≠ i.toNat + 1 → k ≠ i.toNat + 2 → (again N a d t b').getD k 0 = h.getD k 0 := fun k hk k1 k2 => by rw [r2.2 k (by omega), B, if_neg k2, if_neg k1]
      have C1 : (again N a d t b').getD (i.toNat + 1) 0 = t := by rw [r2.2 _ (by omega), B, if_neg (by omega), if_pos rfl]
      have C2 : (again N a d t b').getD (i.toNat + 2) 0 = t + (d - a) := by rw [r2.2 _ (by omega), B, if_pos rfl]
      generalize again N a d t b' = h1 at r1 r2 hl2 C C1 C2 ⊢
      rcases ih n (i + 3) m (t + (d - a)) h1 (by omega) (by omega) (by omega) (by rw [hl2]; exact hh) (by rw [hl2]; exact he) (by omega) (by omega) (fun j y hy => by
          have jl := (List.getElem?_eq_some_iff.1 hy).1
          rw [C _ (by omega) (by omega) (by omega), C _ (by omega) (by omega) (by omega), C _ (by omega) (by omega) (by omega)]
          exact (next j y hy).mono fun w s o => ⟨old hl2 (fun k hk => C k (by omega) (by omega) (by omega)) o s, o⟩) with z | ⟨z1, z2, z3, z4, z5, z6⟩
      · exact .inl z
      · rw [i3] at z3 z6
        refine .inr ⟨z1, z2.trans hl2, fun k hk => by rw [z3 k (by omega), C k (by omega) (by omega) (by omega)], by omega, z5, fun j y hy => ?_⟩
        cases j with
        | zero =>
          cases hy
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [z3 _ (.inl (by omega)), z3 _ (.inl (by omega)), z3 _ (.inl (by omega)), C1, C2, C _ (by omega) (by omega) (by omega)]
          have s2 : Str _ t (t + (d - a)) w := ⟨r1.1, by rw [z2]; exact r1.2.1, fun k hk => by rw [z3 _ (by omega)]; exact r1.2.2 k hk⟩
          exact g3 _ _ _ _ s2 (.inr ⟨by omega, z4⟩)
        | succ j => have := z6 j y (by simpa using hy); rwa [show i.toNat + 3 + 3 * j = i.toNat + 3 * (j + 1) by omega] at this
end
/-- after a statement: the state is the same -/
theorem tidyUp_eq {c s st} (S : State c s st) : Sim c (tidyUp s) (.ok ((), st)) (fun _ k _ _ _ => k = 0) := by
  have L := S.laid
  rw [tidyUp]
  by_cases small : bget s.v 0 ≤ bget s.v 9
  · rw [if_pos small]; exact Sim.ok rfl S rfl
  rw [if_neg small]; dsimp only
  rw [bget_at' s 1 1 rfl, bget_at' s 7 7 rfl, bget_at' s 8 8 rfl, bget_at' s 10 10 rfl]
  have hs := L.hsize; have vs := L.vsize; have vf := L.few; have tp := L.top; have low := L.low; have mid := L.mid; have half := L.half; have fl := L.flags; have pl := L.p_le
  have zs : (bsize s.h).toNat = 2000000 := by rw [size_at _ (by omega), hs]
  -- the other half: P .. e
  have halves : ∃ P e : UInt64, (if s.at 1 == s.at 8 then s.at 8 else s.at 7) = P ∧ (if (if s.at 1 == s.at 8 then s.at 8 else s.at 7) == s.at 7 then s.at 8 else bsize s.h) = e ∧
      e.toNat ≤ 2000000 ∧ (s.at 7).toNat ≤ P.toNat ∧ P.toNat ≤ e.toNat ∧ Apart (s.at 7).toNat s.lo s.p P.toNat e.toNat ∧ (P.toNat < e.toNat → (P = s.at 7 ∧ e = s.at 8) ∨ (P = s.at 8 ∧ e.toNat = 2000000 ∧ e ≠ s.at 8)) := by
    have ll := L.low_le
    unfold Apart
    by_cases q : s.at 1 = s.at 8
    · have lo : s.lo = (s.at 7).toNat := by unfold Mem.lo; rw [if_pos q]
      have i1 : (if s.at 1 == s.at 8 then s.at 8 else s.at 7) = s.at 8 := by rw [if_pos (by simpa using q)]
      rw [i1]
      rw [q] at half
      by_cases q2 : s.at 8 = s.at 7
      · exact ⟨_, _, rfl, if_pos (by simpa using q2), mid.2, by omega, by omega, ⟨by omega, by omega, .inl (by omega)⟩, fun h => absurd h (by omega)⟩
      · exact ⟨_, _, rfl, if_neg (by simpa using q2), by omega, by omega, by omega, ⟨by omega, by omega, .inl (by omega)⟩, fun h => .inr ⟨rfl, zs, fun z => by rw [z] at h; omega⟩⟩
    · have lo : s.lo = (s.at 8).toNat := by unfold Mem.lo; rw [if_neg q]
      have i1 : (if s.at 1 == s.at 8 then s.at 8 else s.at 7) = s.at 7 := by rw [if_neg (by simpa using q)]
      rw [i1]
      exact ⟨_, _, rfl, if_pos (by simp), mid.2, by omega, by omega, ⟨by omega, by omega, .inr (by omega)⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
  obtain ⟨P, e, hP, he, e2, uP, Pe, A, which⟩ := halves
  rw [he, hP]
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hN]
  have few := names_few L
  have n12 : 12 ≤ c.names.length := (L.name (i := 0) (x := txt "NF") (by rw [L.names12 (by decide)]; decide)).2.1
  -- the names
  have fd := c.f_eq
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have first : moveV (N + 1) 12 (s.at 10) (s.at 7) e P s.v s.h = moveV N 15 (s.at 10) (s.at 7) e P s.v s.h := by
    rw [moveV, if_neg (by rw [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not, lt64, fl]; simp only [UInt64.reduceToNat]; omega)]; dsimp only
    rw [if_pos]; rfl
    rw [bget_at' s 12 12 rfl]; rcases L.zero with z | z <;> rw [z] <;> rfl
  show Sim c (let r := moveV (N + 1) 12 (s.at 10) (s.at 7) e P s.v s.h; _) _ _
  rw [first]; dsimp only
  have named : ∀ j, j < c.names.length - 1 → ∃ x, c.names[j + 1]? = some x := fun j hj => ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rcases moveV_eq (u := (s.at 7).toNat) (lo := s.lo) (p := s.p) (P := P.toNat) (cc := s.at 7) (e := e) rfl A item_moves ((List.range (c.names.length - 1)).map fun i => if s.at (12 + 3 * (i + 1)) = 5 then .tag 5 [] else .var (s.at (12 + 3 * (i + 1))) (st.val (c.names[i + 1]?.getD []))) N 15 (s.at 10) P s.v s.h
      (by rw [fl]; simp only [List.length_map, List.length_range, UInt64.reduceToNat]; omega) (by omega) (by omega) L.short (by omega) (Nat.le_refl _) Pe (by simp; omega) (fun j x hx => by
        have jl : j < c.names.length - 1 := by simpa using (List.getElem?_eq_some_iff.1 hx).1
        rw [List.getElem?_map, List.getElem?_range jl] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        obtain ⟨y, hy⟩ := named j jl
        show ItemR s.h _ (s.at (15 + 3 * j)) (s.at (15 + 3 * j + 1)) (s.at (15 + 3 * j + 2)) x
        rw [show 15 + 3 * j = 12 + 3 * (j + 1) by omega]
        by_cases k5 : s.at (12 + 3 * (j + 1)) = 5
        · rw [if_pos k5] at hx; subst hx
          obtain ⟨a1, a2⟩ := S.arrays.arr _ y (by omega) hy k5
          exact ⟨k5, by decide, a1, a2⟩
        · rw [if_neg k5, hy] at hx; subst hx
          exact ⟨rfl, (S.vars _ y (by omega) hy).imp (fun z => ⟨trivial, z.1.resolve_right k5, z.2⟩) fun V => (isV_R _ _ _ _ _).1 V⟩) with z | ⟨z1, z2, z3, z4, z5, z6⟩
  · rw [z, if_pos (by decide)]; exact Sim.full _
  rw [z1, if_neg (by decide)]
  generalize moveV N 15 (s.at 10) (s.at 7) e P s.v s.h = r at z2 z3 z4 z5 z6 ⊢
  -- the elements
  have v0 : ∀ k, k < 15 ∨ 12 + 3 * c.names.length ≤ k → r.b.getD k 0 = s.at k := fun k hk => z5.cells (by rw [fl]; simp only [UInt64.reduceToNat]; omega)
  obtain ⟨t1, t2, t3⟩ := S.tabEnd T
  have ln := T.count.2
  have c13 : bget r.b 13 = bget s.v 13 := v0 13 (by omega)
  have c14 : bget r.b 14 = bget s.v 14 := v0 14 (by omega)
  have te : (bget s.v 14 + bget s.v 13 * 6).toNat = c.f + 6 * Z.length := t2
  rw [c13, c14]
  generalize bget s.v 14 + bget s.v 13 * 6 = m at te ⊢
  have two : ∀ (Z : List (Six × Elt)) (j : Nat), (Z.flatMap fun z => [Item.tag z.1.t z.2.key, Item.val z.2.val])[2 * j]? = Z[j]?.map (fun z => Item.tag z.1.t z.2.key) ∧ (Z.flatMap fun z => [Item.tag z.1.t z.2.key, Item.val z.2.val])[2 * j + 1]? = Z[j]?.map fun z => Item.val z.2.val := by
    intro Z; induction Z with
    | nil => intro j; simp
    | cons z Z ih =>
      intro j; cases j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j => exact ih j
  have twol : ∀ Z : List (Six × Elt), (Z.flatMap fun z => [Item.tag z.1.t z.2.key, Item.val z.2.val]).length = 2 * Z.length := by
    intro Z; induction Z with
    | nil => rfl
    | cons z Z ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
  have elt : ∀ (j : Nat) z, Z[j]? = some z → ElemIs s (c.f + 6 * j) z.2 ∧ s.at (c.f + 6 * j) = z.1.t := by
    intro j z hz
    have e := pairs_elems Z c.f T.pairs j z.2 (by rw [List.getElem?_map, hz]; rfl)
    exact ⟨e, by rw [e.tag, (T.pairs.2 z (List.mem_of_getElem? hz)).tag]⟩
  rcases moveV_eq (u := (s.at 7).toNat) (lo := s.lo) (p := s.p) (P := P.toNat) (cc := s.at 7) (e := e) rfl A item_moves (Z.flatMap fun z => [Item.tag z.1.t z.2.key, Item.val z.2.val]) (N + 1) (bget s.v 14) m r.t r.b r.h
      (by rw [te, t1, twol]; omega) (by rw [z5.1]; omega) (by rw [z5.1]; omega) (by rw [z2.1]; exact L.short) (by rw [z2.1]; omega) z3 z4 (by rw [twol]; omega) (fun j x hx => by
        have jl : j < 2 * Z.length := by rw [← twol]; exact (List.getElem?_eq_some_iff.1 hx).1
        rw [t1, v0 _ (.inr (by omega)), v0 _ (.inr (by omega)), v0 _ (.inr (by omega))]
        refine item_moves.mono (h := s.h) (P := OldP (s.at 7).toNat s.lo s.p) ?_ fun w sw o => ⟨OldP.keep A (z2.wide _ _ (Nat.le_refl _) z4) (Nat.le_refl _) o sw, o⟩
        rcases Nat.mod_two_eq_zero_or_one j with q | q
        · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
          rw [(two Z i).1, List.getElem?_eq_getElem (show i < Z.length by omega)] at hx; cases hx
          obtain ⟨E, e1⟩ := elt i _ (List.getElem?_eq_getElem (show i < Z.length by omega))
          rw [show c.f + 3 * (2 * i) = c.f + 6 * i by omega]
          refine ⟨e1, ?_, E.key⟩
          rw [← e1, E.tag, lt64, tag_nat _ E.own.2]; have := E.own.1; simp only [UInt64.reduceToNat]; omega
        · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
          rw [(two Z i).2, List.getElem?_eq_getElem (show i < Z.length by omega)] at hx; cases hx
          obtain ⟨E, e1⟩ := elt i _ (List.getElem?_eq_getElem (show i < Z.length by omega))
          rw [show c.f + 3 * (2 * i + 1) = c.f + 6 * i + 3 by omega]
          exact .inr ((isV_R _ _ _ _ _).1 E.val)) with z | ⟨x1, x2, x3, x4, x5, x6⟩
  · rw [z, if_pos (by decide)]; exact Sim.full _
  rw [x1, if_neg (by decide)]
  replace z6 := fun j x hx => item_moves.mono (Q := NewP (s.at 7).toNat P.toNat (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).t.toNat) (z6 j x hx) fun w sw o => ⟨x2.str sw (.inl (by unfold NewP at o; omega)), by unfold NewP at o ⊢; omega⟩
  have z7 : ∀ k, k < c.f → (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).b.getD k 0 = r.b.getD k 0 := fun k hk => x5.cells (.inl (by omega))
  replace v0 : ∀ k, k < 15 ∨ 12 + 3 * c.names.length ≤ k ∧ k < c.f → (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).b.getD k 0 = s.at k := fun k hk => (z7 k (by omega)).trans (v0 k (by omega))
  replace z5 : Keep s.v (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).b 15 (c.f + 300000) := (z5.trans x5).wide _ _ (by simp only [UInt64.reduceToNat]; omega) (by omega)
  replace z2 := (z2.then x2 z3 x3)
  replace z3 := Nat.le_trans z3 x3
  replace z6 : ∀ i y, 0 < i → c.names[i]? = some y → ItemR (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).h (NewP (s.at 7).toNat P.toNat (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).t.toNat) ((moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).b.getD (12 + 3 * i) 0)
      ((moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).b.getD (12 + 3 * i + 1) 0) ((moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).b.getD (12 + 3 * i + 2) 0) (if s.at (12 + 3 * i) = 5 then .tag 5 [] else .var (s.at (12 + 3 * i)) (st.val y)) := by
    intro i y i0 hy
    have il := L.below hy
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := z6 j _ (by rw [List.getElem?_map, List.getElem?_range (show j < c.names.length - 1 by omega)]; rfl)
    dsimp only at this
    rw [show (15 : UInt64).toNat + 3 * j = 12 + 3 * (j + 1) by simp only [UInt64.reduceToNat]; omega, hy, Option.getD_some] at this
    rw [z7 _ (by omega), z7 _ (by omega), z7 _ (by omega)]; exact this
  rw [t1] at x6
  clear x1 x2 x3 x5 z1 c13 c14
  change (moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h).t.toNat ≤ e.toNat at x4
  replace z4 := x4
  clear x4 z7
  have nr := show N.succ = N + 1 from rfl
  rw [nr]; clear nr
  generalize moveV (N + 1) (bget s.v 14) m (s.at 7) e r.t r.b r.h = r at v0 x6 z2 z3 z4 z5 z6 ⊢
  replace n40 : 2 ^ 32 ≤ N + 1 := n40
  generalize N + 1 = N at n40 ⊢
  have b2 : bget r.b 2 = s.at 2 := v0 2 (by omega)
  have b3 : bget r.b 3 = s.at 3 := v0 3 (by omega)
  have b4 : bget r.b 4 = s.at 4 := v0 4 (by omega)
  have b5 : bget r.b 5 = s.at 5 := v0 5 (by omega)
  rw [b2, b3, b4, b5]
  have ct := S.count; have ff := fields_few S
  obtain ⟨wl, l1, l2, l3⟩ := S.line
  have ln := l2.len; have le := l2.le
  have g3 : (s.at 2 * 3).toNat = 3 * st.fields.length := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  generalize s.at 2 * 3 = g at g3 ⊢
  by_cases rm : g + (s.at 5 - s.at 4) < e - r.t
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact Sim.full _
  rw [if_neg (by simpa using rm)]
  rw [lt64, add_nat _ _ (by omega), sub_nat _ _ z4, ln, g3] at rm
  have q1 : (r.t + g).toNat = r.t.toNat + 3 * st.fields.length := by rw [add_nat _ _ (by omega), g3]
  have q2 : (r.t + g + (s.at 5 - s.at 4)).toNat = r.t.toNat + 3 * st.fields.length + wl.length := by rw [add_nat _ _ (by omega), ln, q1]
  have q3 : (s.at 3 + g).toNat = (s.at 3).toNat + 3 * st.fields.length := by rw [add_nat _ _ (by omega), g3]
  have hl1 : r.h.length = 2000000 := z2.1.trans hs
  -- the cells of the fields
  have fp : st.fields.length = 0 ∨ (s.at 3).toNat + 3 * st.fields.length ≤ P.toNat ∨ e.toNat ≤ (s.at 3).toNat := by
    unfold Apart at A; rcases ct.2.2 with z | z
    · exact .inl (by rw [z]; rfl)
    · omega
  have K1 : Keep r.h (again N (s.at 3) (s.at 3 + g) r.t r.h) r.t.toNat (r.t.toNat + 3 * st.fields.length) ∧ ∀ i, i < 3 * st.fields.length → (again N (s.at 3) (s.at 3 + g) r.t r.h).getD (r.t.toNat + i) 0 = s.h.getD ((s.at 3).toNat + i) 0 := by
    by_cases z : st.fields.length = 0
    · have e0 : again N (s.at 3) (s.at 3 + g) r.t r.h = r.h := by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
        rw [again, if_neg (by rw [lt64]; omega)]
      rw [e0]; exact ⟨Keep.refl _ _ _, fun i hi => absurd hi (by omega)⟩
    · obtain ⟨k1, k2⟩ := again_cells (3 * st.fields.length) N (s.at 3) (s.at 3 + g) r.t r.h q3 (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨k1, fun i hi => (k2 i hi).trans (z2.cells (by omega))⟩
  obtain ⟨k1, k2⟩ := K1
  generalize again N (s.at 3) (s.at 3 + g) r.t r.h = h1 at k1 k2 ⊢
  -- the line
  have K2 : Keep s.h h1 P.toNat (r.t.toNat + 3 * st.fields.length) := z2.then k1 z3 (by omega)
  have line1 : Str h1 (s.at 4) (s.at 5) wl := OldP.keep A (K2.wide _ _ (Nat.le_refl _) (by omega)) (Nat.le_refl _) l3 l2
  obtain ⟨m1, m2⟩ := again_eq wl N (s.at 4) (s.at 5) (r.t + g) h1 line1 (by omega) (by rw [K2.1]; exact L.short) (by rw [K2.1, hs]; omega) (by have l3' := l3; unfold Live at l3'; unfold Apart at A; omega) _ (by rw [q2, q1])
  generalize again N (s.at 4) (s.at 5) (r.t + g) h1 = h2 at m1 m2 ⊢
  generalize r.t + g + (s.at 5 - s.at 4) = u at q2 m1 m2 ⊢
  rw [q1] at m2
  have K3 : Keep s.h h2 P.toNat u.toNat := K2.then m2 (by omega) (by omega)
  -- the texts of the fields
  rcases moveF_eq (Z := False) (u := (s.at 7).toNat) (lo := s.lo) (p := s.p) (P := P.toNat) (cc := s.at 7) (e := e) rfl A st.fields N r.t (r.t + g) u h2 q1 z3 (by omega) (by rw [K3.1]; exact L.short) (by rw [K3.1]; omega) (by omega) (by omega) (fun j x hx => by
      have jl := (List.getElem?_eq_some_iff.1 hx).1
      rw [m2.cells (.inl (by omega)), m2.cells (.inl (by omega)), m2.cells (.inl (by omega)), Nat.add_assoc, Nat.add_assoc, k2 _ (by omega), k2 _ (by omega), k2 _ (by omega), ← Nat.add_assoc, ← Nat.add_assoc]
      exact (show VarR False s.h (Live s) _ _ _ x from .inr ((isV_R _ _ _ _ _).1 (S.fields j x hx))).mono fun w sw o => ⟨OldP.keep A (K3.wide _ _ (Nat.le_refl _) (by omega)) (Nat.le_refl _) o sw, o⟩) with z | ⟨y1, y2, y3, y4, y5, y6⟩
  · rw [z, if_pos (by decide)]; exact Sim.full _
  rw [y1, if_neg (by decide)]
  rw [q1] at y3
  generalize moveF N r.t (r.t + g) (s.at 7) e u h2 = y at y2 y3 y4 y5 y6 ⊢
  -- the new state
  have vl : r.b.length = s.v.length := z5.1
  generalize hs2 : Mem.mk (bset (bset (bset (bset (bset (bset r.b 0 y.t) 1 e) 3 r.t) 4 (r.t + g)) 5 u) 9 (y.t + (e - y.t) / 2)) y.h s.o = s2
  have at' : ∀ j, s2.at j = if j = 9 then y.t + (e - y.t) / 2 else if j = 5 then u else if j = 4 then r.t + g else if j = 3 then r.t else if j = 1 then e else if j = 0 then y.t else r.b.getD j 0 := by
    intro j; subst hs2
    have l0 : ∀ (b : Buf) (i x : UInt64), (bset b i x).length = b.length := bset_len
    show List.getD _ j 0 = _
    rw [getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega),
      getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat, eq_comm (b := j)]
  have a0 : s2.at 0 = y.t := by rw [at']; rfl
  have a1 : s2.at 1 = e := by rw [at']; rfl
  have a2 : s2.at 2 = s.at 2 := by rw [at']; exact v0 2 (by omega)
  have a3 : s2.at 3 = r.t := by rw [at']; rfl
  have a4 : s2.at 4 = r.t + g := by rw [at']; rfl
  have a5 : s2.at 5 = u := by rw [at']; rfl
  have a6 : s2.at 6 = s.at 6 := by rw [at']; exact v0 6 (by omega)
  have a7 : s2.at 7 = s.at 7 := by rw [at']; exact v0 7 (by omega)
  have a8 : s2.at 8 = s.at 8 := by rw [at']; exact v0 8 (by omega)
  have a11 : s2.at 11 = s.at 11 := by rw [at']; exact v0 11 (by omega)
  have a10 : s2.at 10 = s.at 10 := by rw [at']; exact v0 10 (by omega)
  have big : ∀ j, 12 ≤ j → s2.at j = r.b.getD j 0 := fun j hj => by rw [at', if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hh : s2.h = y.h := by subst hs2; rfl
  have oo : s2.o = s.o := by subst hs2; rfl
  have vv : s2.v.length = s.v.length := by subst hs2; simp only [bset_len]; exact vl
  have p2 : s2.p = y.t.toNat := by unfold Mem.p; rw [a0]
  have w := which (by omega)
  have lo2 : s2.lo = P.toNat := by
    unfold Mem.lo; rw [a1, a7, a8]; rcases w with ⟨w1, w2⟩ | ⟨w1, w2, w3⟩
    · rw [if_pos w2, w1]
    · rw [if_neg w3, w1]
  have live2 : ∀ {a b : UInt64} {T : Nat}, NewP (s.at 7).toNat P.toNat T a b → T ≤ y.t.toNat → Live s2 a b := by intro a b T o ht; unfold NewP at o; unfold Live; rw [a7, lo2, p2]; omega
  have low2 : ∀ k, k < r.t.toNat → y.h.getD k 0 = r.h.getD k 0 := fun k hk => by rw [y3 k (.inl hk), m2.cells (.inl (by omega)), k1.cells (.inl hk)]
  have up2 : ∀ {a b : UInt64} (w), Str r.h a b w → NewP (s.at 7).toNat P.toNat r.t.toNat a b → Str y.h a b w ∧ Live s2 a b := fun w sw o =>
    ⟨⟨sw.1, by rw [y2, K3.1, hs]; have := sw.2.1; omega, fun k hk => by rw [low2 _ (by have := sw.1; unfold NewP at o; omega)]; exact sw.2.2 k hk⟩, live2 o (by omega)⟩
  have kind' : ∀ j x, 0 < j → c.names[j]? = some x → r.b.getD (12 + 3 * j) 0 = s.at (12 + 3 * j) := by
    intro j x j0 hx
    have V := z6 j x j0 hx
    by_cases k5 : s.at (12 + 3 * j) = 5
    · rw [if_pos k5] at V; rw [k5]; exact V.1
    · rw [if_neg k5] at V; exact V.1
  refine Sim.ok rfl ⟨⟨by rw [hh, y2, K3.1, hs], by subst hs2; in_front (L.cached.keep z5 (by omega)), by rw [vv]; exact vf, L.named, by rw [a7]; exact low, by rw [a8]; exact mid, by rw [lo2, p2, a1, a8]; exact ⟨by omega, y5, by rcases w with w | w; exact .inl w.2; exact .inr w.2.1⟩, by rw [a10]; exact fl, fun i hi => ?_, ?_⟩,
    fun j x j0 hx => ?_, ⟨fun j x j0 hx => ?_, fun j x j0 hx k5 => ?_, S.arrays.own, S.arrays.nf, by rw [big _ (by omega), v0 14 (by omega)]; exact S.arrays.start, by rw [big _ (by omega), v0 _ (.inr (by omega))]; exact S.arrays.deep, ⟨Z.map (·.2), ⟨by rw [big _ (by omega), v0 13 (by omega), List.length_map]; exact T.count, fun j x hx => ?_, T.uniq⟩, T.rels, T.hid⟩⟩, by rw [a2, a3, p2, lo2]; exact ⟨ct.1, by omega, .inr z3⟩, fun j x hx => ?_, ⟨wl, by rw [a11]; exact l1, ?_, ?_⟩, by rw [oo]; exact S.out, by rw [a6]; exact S.status, fun k hk => ?_⟩ rfl
  · rw [hh, low2 _ (by omega), z2.cells (.inl (by omega))]; exact L.consts i hi
  · rw [big 12 (by omega), v0 12 (by omega)]; exact L.zero
  · have V := (z6 j x j0 hx)
    rw [big _ (by omega), big _ (by omega), big _ (by omega)]
    by_cases k5 : s.at (12 + 3 * j) = 5
    · rw [if_pos k5] at V
      exact .inl ⟨.inr V.1, ((S.vars j x j0 hx).resolve_right fun V => absurd k5 V.kind.2).2⟩
    · rw [if_neg k5] at V
      have V2 := V.2.mono (h' := y.h) (Q := Live s2) up2
      exact V2.imp (fun z => ⟨.inl z.2.1, z.2.2⟩) fun z => (isV_R _ _ _ _ _).2 (by rw [hh]; exact z)
  · rw [big _ (by omega), kind' j x j0 hx]; exact S.arrays.kinds j x j0 hx
  · have V := (z6 j x j0 hx)
    rw [big _ (by omega), kind' j x j0 hx] at k5
    rw [if_pos k5] at V
    obtain ⟨_, _, b1, b2⟩ := V
    rw [big _ (by omega), big _ (by omega), hh]; exact up2 _ b1 b2
  · rw [List.getElem?_map] at hx
    cases hz : Z[j]? with
    | none => rw [hz] at hx; cases hx
    | some z =>
      rw [hz] at hx; cases hx
      obtain ⟨E, e1⟩ := elt j z hz
      have h1 := x6 (2 * j) _ (by rw [(two Z j).1, hz]; rfl)
      have h2 := x6 (2 * j + 1) _ (by rw [(two Z j).2, hz]; rfl)
      rw [show c.f + 3 * (2 * j) = c.f + 6 * j by omega] at h1
      rw [show c.f + 3 * (2 * j + 1) = c.f + 6 * j + 3 by omega] at h2
      obtain ⟨k1, _, k3, k4⟩ := h1
      refine ⟨E.own, by rw [big _ (by omega), k1, ← e1]; exact E.tag, by rw [big _ (by omega), big _ (by omega), hh]; exact up2 _ k3 k4, ?_⟩
      rw [big _ (by omega), big _ (by omega), big _ (by omega)]
      rcases VarR.mono (h' := y.h) (Q := Live s2) h2 up2 with z | z
      · exact z.1.elim
      · exact (isV_R _ _ _ _ _).2 (by rw [hh]; exact z)
  · rw [a3, hh]
    rcases (y6 j x hx).mono (h' := y.h) (Q := Live s2) fun w sw o => ⟨sw, live2 o (Nat.le_refl _)⟩ with z | z
    · exact z.1.elim
    · exact (isV_R _ _ _ _ _).2 (by rw [hh]; exact z)
  · rw [a4, a5, hh]; exact ⟨m1.1, by rw [y2]; exact m1.2.1, fun k hk => by rw [y3 _ (.inr (.inl (by have := m1.1; omega)))]; exact m1.2.2 k hk⟩
  · rw [a4, a5]; unfold Live; rw [lo2, p2]; omega
  · rw [big _ (by omega), v0 _ (.inr (by omega))]; exact S.open' k hk

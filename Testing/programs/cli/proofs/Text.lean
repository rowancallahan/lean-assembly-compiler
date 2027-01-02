-- uses: Seg
/-! The proofs of lib/Text.lean. -/
theorem copy_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → copy n x i e o = o ++ l := by
  induction l with
  | nil => intro n x i e o h _; cases n <;> simp [copy, h.nil]
  | cons b l ih =>
    intro n x i e o h hn
    cases n with
    | zero => simp at hn
    | succ n => obtain ⟨h1, h2, h3, _⟩ := h.cons; rw [copy, if_pos h1, ih n x _ e _ h3 (by simpa using hn), h2, put_eq, u8]; simp
theorem copy_all {x i e l} (h : Seg x i e l) (o : List UInt8) : copy (len' x) x i e o = o ++ l := copy_eq l _ x i e o h h.fuel
/-- a text is empty, or a line without a newline, or a line, a newline and a text -/
theorem lineCases (l : List UInt8) : 10 ∉ l ∨ ∃ a b, l = a ++ 10 :: b ∧ 10 ∉ a := by
  induction l with
  | nil => exact .inl (by simp)
  | cons c l ih =>
    by_cases hc : c = 10
    · exact .inr ⟨[], l, by simp [hc], by simp⟩
    · rcases ih with h | ⟨a, b, h, h'⟩
      · exact .inl (by simp [h, Ne.symm hc])
      · exact .inr ⟨c :: a, b, by simp [h], by simp [h', Ne.symm hc]⟩
theorem lineEnd_eq (a : List UInt8) (ha : 10 ∉ a) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64), Seg x i j a → (j = e ∨ j < e ∧ rd x j = 10) → a.length < n → lineEnd n x i e = j := by
  induction a with
  | nil =>
    intro n x i j e h h' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    cases h.nil_eq
    rcases h' with rfl | ⟨h1, h2⟩
    · simp [lineEnd]
    · simp [lineEnd, h2]
  | cons b a ih =>
    intro n x i j e h h' hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    have hie : i < e := by rcases h' with rfl | ⟨h4, _⟩ <;> simp only [lt64] at * <;> omega
    simp at ha
    have hb : ¬ b.toUInt64 = 10 := by rw [show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, u8c]; exact Ne.symm ha.1
    rw [lineEnd, if_pos (by simp [hie, h2, hb]), ih ha.2 n x _ j e h3 h' (by simpa using hn)]
theorem linesOf_last (a : List UInt8) (ha : 10 ∉ a) : ∀ l, linesOf l a = if l ++ a = [] then [] else [l ++ a] := by
  induction a with
  | nil => intro l; simp [linesOf]
  | cons b a ih => intro l; simp at ha; rw [linesOf, if_neg (Ne.symm ha.1), ih ha.2]; simp
theorem linesOf_cons (a b : List UInt8) (ha : 10 ∉ a) : ∀ l, linesOf l (a ++ 10 :: b) = (l ++ a) :: linesOf [] b := by
  induction a with
  | nil => intro l; simp [linesOf]
  | cons c a ih => intro l; simp at ha; rw [List.cons_append, linesOf, if_neg (Ne.symm ha.1), ih ha.2]; simp
/-- the lines of a text -/
def lines (x : List UInt8) : List (List UInt8) := linesOf [] x
theorem lines_nil : lines [] = [] := rfl
/-- one step of every loop over lines: the line `a` from i to `lineEnd`, and the rest `b` from there on -/
theorem line_step {x i e l} (h : Seg x i e l) (hl : l ≠ []) :
    ∃ a b, lines l = a :: lines b ∧ 10 ∉ a ∧ b.length < l.length ∧ Seg x i (lineEnd (len' x) x i e) a ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e b ∧
      ((l = a ∧ b = []) ∨ l = a ++ 10 :: b) := by
  have hle := h.le
  rcases lineCases l with h1 | ⟨a, b, rfl, h1⟩
  · have hj : lineEnd (len' x) x i e = e ∨ l.length = len' x := by
      by_cases hf : l.length < len' x
      · exact .inl (lineEnd_eq l h1 _ x i e e h (.inl rfl) hf)
      · exact .inr (Nat.le_antisymm h.fuel (Nat.le_of_not_lt hf))
    have hj : lineEnd (len' x) x i e = e := by
      rcases hj with hj | hj
      · exact hj
      · -- the line is the whole block: its last step runs out of fuel at e
        have key : ∀ (a : List UInt8), 10 ∉ a → ∀ i, Seg x i e a → lineEnd a.length x i e = e := by
          intro a; induction a with
          | nil => intro _ i h; simp [lineEnd, h.nil_eq]
          | cons c a ih =>
            intro ha i h; obtain ⟨h1, h2, h3, _⟩ := h.cons; simp at ha
            have hb : ¬ c.toUInt64 = 10 := by rw [show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, u8c]; exact Ne.symm ha.1
            rw [List.length_cons, lineEnd, if_pos (by simp [h1, h2, hb])]; exact ih ha.2 _ h3
        rw [← hj]; exact key l h1 i h
    refine ⟨l, [], ?_, h1, by cases l <;> simp at *, by rw [hj]; exact h, ?_, .inl ⟨rfl, rfl⟩⟩
    · rw [lines, linesOf_last l h1]; simp [hl, lines, linesOf]
    · rw [hj, nextLine, if_neg (by rw [lt64]; omega)]; exact Seg.none h.1 (by omega)
  · obtain ⟨j, h2, h3⟩ := h.append
    obtain ⟨h4, h5, h6, _⟩ := h3.cons
    have hj := lineEnd_eq a h1 (len' x) x i j e h2 (.inr ⟨h4, h5⟩) (by have := h.fuel; simp at this; omega)
    refine ⟨a, b, linesOf_cons a b h1 [], h1, by simp; omega, by rw [hj]; exact h2, ?_, .inr rfl⟩
    rw [hj, nextLine, if_pos h4]; exact h6
/-- induction for loops over lines: the rest of a text is shorter -/
theorem byLines {P : List UInt8 → Prop} (nil : P []) (more : ∀ l, l ≠ [] → (∀ b, b.length < l.length → P b) → P l) (l : List UInt8) : P l := by
  have h : ∀ n (l : List UInt8), l.length ≤ n → P l := by
    intro n; induction n with
    | zero => intro l h; rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]; exact nil
    | succ n ih =>
      intro l h; by_cases q : l = []
      · rw [q]; exact nil
      · exact more l q fun b hb => ih b (by omega)
  exact h _ l (Nat.le_refl _)
theorem Seg.pos {x i e l} (h : Seg x i e l) (hl : l ≠ []) : i < e := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => exact h.cons.1
theorem lines_le (l : List UInt8) : (lines l).length ≤ l.length := by
  induction l using byLines with
  | nil => simp [lines_nil]
  | more l hl ih =>
    rcases lineCases l with h | ⟨a, b, rfl, h⟩
    · rw [lines, linesOf_last l h]; cases l <;> simp at *
    · rw [lines, linesOf_cons a b h, List.length_cons]; have := ih b (by simp; omega); simp only [lines] at this; simp; omega
theorem lines_ne {l : List UInt8} (h : l ≠ []) : lines l ≠ [] := by
  rcases lineCases l with h1 | ⟨a, b, rfl, h1⟩
  · rw [lines, linesOf_last l h1]; simp [h]
  · rw [lines, linesOf_cons a b h1]; simp
theorem num_succ (a : UInt64) (h : a.toNat + 1 < 2 ^ 64) : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
/-- a text without a newline -/
theorem lineEnd_iff {x p q w} (h : Seg x p q w) : lineEnd (len' x) x p q = q ↔ 10 ∉ w := by
  by_cases h0 : w = []
  · subst h0; cases h.nil_eq; cases len' x <;> simp [lineEnd]
  · obtain ⟨a, b, _, h2, h3, h4, _, h6⟩ := line_step h h0
    have l1 := h.le; have l2 := h4.le
    rcases h6 with ⟨h6, _⟩ | h6
    · subst h6; exact ⟨fun _ => h2, fun _ => UInt64.toNat_inj.1 (by omega)⟩
    · subst h6; constructor
      · intro q; rw [q] at l2; simp at l1; omega
      · intro q; simp at q

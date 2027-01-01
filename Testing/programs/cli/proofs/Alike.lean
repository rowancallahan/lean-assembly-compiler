-- uses: Collapse Text
/-! lib/Alike.lean compares two pieces of the block with every run of blanks as one -/
theorem blank_byte' : ∀ c : UInt8, (blank c.toUInt64 == 1) = isBlank c ∧ (blank c.toUInt64 == 0) = !isBlank c := allBytes (by decide)
theorem skip_eq {x e} (l : List UInt8) : ∀ (n : Nat) (i : UInt64), Seg x i e l → l.length < n → Seg x (skip n x i e) e (l.dropWhile isBlank) := by
  induction l with
  | nil =>
    intro n i h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [skip, if_neg (by simp [h.nil])]; exact h
  | cons c l ih =>
    intro n i h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    rw [skip, h2, (blank_byte' c).1, List.dropWhile_cons]
    by_cases q : isBlank c = true
    · rw [if_pos (by simp [h1, q]), if_pos q]; exact ih n (i + 1) h3 (by simpa using hn)
    · rw [if_neg (by simp [q]), if_neg q]; exact h
theorem collapse_blank (c : UInt8) (l : List UInt8) (h : isBlank c = true) : collapse (c :: l) = 32 :: collapse (l.dropWhile isBlank) := by rw [collapse, if_pos h]
theorem collapse_other (c : UInt8) (l : List UInt8) (h : ¬ isBlank c = true) : collapse (c :: l) = c :: collapse l := by rw [collapse, if_neg h]
theorem collapse_nil (l : List UInt8) : collapse l = [] ↔ l = [] := by
  cases l with
  | nil => simp [collapse]
  | cons c l => rw [collapse]; split <;> simp
theorem alike_eq {x e d} (n : Nat) : ∀ (a b : List UInt8) (i j : UInt64), Seg x i e a → Seg x j d b → a.length < n → alike n x i e j d = if collapse a = collapse b then 1 else 0 := by
  induction n with
  | zero => intro a b i j _ _ h; omega
  | succ n ih =>
    intro a b i j h h' hn
    rw [alike]
    cases a with
    | nil =>
      cases b with
      | nil => rw [if_neg (by simp [h.nil]), if_neg (by simp [h.nil, h'.nil])]; simp
      | cons c b =>
        have := h'.cons.1
        rw [if_neg (by simp [h.nil]), if_pos (by simp [this]), if_neg (fun q => by rw [show collapse [] = [] by simp [collapse]] at q; have := (collapse_nil _).1 q.symm; cases this)]
    | cons c a =>
      obtain ⟨h1, h2, h3, _⟩ := h.cons
      cases b with
      | nil =>
        rw [if_neg (by simp [h'.nil]), if_pos (by simp [h1]), if_neg (fun q => by rw [show collapse [] = [] by simp [collapse]] at q; have := (collapse_nil _).1 q; cases this)]
      | cons c' b =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        rw [if_pos (by simp [h1, g1]), h2, g2, (blank_byte' c).1, (blank_byte' c').1, (blank_byte' c).2]
        simp only [List.length_cons] at hn
        by_cases q : isBlank c = true ∧ isBlank c' = true
        · have la := dropWhile_le isBlank a
          have N : (1099511627776 : Nat) = 1099511627776 := rfl
          have fa : a.length < 1099511627776 := by have := h3.le; omega
          have fb : b.length < 1099511627776 := by have := g3.le; omega
          rw [if_pos (by simp [q.1, q.2]), ih _ _ _ _ (skip_eq a _ _ h3 fa) (skip_eq b _ _ g3 fb) (by omega), collapse_blank _ _ q.1, collapse_blank _ _ q.2]
          simp
        · rw [if_neg (by simpa using q)]
          by_cases same : c = c' ∧ ¬ isBlank c = true
          · obtain ⟨rfl, nb⟩ := same
            rw [if_pos (by simp [nb]), ih a b _ _ h3 g3 (by omega), collapse_other _ _ nb, collapse_other _ _ nb]
            simp
          · rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, u8c, Bool.not_eq_true']; intro r; exact same ⟨r.1, by simp [r.2]⟩), if_neg]
            intro r
            by_cases b1 : isBlank c = true
            · have b2 : ¬ isBlank c' = true := fun b2 => q ⟨b1, b2⟩
              rw [collapse_blank _ _ b1, collapse_other _ _ b2, List.cons.injEq] at r
              exact b2 (by rw [← r.1]; decide)
            · by_cases b2 : isBlank c' = true
              · rw [collapse_other _ _ b1, collapse_blank _ _ b2, List.cons.injEq] at r
                exact b1 (by rw [r.1]; decide)
              · rw [collapse_other _ _ b1, collapse_other _ _ b2, List.cons.injEq] at r
                exact same ⟨r.1, b1⟩

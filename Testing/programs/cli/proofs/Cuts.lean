-- uses: Text
/-! ## Lines
A line goes up to its newline, which is a part of it; only the last one can be without it. So a text is its lines one after the other (`cuts_flat`), and a last line without a newline is not equal to one with it. -/
abbrev Line := List UInt8
def cuts : List UInt8 → List Line
  | [] => []
  | c :: l => if c = 10 then [10] :: cuts l else match cuts l with
    | [] => [[c]]
    | a :: t => (c :: a) :: t
theorem cuts_flat (l : List UInt8) : (cuts l).flatten = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [cuts]; split
    · next h => subst h; simp [ih]
    · split
      · next h => rw [h] at ih; simp at ih; simp [ih]
      · next h => rw [h] at ih; simp at ih ⊢; exact ih
theorem cuts_ne {l : List UInt8} (h : l ≠ []) : cuts l ≠ [] := fun q => h (by have := cuts_flat l; rw [q] at this; exact this.symm)
theorem cuts_line (a b : List UInt8) (h : 10 ∉ a) : cuts (a ++ 10 :: b) = (a ++ [10]) :: cuts b := by
  induction a with
  | nil => rw [List.nil_append, cuts, if_pos rfl]; rfl
  | cons c a ih => simp at h; rw [List.cons_append, cuts, if_neg (Ne.symm h.1), ih h.2]; rfl
theorem cuts_last (a : List UInt8) (h : 10 ∉ a) (h0 : a ≠ []) : cuts a = [a] := by
  induction a with
  | nil => exact absurd rfl h0
  | cons c a ih =>
    simp at h; rw [cuts, if_neg (Ne.symm h.1)]
    by_cases q : a = []
    · subst q; rfl
    · rw [ih h.2 q]
/-- the first line of a text in the block, and the rest of it -/
theorem line_cut {x i e l} (h : Seg x i e l) (hl : l ≠ []) : ∃ c d, Seg x i (nextLine (lineEnd (len' x) x i e) e) c ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e d ∧ cuts l = c :: cuts d ∧ l = c ++ d ∧ c ≠ [] := by
  obtain ⟨a, d, h1, h2, h3, h4, h5, h6⟩ := line_step h hl
  obtain ⟨c, c1, c2⟩ : ∃ c, cuts l = c :: cuts d ∧ l = c ++ d := by
    rcases h6 with ⟨rfl, rfl⟩ | rfl
    · exact ⟨l, cuts_last l h2 hl, by simp⟩
    · exact ⟨a ++ [10], cuts_line a d h2, by simp⟩
  have c3 : c ≠ [] := by rintro rfl; have := congrArg List.length c2; simp at this; omega
  obtain ⟨u, u1, u2⟩ := (h.of_eq c2).append
  have : u = nextLine (lineEnd (len' x) x i e) e := UInt64.toNat_inj.1 (by have := u2.le; have := h5.le; omega)
  subst this
  exact ⟨c, d, u1, h5, c1, c2, c3⟩
theorem cuts_count (l : List UInt8) : (cuts l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons c l ih =>
    rw [cuts]; split
    · simp; omega
    · split
      · simp
      · next h => rw [h] at ih; simp at ih ⊢; omega
theorem cuts_some (l : List UInt8) : ∀ c ∈ cuts l, c ≠ [] := by
  induction l with
  | nil => intro c h; cases h
  | cons a l ih =>
    intro c h; rw [cuts] at h; split at h
    · rcases List.mem_cons.1 h with rfl | h; simp; exact ih c h
    · split at h
      · simp at h; simp [h]
      · next w => rw [w] at ih; rcases List.mem_cons.1 h with rfl | h; simp; exact ih c (List.mem_cons_of_mem _ h)

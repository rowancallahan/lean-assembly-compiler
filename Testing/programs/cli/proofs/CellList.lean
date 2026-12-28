/-- the parts of a text between the bytes that `q` says yes to; `p` is the part already read -/
def cells (q : UInt8 → Bool) (p : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [p]
  | b :: l => if q b then p :: cells q [] l else cells q (p ++ [b]) l
theorem cellCases (q : UInt8 → Bool) (l : List UInt8) : (∀ b ∈ l, ¬ q b) ∨ ∃ a c b, l = a ++ c :: b ∧ (∀ b ∈ a, ¬ q b) ∧ q c := by
  induction l with
  | nil => exact .inl (by simp)
  | cons c l ih =>
    by_cases hc : q c
    · exact .inr ⟨[], c, l, rfl, by simp, hc⟩
    · rcases ih with h | ⟨a, d, b, h1, h2, h3⟩
      · exact .inl (by simpa [hc] using h)
      · exact .inr ⟨c :: a, d, b, by simp [h1], by simpa [hc] using h2, h3⟩
theorem cells_all (q : UInt8 → Bool) (a : List UInt8) (h : ∀ b ∈ a, ¬ q b) : ∀ p, cells q p a = [p ++ a] := by
  induction a with
  | nil => intro p; simp [cells]
  | cons b a ih => intro p; simp only [List.forall_mem_cons] at h; rw [cells, if_neg h.1, ih h.2]; simp
theorem cells_cut (q : UInt8 → Bool) (a : List UInt8) (c : UInt8) (b : List UInt8) (h : ∀ b ∈ a, ¬ q b) (hc : q c) : ∀ p, cells q p (a ++ c :: b) = (p ++ a) :: cells q [] b := by
  induction a with
  | nil => intro p; simp [cells, hc]
  | cons d a ih => intro p; simp only [List.forall_mem_cons] at h; rw [List.cons_append, cells, if_neg h.1, ih h.2]; simp
theorem cells_ne (q p l) : cells q p l ≠ [] := by
  induction l generalizing p with
  | nil => simp [cells]
  | cons b l ih => rw [cells]; split
                   · simp
                   · exact ih _

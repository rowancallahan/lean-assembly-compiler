/-- blocks of the same length, one after another -/
theorem blocks (w : Nat) (f : Nat → List UInt8) (n : Nat) (hf : ∀ k, (f k).length = w) : ((List.range n).flatMap f).length = n * w ∧
    ∀ k j, k < n → j < w → ((List.range n).flatMap f).getD (k * w + j) 0 = (f k).getD j 0 := by
  induction n with
  | zero => exact ⟨by simp, fun k j h => by omega⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, hf, Nat.succ_mul], fun k j hk hj => ?_⟩
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    by_cases h : k < n
    · have : (k + 1) * w ≤ n * w := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      rw [List.getElem?_append_left (by rw [ih.1]; omega)]; exact ih.2 k j h hj
    · have : k = n := by omega
      subst this; rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left]

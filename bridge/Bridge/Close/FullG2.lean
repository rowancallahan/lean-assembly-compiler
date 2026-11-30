import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem dedupRK_sub (xs : List RK) : ∀ x ∈ dedupRK xs, x ∈ xs := by
  have key : ∀ (xs acc : List RK) (x : RK),
      x ∈ xs.foldl (fun acc x => if acc.any (fun y => decide (y.toG = x.toG)) then acc else acc ++ [x]) acc →
        x ∈ acc ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc x hx; simpa using hx
    | cons a xs ih =>
      intro acc x hx
      simp only [List.foldl_cons] at hx
      split at hx
      · rcases ih acc x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases ih (acc ++ [a]) x hx with h | h
        · simp at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [h])
        · exact Or.inr (List.mem_cons_of_mem _ h)
  intro x hx
  rcases key xs [] x hx with h | h
  · simp at h
  · exact h

theorem defRecs_thmRK {sig kf e} {x : RK} (hx : x ∈ defRecs sig kf e)
    (hk : (∃ t k h, x = .aux t k h) ∨ (∃ envTs A B S rhs a0 b0 k n h, x = .cs envTs A B S rhs a0 b0 k n h)) :
    ∃ t ∈ defEqs sig kf e, thmRK t = some x := by
  obtain ⟨n, ty, val⟩ := e
  have hnotit : ∀ t, itRK t ≠ some x := by
    intro t ht
    unfold itRK at ht
    split at ht <;> try simp at ht
    split at ht <;> simp at ht
    subst ht
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;> cases h
  unfold defRecs at hx
  unfold defEqs
  simp only at hx ⊢
  split at hx
  · rename_i ps res hs
    split at hx
    · rename_i b hb
      split at hx
      · rename_i ls Mo fi z T0 s
        split at hx
        · rename_i hc
          simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_singleton] at hx
          rcases hx with (⟨t, _, ht⟩ | ⟨t, ht, ht2⟩) | hx
          · exact absurd ht (hnotit t)
          · refine ⟨t, ?_, ht2⟩
            simp only [hs, hb]
            rw [if_pos hc]
            simp only [List.mem_append]
            exact Or.inl (Or.inr ht)
          · rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;> rw [hx] at h <;> cases h
        · simp at hx
      · rename_i hne
        simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_singleton] at hx
        rcases hx with (⟨t, _, ht⟩ | ⟨t, ht, ht2⟩) | hx
        · exact absurd ht (hnotit t)
        · refine ⟨t, ?_, ht2⟩
          simp only [hs, hb]
          exact List.mem_cons_of_mem _ ht
        · rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;> rw [hx] at h <;> cases h
    · simp at hx
  · simp at hx

theorem genClose_thmRK {kf : Nat} {o : List (String × X × X)} {x : RK} (hx : x ∈ genClose kf o)
    (hk : (∃ t k h, x = .aux t k h) ∨ (∃ envTs A B S rhs a0 b0 k n h, x = .cs envTs A B S rhs a0 b0 k n h)) :
    ∃ t ∈ allEqs kf o, thmRK t = some x := by
  have h1 := dedupRK_sub _ x hx
  rw [List.mem_flatMap] at h1
  obtain ⟨e, he, hxe⟩ := h1
  obtain ⟨t, ht, ht2⟩ := defRecs_thmRK hxe hk
  exact ⟨t, List.mem_flatMap.2 ⟨e, he, ht⟩, ht2⟩

end Bridge.Close

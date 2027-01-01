-- uses: DiffSpec
/-! ## Lists of steps, put together and cut -/
theorem old_app (p r : List Step) : old (p ++ r) = old p ++ old r := by induction p with | nil => rfl | cons c p ih => cases c <;> simp [old, ih]
theorem new_app (p r : List Step) : new (p ++ r) = new p ++ new r := by induction p with | nil => rfl | cons c p ih => cases c <;> simp [new, ih]
theorem pieceOf_app (c : Nat) (s : List Step) : (pieceOf c s).1 ++ (pieceOf c s).2 = s := by
  fun_induction pieceOf c s with
  | case1 d a s run' later' h => simp
  | case2 d a s run' later' h p ih =>
    have : s.takeWhile Step.stays ++ s.dropWhile Step.stays = s := List.takeWhile_append_dropWhile
    simp only [List.cons_append, List.append_assoc]; rw [ih]; exact congrArg _ this
  | case3 s h => rfl
theorem stays_len (t : List Step) (h : ∀ c ∈ t, c.stays = true) : (old t).length = t.length ∧ (new t).length = t.length := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | cons c t ih =>
    have := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    cases c with
    | keep l m => simp [old, new, this]
    | swap d a => have := h _ List.mem_cons_self; cases this

-- uses: Text Files Print Lit
/-- 58 is `:`. The launcher gives stdin the name `-` (45) if there is no file -/
def shown (name file : List UInt8) : List UInt8 := List.replicate 14 58 ++ [10] ++ name ++ [10] ++ List.replicate 14 58 ++ [10] ++ file
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  (0, if args = [[45]] then files.flatten else (List.zipWith shown args files).flatten)
theorem colons_eq (x o : List UInt8) : colons x o = o ++ (List.replicate 14 58 ++ [10]) := by rw [colons, fill_eq _ _ _ _ _ (by decide)]; simp [put]
theorem go_eq {x e} (as : List (List UInt8)) : ∀ (n : Nat) (k p i : UInt64) (fs : List (List UInt8)) (inp o : List UInt8), Seg x p e (words as) → (∀ a ∈ as, 0 ∉ a) → Seg x i (len x) (fs.flatMap (fun f => size4 f.length ++ f) ++ inp) →
    as.length = fs.length → k.toNat = as.length → as.length ≤ n → go n x k p i o = o ++ (List.zipWith shown as fs).flatten := by
  induction as with
  | nil => intro n k p i fs inp o _ _ _ _ hk _; have : k = 0 := UInt64.toNat_inj.1 (by simpa using hk); subst this; cases n <;> simp [go]
  | cons a as ih =>
    intro n k p i fs inp o h hz h' hl hk hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      obtain ⟨g1, _, g3, _⟩ := arg_step h (hz a (by simp))
      obtain ⟨k1, k2, _⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f) ++ inp) (h'.of_eq (by simp))
      have k0 : ¬ k = 0 := fun q => by rw [q] at hk; simp at hk
      simp only [List.length_cons] at hk hl hn
      rw [go, if_neg (by simpa using k0)]
      simp only [copy_all k1, copy_all g1, colons_eq]
      rw [ih n _ _ _ fs inp _ g3 (fun b hb => hz b (by simp [hb])) k2 (by omega) (by rw [(pred_nat k k0).1]; omega) (by omega)]
      simp [shown, put]
/-- as many names as files (that is how the launcher builds the block) -/
theorem more_correct (args fs : List (List UInt8)) (inp : List UInt8) (hf : args.length = fs.length) (h : Fine args fs inp) : m (block args fs inp) = (spec args fs inp).1 :: (spec args fs inp).2 := by
  obtain ⟨h1, h2, h3⟩ := block_at h
  have hz := h.zero
  generalize block args fs inp = x at *
  have rest : ¬ args = [[45]] → go (len' x) x (rd x 0) 1 (argsEnd x) (put [] 0) = 0 :: (List.zipWith shown args fs).flatten := fun _ => by
    have wl : args.length ≤ (words args).length := by
      clear h1 h3 hf h hz ‹¬ args = [[45]]›; induction args with
      | nil => simp
      | cons a as ih => have := ih; simp only [words, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
    exact go_eq args _ _ _ _ fs inp [0] h1 hz h2 hf h3 (by have := h1.fuel; omega)
  rw [m, spec]
  by_cases q : args = [[45]]
  · subst q
    obtain ⟨f, rfl⟩ : ∃ f, fs = [f] := by match fs, hf with | [f], _ => exact ⟨f, rfl⟩
    have w := (atArg h1 (hz [45] (by simp))).1.word 0x2d [45] (by decide)
    obtain ⟨k1, _, _⟩ := file_at (f := f) (l := inp) (h2.of_eq (by simp))
    have r : rd x 0 = 1 := UInt64.toNat_inj.1 (by simpa using h3)
    simp only [r, w]; rw [if_pos (by simp), copy_all k1]; simp [put]
  · have : (rd x 0 == 1 && isArg 8 x 1 0x2d == 1) = false := by
      rw [Bool.eq_false_iff]; intro r; simp only [Bool.and_eq_true] at r
      have r1 : rd x 0 = 1 := by simpa using r.1
      rw [r1] at h3
      match args, h1, h3, hz, q with
      | [a], h1, _, hz, q => rw [(atArg h1 (hz a (by simp))).1.word 0x2d [45] (by decide)] at r; simp at r; exact q (by rw [r.2])
    simp only [this, Bool.false_eq_true, if_false, if_neg q]; exact rest q

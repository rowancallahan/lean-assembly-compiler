-- uses: Text Files
/-- the files one after the other. (The launcher puts stdin where `-` stands, or if there is no file.) -/
def spec (_args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 := (0, files.flatten)
theorem go_eq (fs : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8), Seg x i (len x) (fs.flatMap (fun f => size4 f.length ++ f)) → fs.length ≤ n → go n x i o = o ++ fs.flatten := by
  induction fs with
  | nil => intro n x i o h _; cases n <;> simp [go, Seg.nil h]
  | cons f fs ih =>
    intro n x i o h hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨h1, h2, h3⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f)) (h.of_eq (by simp))
      rw [go, if_pos h3, copy_all h1, ih n x _ _ h2 (by simpa using hn)]; simp
theorem cat_correct (fs : List (List UInt8)) (h : Fine [] fs []) : m (block [] fs []) = (spec [] fs []).1 :: (spec [] fs []).2 := by
  have hs := h.size
  have h0 := (Seg.all _ hs).of_eq (show block [] fs [] = 0 :: (fs.flatMap (fun f => size4 f.length ++ f) ++ []) by simp [block, words])
  have h1 := h0.cons.2.2.1.of_eq (List.append_nil _)
  have hl : ∀ l : List (List UInt8), l.length ≤ (l.flatMap (fun f => size4 f.length ++ f)).length := by
    intro l; induction l with
    | nil => simp
    | cons f l ih => simp [size4] at ih ⊢; omega
  rw [UInt64.zero_add] at h1
  rw [m, go_eq fs _ _ _ _ h1 (Nat.le_trans (hl fs) h1.fuel)]; rfl

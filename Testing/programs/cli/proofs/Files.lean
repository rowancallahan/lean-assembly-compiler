-- uses: Block
/-- a file at i: its bytes are at i + 4, the next file starts where they end -/
theorem file_at {x i e f l} (h : Seg x i e (size4 f.length ++ f ++ l)) : Seg x (i + 4) (i + 4 + size x i) f ∧ Seg x (i + 4 + size x i) e l ∧ i < e := by
  have hl := h.le; simp [size4] at hl
  have hf : f.length < 2 ^ 32 := by omega
  rw [List.append_assoc] at h
  have h0 := h
  obtain ⟨_, a0, h, b0⟩ := h.cons
  obtain ⟨_, a1, h, b1⟩ := h.cons
  obtain ⟨_, a2, h, b2⟩ := h.cons
  obtain ⟨_, a3, h, b3⟩ := h.cons
  have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
  have e4 : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at a2 h a3 b1 b2 b3; rw [e3] at a3 h b2 b3; rw [e4] at h b3
  have hs : (size x i).toNat = f.length := by
    rw [size, a0, a1, a2, a3]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt8, UInt8.toNat_toUInt64, UInt8.toNat_ofNat', UInt64.reduceToNat]; omega
  obtain ⟨j, j1, j2⟩ := Seg.append (a := f) (b := l) h
  have hj := j1.le
  have : i + 4 + size x i = j := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; omega)
  rw [this]; refine ⟨j1, j2, ?_⟩; rw [lt64]; omega
-- (two files, nothing after them)
theorem two_files {x s e f g inp} (h : Seg x s e ([f, g].flatMap (fun f => size4 f.length ++ f) ++ inp)) :
    Seg x (s + 4) (s + 4 + size x s) f ∧ Seg x (s + 4 + size x s + 4) (s + 4 + size x s + 4 + size x (s + 4 + size x s)) g := by
  obtain ⟨h1, h2, _⟩ := file_at (f := f) (l := size4 g.length ++ g ++ inp) (h.of_eq (by simp))
  exact ⟨h1, (file_at h2).1⟩
theorem two_fit {x i d e f g} (h : Seg x i e f) (h' : Seg x (e + 4) d g) : f.length + g.length ≤ len' x := by
  have l1 := h.le; have l2 := h'.le; rw [UInt64.toNat_add] at l2; simp only [UInt64.reduceToNat] at l2; unfold len'; omega

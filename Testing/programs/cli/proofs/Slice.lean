-- uses: Seg
/-! `Slice b i e l`: the numbers i .. e - 1 of the buffer `b` are the list `l`. Appending to the buffer does not change that. -/
def Slice (b : Buf) (i e : UInt64) (l : List UInt64) : Prop := b.length < 2 ^ 60 ∧ ∃ s t, b = s ++ l ++ t ∧ i.toNat = s.length ∧ e.toNat = s.length + l.length
theorem Slice.push {b i e l} (h : Slice b i e l) (c : Buf) (hc : (b ++ c).length < 2 ^ 60) : Slice (b ++ c) i e l := by
  obtain ⟨_, s, t, h1, h2, h3⟩ := h; exact ⟨hc, s, t ++ c, by simp [h1], h2, h3⟩
theorem bsize_eq (b : Buf) (h : b.length < 2 ^ 60) : (bsize b).toNat = b.length := by unfold bsize; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem Slice.nil {b i e} (h : Slice b i e []) : ¬ i < e ∧ i = e := by
  obtain ⟨_, s, t, h1, h2, h3⟩ := h; simp at h3
  exact ⟨by rw [lt64]; omega, UInt64.toNat_inj.1 (by omega)⟩
theorem Slice.cons {b i e a l} (h : Slice b i e (a :: l)) : i < e ∧ bget b i = a ∧ Slice b (i + 1) e l := by
  obtain ⟨h0, s, t, h1, h2, h3⟩ := h
  have hl := congrArg List.length h1; simp at hl h3
  refine ⟨by rw [lt64]; omega, ?_, h0, s ++ [a], t, by simp [h1], ?_, by simp; omega⟩
  · unfold bget; rw [h1, h2]; simp [List.getD_eq_getElem?_getD]
  · rw [UInt64.toNat_add]; simp; omega
theorem Slice.append {b i e k} {l m : List UInt64} (h : Slice b i e (l ++ m)) (hk : k.toNat = i.toNat + l.length) : Slice b i k l ∧ Slice b k e m := by
  obtain ⟨h0, s, t, h1, h2, h3⟩ := h; simp at h3
  exact ⟨⟨h0, s, m ++ t, by simp [h1], h2, by omega⟩, h0, s ++ l, t, by simp [h1], by simp; omega, by simp; omega⟩
theorem Slice.all (b : Buf) (h : b.length < 2 ^ 60) : Slice b 0 (bsize b) b := ⟨h, [], [], by simp, rfl, by rw [bsize_eq b h]; simp⟩
theorem Slice.last {b : Buf} {l : List UInt64} {k : UInt64} (h : (b ++ l).length < 2 ^ 60) (hk : k.toNat = l.length) : Slice (b ++ l) (bsize (b ++ l) - k) (bsize (b ++ l)) l := by
  have := bsize_eq _ h; simp at this
  refine ⟨h, b, [], by simp, ?_, by simp [this]⟩
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
theorem Slice.len {b i e l} (h : Slice b i e l) : i.toNat + l.length = e.toNat ∧ e.toNat ≤ b.length ∧ b.length < 2 ^ 60 := by
  obtain ⟨h0, s, t, h1, h2, h3⟩ := h; have := congrArg List.length h1; simp at this; omega

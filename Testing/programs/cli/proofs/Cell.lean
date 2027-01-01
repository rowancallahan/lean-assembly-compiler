-- uses: Seg
/-! Reading and writing one number of a buffer that is given as `s ++ a :: t`. -/
theorem sub_nat (a b : UInt64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)
theorem add_nat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
theorem bget_at {b : Buf} {i : UInt64} (s : Buf) (a : UInt64) (t : Buf) (h : b = s ++ a :: t) (hi : i.toNat = s.length) : bget b i = a := by
  unfold bget; rw [h, hi]; simp [List.getD_eq_getElem?_getD]
theorem bset_at {b : Buf} {i : UInt64} (s : Buf) (a : UInt64) (t : Buf) (k : UInt64) (h : b = s ++ a :: t) (hi : i.toNat = s.length) : bset b i k = s ++ k :: t := by
  unfold bset; rw [h, hi]; simp
theorem size_at (b : Buf) (h : b.length < 2 ^ 60) : (bsize b).toNat = b.length := by unfold bsize; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem bpush_eq (b : Buf) (a : UInt64) : bpush b a = b ++ [a] := rfl

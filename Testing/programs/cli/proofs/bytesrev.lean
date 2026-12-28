theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = x.length → go n x i o = o ++ (x.take n).reverse := by
  induction n with
  | zero => intro i o h; rw [go]; simp
  | succ n ih =>
    intro i o h
    have e : (len x - i - 1).toNat = n := by
      have h1 : i ≤ len x := UInt64.le_iff_toNat_le.2 (by rw [len_nat x hx]; omega)
      have h2 : (len x - i).toNat = n + 1 := by rw [UInt64.toNat_sub_of_le _ _ h1, len_nat x hx]; omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h2]; simp)), h2]; simp
    have hn : n < x.length := by omega
    rw [go, ih _ _ (idx n _ i h hx), rd_at x _ (by omega), put, u8, List.take_succ_eq_append_getElem hn, List.reverse_append]
    simp only [e, List.append_assoc]; rfl
/-- `bytesrev` is Lean's `List.reverse`. -/
theorem bytesrev_reverse (x : List UInt8) (hx : x.length < 2 ^ 64) : m x = x.reverse := by
  rw [m, go_eq _ x hx 0 [] (by simp [len'])]; simp [len']

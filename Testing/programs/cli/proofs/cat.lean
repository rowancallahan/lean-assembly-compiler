theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = x.length → go n x i o = o ++ x.drop i.toNat := by
  induction n with
  | zero => intro i o h; rw [go, List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ n ih =>
    intro i o h
    rw [go, ih _ _ (idx n _ i h hx), rd_at x i (by omega), drop_at x i (by omega) hx, put, u8, List.append_assoc]; rfl
/-- `cat` gives back its input. -/
theorem cat_id (x : List UInt8) (hx : x.length < 2 ^ 64) : m x = x := by
  rw [m, go_eq _ x hx 0 [] (by simp [len'])]; simp

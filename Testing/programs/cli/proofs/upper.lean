def cap (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
theorem up_eq (b : UInt8) : (up b.toUInt64).toUInt8 = cap b := by
  have h : ∀ k : Fin 256, (up (UInt8.ofFin k).toUInt64).toUInt8 = cap (UInt8.ofFin k) := by decide
  exact h b.toFin
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = x.length → go n x i o = o ++ (x.drop i.toNat).map cap := by
  induction n with
  | zero => intro i o h; rw [go, List.drop_eq_nil_of_le (by omega), List.map_nil, List.append_nil]
  | succ n ih =>
    intro i o h
    rw [go, ih _ _ (idx n _ i h hx), rd_at x i (by omega), drop_at x i (by omega) hx, put, up_eq, List.append_assoc]; rfl
/-- `upper` changes each byte by itself: a to z become A to Z, every other byte stays. -/
theorem upper_map (x : List UInt8) (hx : x.length < 2 ^ 64) : m x = x.map cap := by
  rw [m, go_eq _ x hx 0 [] (by simp [len'])]; simp
/-- Doing it twice changes nothing more. -/
theorem upper_twice (x : List UInt8) (hx : x.length < 2 ^ 64) : m (m x) = m x := by
  have h : ∀ k : Fin 256, cap (cap (UInt8.ofFin k)) = cap (UInt8.ofFin k) := by decide
  rw [upper_map x hx, upper_map _ (by simpa using hx), List.map_map]; exact List.map_congr_left fun b _ => h b.toFin

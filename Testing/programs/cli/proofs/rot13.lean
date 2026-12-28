def turn (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then (b - 52) % 26 + 65 else if 97 ≤ b ∧ b ≤ 122 then (b - 84) % 26 + 97 else b
theorem ro_eq (b : UInt8) : (ro b.toUInt64).toUInt8 = turn b := by
  have h : ∀ k : Fin 256, (ro (UInt8.ofFin k).toUInt64).toUInt8 = turn (UInt8.ofFin k) := by decide
  exact h b.toFin
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = x.length → go n x i o = o ++ (x.drop i.toNat).map turn := by
  induction n with
  | zero => intro i o h; rw [go, List.drop_eq_nil_of_le (by omega), List.map_nil, List.append_nil]
  | succ n ih =>
    intro i o h
    rw [go, ih _ _ (idx n _ i h hx), rd_at x i (by omega), drop_at x i (by omega) hx, put, ro_eq, List.append_assoc]; rfl
/-- `rot13` turns each letter by 13 places and leaves every other byte. -/
theorem rot13_map (x : List UInt8) (hx : x.length < 2 ^ 64) : m x = x.map turn := by
  rw [m, go_eq _ x hx 0 [] (by simp [len'])]; simp
/-- **Twice gives the text back.** -/
theorem rot13_twice (x : List UInt8) (hx : x.length < 2 ^ 64) : m (m x) = x := by
  have h : ∀ k : Fin 256, turn (turn (UInt8.ofFin k)) = UInt8.ofFin k := by decide
  rw [rot13_map x hx, rot13_map _ (by simpa using hx), List.map_map]
  exact (List.map_congr_left fun b _ => h b.toFin).trans (List.map_id x)

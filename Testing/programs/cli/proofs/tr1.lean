def swap (a b c : UInt8) : UInt8 := if c = a then b else c
theorem sw_eq (a b c : UInt8) : (sw a.toUInt64 b.toUInt64 c.toUInt64).toUInt8 = swap a b c := by
  unfold sw swap
  by_cases h : c = a
  · subst h; simp
  · have : ¬ c.toUInt64 = a.toUInt64 := fun e => h (by have := congrArg UInt64.toUInt8 e; rwa [u8, u8] at this)
    simp [h, this]
theorem go_eq (a b : UInt8) (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) (ha : rd x 0 = a.toUInt64) (hb : rd x 2 = b.toUInt64) :
    ∀ (i : UInt64) (o : List UInt8), x.length ≤ i.toNat + n → go n x i o = o ++ (x.drop i.toNat).map (swap a b) := by
  induction n with
  | zero => intro i o h; rw [go, List.drop_eq_nil_of_le (by omega), List.map_nil, List.append_nil]
  | succ n ih =>
    intro i o h
    rw [go]
    by_cases hi : i.toNat < x.length
    · rw [if_pos ((lt_len x i hx).2 hi), ih _ _ (by rw [suc x i hi hx]; omega), rd_at x i hi, drop_at x i hi hx, ha, hb, put, sw_eq, List.append_assoc]; rfl
    · rw [if_neg (fun h' => hi ((lt_len x i hx).1 h')), List.drop_eq_nil_of_le (by omega), List.map_nil, List.append_nil]
/-- `tr1 A B` replaces every A by B and changes nothing else. (The input block is A, 0, B, 0 and then the text.) -/
theorem tr1_map (a b : UInt8) (s : List UInt8) (hs : s.length + 4 < 2 ^ 64) : m (a :: 0 :: b :: 0 :: s) = s.map (swap a b) := by
  rw [m, go_eq a b _ _ (by simpa using hs) rfl rfl 4 [] (by simp [len'])]; rfl

def firstLine : List UInt8 → List UInt8
  | [] => []
  | b :: t => if b = 10 then [10] else b :: firstLine t
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i : UInt64) (o : List UInt8), i.toNat + n = x.length → go n x i o = o ++ firstLine (x.drop i.toNat) := by
  induction n with
  | zero => intro i o h; rw [go, List.drop_eq_nil_of_le (by omega), firstLine, List.append_nil]
  | succ n ih =>
    intro i o h
    have hi : i.toNat < x.length := by omega
    rw [go, ih _ _ (idx n _ i h hx), rd_at x i hi, drop_at x i hi hx, firstLine]
    by_cases hb : x[i.toNat] = 10
    · rw [hb]; rfl
    · have : ¬ x[i.toNat].toUInt64 = 10 := fun e => hb (by have := congrArg UInt64.toUInt8 e; rwa [u8] at this)
      simp only [beq_iff_eq, if_neg this, if_neg hb, put, u8, List.append_assoc]; rfl
/-- `head1` gives the first line, with its newline if it has one. -/
theorem head1_line (x : List UInt8) (hx : x.length < 2 ^ 64) : m x = firstLine x := by
  rw [m, go_eq _ x hx 0 [] (by simp [len'])]; simp
/-- What `firstLine` means: a line and its newline stand at the front, or there is no newline at all. -/
theorem firstLine_spec (x : List UInt8) : (∃ l t, x = l ++ 10 :: t ∧ 10 ∉ l ∧ firstLine x = l ++ [10]) ∨ (10 ∉ x ∧ firstLine x = x) := by
  induction x with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons b x ih =>
    by_cases hb : b = 10
    · exact .inl ⟨[], x, by simp [hb], by simp, by simp [firstLine, hb]⟩
    · rcases ih with ⟨l, t, e, h, f⟩ | ⟨h, f⟩
      · exact .inl ⟨b :: l, t, by simp [e], by simp [h, Ne.symm hb], by simp [firstLine, hb, f]⟩
      · exact .inr ⟨by simp [h, Ne.symm hb], by simp [firstLine, hb, f]⟩

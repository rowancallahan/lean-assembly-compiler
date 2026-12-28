/-! `cp` appends the bytes i .. e - 1. -/
theorem cp_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i e : UInt64) (o : List UInt8), e.toNat ≤ x.length → e.toNat ≤ i.toNat + n →
    cp n x i e o = o ++ (x.drop i.toNat).take (e.toNat - i.toNat) := by
  induction n with
  | zero => intro i e o _ h; rw [cp, show e.toNat - i.toNat = 0 by omega]; simp
  | succ n ih =>
    intro i e o h1 h2
    rw [cp]
    by_cases h : i.toNat < e.toNat
    · have q := suc x i (by omega) hx
      rw [if_pos (UInt64.lt_iff_toNat_lt.2 h), ih _ _ _ h1 (by omega), rd_at x i (by omega), drop_at x i (by omega) hx, put, u8,
        show e.toNat - i.toNat = (e.toNat - (i + 1).toNat) + 1 by omega, List.take_succ_cons, List.append_assoc]; rfl
    · rw [if_neg (fun q => h (UInt64.lt_iff_toNat_lt.1 q)), show e.toNat - i.toNat = 0 by omega]; simp

-- The stored equations Bridge/Bridge/GenRd.lean reads about nano's prelude `rd`, proved in Lean (they hold for every
-- argument, so the general theorem's stream may carry them). Check: lean Testing/denotes_real/RdFacts.lean
def rd (xs : List UInt8) (i : UInt64) : UInt64 := (xs.getD i.toNat 0).toUInt64
theorem rd_nil : ∀ n : Nat, rd [] (UInt64.ofNat n) = UInt64.ofNat 0 := fun _ => rfl
theorem rd_cons_z : ∀ (a : UInt8) (l : List UInt8), rd (a :: l) (UInt64.ofNat 0) = a.toUInt64 := fun _ _ => rfl
theorem rd_cons_s : ∀ (a : UInt8) (l : List UInt8) (n : Nat),
    rd (a :: l) (UInt64.ofNat (n % 18446744073709551615 + 1)) = rd l (UInt64.ofNat (n % 18446744073709551615)) := by
  intro a l n
  have h : n % 18446744073709551615 < 18446744073709551615 := Nat.mod_lt _ (by decide)
  have e1 : (UInt64.ofNat (n % 18446744073709551615 + 1)).toNat = n % 18446744073709551615 + 1 := by
    simp [UInt64.toNat_ofNat']; omega
  have e2 : (UInt64.ofNat (n % 18446744073709551615)).toNat = n % 18446744073709551615 := by
    simp [UInt64.toNat_ofNat']; omega
  simp only [rd, e1, e2, List.getD_cons_succ]

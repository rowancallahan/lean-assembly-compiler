/-! Numbers of 64 bits as natural numbers. -/
theorem ad (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
theorem mu (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h
theorem lt' (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
theorem eq' (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt64.toNat_inj]

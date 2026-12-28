/-- a number as decimal digits, without leading zeros -/
def digits (n : Nat) : List UInt8 := if n < 10 then [(48 + n).toUInt8] else digits (n / 10) ++ [(48 + n % 10).toUInt8]
theorem dec_eq (n : Nat) (x : List UInt8) : ∀ (v : UInt64) (o : List UInt8), v.toNat < 10 ^ n → 0 < n → dec n x v o = o ++ digits v.toNat := by
  induction n with
  | zero => intro v o _ h; omega
  | succ n ih =>
    intro v o h _
    have d1 : ∀ w : UInt64, w.toNat < 10 → (48 + w).toUInt8 = (48 + w.toNat).toUInt8 := fun w hw => UInt8.toNat_inj.1 (by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_add]; simp only [UInt64.reduceToNat, Nat.toUInt8, UInt8.toNat_ofNat']; omega)
    rw [dec, digits]
    by_cases hv : v.toNat < 10
    · rw [if_pos ((UInt64.lt_iff_toNat_lt).2 hv), if_pos hv, put, d1 v hv]
    · have e2 : (v % 10).toNat = v.toNat % 10 := by rw [UInt64.toNat_mod]; rfl
      have e1 : (v / 10).toNat = v.toNat / 10 := by rw [UInt64.toNat_div]; rfl
      have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with h' | h'; · subst h'; simp at h; omega
                            · exact h'
      rw [if_neg (fun q => hv ((UInt64.lt_iff_toNat_lt).1 q)), if_neg hv, put, ih _ _ (by rw [e1]; rw [Nat.pow_succ] at h; omega) hn, e1, d1 _ (by omega), e2, List.append_assoc]
theorem dec20 (x : List UInt8) (v : UInt64) (o : List UInt8) : dec 20 x v o = o ++ digits v.toNat := dec_eq 20 x v o (Nat.lt_trans (UInt64.toNat_lt v) (by decide)) (by decide)
/-- `n` in decimal, with spaces in front until it is `w` wide -/
def padded (w n : Nat) : List UInt8 := List.replicate (w - (digits n).length) 32 ++ digits n
theorem digits_len (n : Nat) : ∀ k, k < 10 ^ n → (digits k).length ≤ n + 1 := by
  induction n with
  | zero => intro k h; simp at h; subst h; rw [digits]; simp
  | succ n ih =>
    intro k h; rw [digits]; split
    · simp
    · have := ih (k / 10) (by rw [Nat.pow_succ] at h; omega); simp; omega
theorem digitCount_eq (n : Nat) : ∀ v : UInt64, v.toNat < 10 ^ n → 0 < n → n ≤ 20 → (digitCount n v).toNat = (digits v.toNat).length := by
  induction n with
  | zero => intro v _ h; omega
  | succ n ih =>
    intro v h _ hn
    rw [digitCount, digits]
    by_cases hv : v.toNat < 10
    · rw [if_pos ((UInt64.lt_iff_toNat_lt).2 hv), if_pos hv]; rfl
    · have e1 : (v / 10).toNat = v.toNat / 10 := by rw [UInt64.toNat_div]; rfl
      have h0 : 0 < n := by rcases Nat.eq_zero_or_pos n with h' | h'; · subst h'; simp at h; omega
                            · exact h'
      have := ih (v / 10) (by rw [e1]; rw [Nat.pow_succ] at h; omega) h0 (by omega)
      have hl := digits_len n (v.toNat / 10) (by rw [Nat.pow_succ] at h; omega)
      rw [if_neg (fun q => hv ((UInt64.lt_iff_toNat_lt).1 q)), if_neg hv, UInt64.toNat_add, this, e1]; simp; omega
theorem fill_eq (n : Nat) (x : List UInt8) (b : UInt64) : ∀ (k : UInt64) (o : List UInt8), k.toNat ≤ n → fill n x k b o = o ++ List.replicate k.toNat b.toUInt8 := by
  induction n with
  | zero => intro k o h; rw [fill, show k.toNat = 0 by omega]; simp
  | succ n ih =>
    intro k o h
    rw [fill]
    by_cases hk : k = 0
    · subst hk; simp
    · obtain ⟨e, h0⟩ := pred_nat k hk
      rw [if_neg (by simpa using hk), ih _ _ (by omega), e, put, List.append_assoc, List.singleton_append, ← List.replicate_succ, show k.toNat - 1 + 1 = k.toNat by omega]
theorem decPad_eq (x : List UInt8) (v w : UInt64) (o : List UInt8) (hw : w.toNat ≤ 4096) : decPad x v w o = o ++ padded w.toNat v.toNat := by
  have hc := digitCount_eq 20 v (Nat.lt_trans (UInt64.toNat_lt v) (by decide)) (by decide) (by decide)
  simp only [decPad]
  by_cases h : (digitCount 20 v).toNat < w.toNat
  · have e : (w - digitCount 20 v).toNat = w.toNat - (digitCount 20 v).toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
    rw [if_pos (UInt64.lt_iff_toNat_lt.2 h), dec20, fill_eq _ _ _ _ _ (by omega), e, hc, padded, List.append_assoc]; rfl
  · rw [if_neg (fun q => h (UInt64.lt_iff_toNat_lt.1 q)), dec20, padded, show w.toNat - (digits v.toNat).length = 0 by omega]; rfl

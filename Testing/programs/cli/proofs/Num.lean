-- uses: Args Number
theorem numGo_eq (a : List UInt8) (ha : 0 ∉ a) : ∀ (n : Nat) (x : List UInt8) (i j k : UInt64), Seg x i j a → rd x j = 0 → a.length ≤ n → k.toNat ≤ 1099511627776 →
    (numGo n x i k).toNat = if a.all digit? then min (a.foldl (fun n d => n * 10 + (d.toNat - 48)) k.toNat) 1099511627776 else 2199023255552 := by
  induction a with
  | nil => intro n x i j k h h0 _ hk; cases h.nil_eq; cases n <;> simp [numGo, h0] <;> omega
  | cons d a ih =>
    intro n x i j k h h0 hn hk
    obtain ⟨h1, h2, h3, _⟩ := h.cons; simp only [List.mem_cons, not_or] at ha
    cases n with
    | zero => simp at hn
    | succ n =>
      have hd : ¬ d = 0 := Ne.symm ha.1
      rw [numGo, h2, if_neg (by simp [zero8, hd])]
      by_cases hg : digit? d
      · have hg' : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by simpa [digit?, UInt8.le_iff_toNat_le] using hg
        rw [if_neg (by simp [UInt64.lt_iff_toNat_lt]; omega)]
        have e : (k * 10 + (d.toUInt64 - 48)).toNat = k.toNat * 10 + (d.toNat - 48) := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
        have em : (if k * 10 + (d.toUInt64 - 48) < 1099511627776 then k * 10 + (d.toUInt64 - 48) else 1099511627776).toNat = min (k.toNat * 10 + (d.toNat - 48)) 1099511627776 := by
          split <;> rename_i q <;> simp only [UInt64.lt_iff_toNat_lt, e, UInt64.reduceToNat] at q ⊢ <;> omega
        have := ih ha.2 n x (i + 1) j _ h3 h0 (by simpa using hn) (Nat.le_trans (Nat.le_of_eq em) (Nat.min_le_right _ _))
        simp only []
        rw [this, em, fold_min]; simp [hg]
      · rw [if_pos (by simp [digit?, UInt8.le_iff_toNat_le] at hg; simp [UInt64.lt_iff_toNat_lt]; omega)]
        simp [hg]
/-- `num` reads a number; 2^41 says that it is none -/
theorem num_eq {x i j a} (ha : 0 ∉ a) (h : Seg x i j a) (h0 : rd x j = 0) : (num x i).toNat = (number a).getD 2199023255552 := by
  rw [num]
  cases a with
  | nil => cases h.nil_eq; simp [h0, number]
  | cons d a =>
    have hd : ¬ d = 0 := by simp at ha; exact Ne.symm ha.1
    rw [if_neg (by simp [h.cons.2.1, zero8, hd]), numGo_eq _ ha _ x i j 0 h h0 h.fuel (by simp), number]
    simp only [UInt64.toNat_zero, ne_eq, reduceCtorEq, not_false_eq_true, true_and]; split <;> simp
theorem num_none {x i j a} (ha : 0 ∉ a) (h : Seg x i j a) (h0 : rd x j = 0) : 1099511627776 < num x i ↔ number a = none := by
  have e := num_eq ha h h0
  rw [lt64, e]; cases hn : number a with
  | none => simp
  | some n => have := number_le hn; simp; omega

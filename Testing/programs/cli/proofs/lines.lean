theorem nl_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i a : UInt64), i.toNat + n = x.length → a.toNat ≤ i.toNat → (nl n x i a).toNat = a.toNat + (x.drop i.toNat).count 10 := by
  induction n with
  | zero => intro i a h _; rw [nl, List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i a h ha
    have hi : i.toNat < x.length := by omega
    have e := suc x i hi hx
    have ea : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [nl, rd_at x i hi, drop_at x i hi hx]
    by_cases hb : x[i.toNat] = 10
    · rw [hb, List.count_cons_self]
      show (nl n x (i + 1) (a + 1)).toNat = _
      rw [ih _ _ (idx n _ i h hx) (by omega)]; omega
    · have : ¬ x[i.toNat].toUInt64 = 10 := fun q => hb (by have := congrArg UInt64.toUInt8 q; rwa [u8] at this)
      simp only [beq_iff_eq, if_neg this]
      rw [List.count_cons_of_ne hb, ih _ _ (idx n _ i h hx) (by omega)]
/-- the number that a row of digits means -/
def value (l : List UInt8) : Nat := l.foldl (fun a d => a * 10 + (d.toNat - 48)) 0
def Digits (l : List UInt8) : Prop := ∀ d ∈ l, 48 ≤ d.toNat ∧ d.toNat ≤ 57
theorem digit (v : UInt64) (h : v.toNat < 10) : ((48 + v).toUInt8).toNat = 48 + v.toNat := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem dec_eq (n : Nat) (x : List UInt8) : ∀ (v : UInt64) (o : List UInt8), v.toNat < 10 ^ n → ∃ d, dec n x v o = o ++ d ∧ Digits d ∧ value d = v.toNat := by
  induction n with
  | zero => intro v o h; exact ⟨[], by simp [dec], by simp [Digits], by simp at h; simp [value, h]⟩
  | succ n ih =>
    intro v o h
    rw [dec]
    by_cases hv : v.toNat < 10
    · refine ⟨[(48 + v).toUInt8], ?_, ?_, ?_⟩
      · rw [if_pos (UInt64.lt_iff_toNat_lt.2 hv)]; rfl
      · intro d hd; rw [List.mem_singleton.1 hd, digit v hv]; omega
      · simp only [value, List.foldl, digit v hv]; omega
    · have e1 : (v / 10).toNat = v.toNat / 10 := by rw [UInt64.toNat_div]; rfl
      have e2 : (v % 10).toNat = v.toNat % 10 := by rw [UInt64.toNat_mod]; rfl
      obtain ⟨d, h1, h2, h3⟩ := ih (v / 10) o (by rw [e1]; rw [Nat.pow_succ] at h; omega)
      have hr : (v % 10).toNat < 10 := by omega
      refine ⟨d ++ [(48 + v % 10).toUInt8], ?_, ?_, ?_⟩
      · rw [if_neg (fun q => hv (UInt64.lt_iff_toNat_lt.1 q)), h1, put, List.append_assoc]
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact h2 b hb
        · rw [List.mem_singleton.1 hb, digit _ hr]; omega
      · simp only [value, List.foldl_append, List.foldl, digit _ hr]; simp only [value] at h3; rw [h3, e1, e2]; omega
/-- `lines` prints digits and a newline, and the digits mean the number of newlines in the input. -/
theorem lines_count (x : List UInt8) (hx : x.length < 2 ^ 64) : ∃ d, m x = d ++ [10] ∧ Digits d ∧ value d = x.count 10 := by
  obtain ⟨d, h1, h2, h3⟩ := dec_eq 20 x (nl (len' x) x 0 0) [] (Nat.lt_trans (UInt64.toNat_lt _) (by decide))
  refine ⟨d, by rw [m, h1]; rfl, h2, ?_⟩
  rw [h3, nl_eq _ x hx 0 0 (by simp [len']) (by simp)]; simp

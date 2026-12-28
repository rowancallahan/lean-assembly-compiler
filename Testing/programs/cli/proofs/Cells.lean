-- uses: Number
/-- the parts of a text between the bytes that `q` says yes to; `p` is the part already read -/
def cells (q : UInt8 → Bool) (p : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [p]
  | b :: l => if q b then p :: cells q [] l else cells q (p ++ [b]) l
theorem cellCases (q : UInt8 → Bool) (l : List UInt8) : (∀ b ∈ l, ¬ q b) ∨ ∃ a c b, l = a ++ c :: b ∧ (∀ b ∈ a, ¬ q b) ∧ q c := by
  induction l with
  | nil => exact .inl (by simp)
  | cons c l ih =>
    by_cases hc : q c
    · exact .inr ⟨[], c, l, rfl, by simp, hc⟩
    · rcases ih with h | ⟨a, d, b, h1, h2, h3⟩
      · exact .inl (by simpa [hc] using h)
      · exact .inr ⟨c :: a, d, b, by simp [h1], by simpa [hc] using h2, h3⟩
theorem cells_all (q : UInt8 → Bool) (a : List UInt8) (h : ∀ b ∈ a, ¬ q b) : ∀ p, cells q p a = [p ++ a] := by
  induction a with
  | nil => intro p; simp [cells]
  | cons b a ih => intro p; simp only [List.forall_mem_cons] at h; rw [cells, if_neg h.1, ih h.2]; simp
theorem cells_cut (q : UInt8 → Bool) (a : List UInt8) (c : UInt8) (b : List UInt8) (h : ∀ b ∈ a, ¬ q b) (hc : q c) : ∀ p, cells q p (a ++ c :: b) = (p ++ a) :: cells q [] b := by
  induction a with
  | nil => intro p; simp [cells, hc]
  | cons d a ih => intro p; simp only [List.forall_mem_cons] at h; rw [List.cons_append, cells, if_neg h.1, ih h.2]; simp
theorem cells_ne (q p l) : cells q p l ≠ [] := by
  induction l generalizing p with
  | nil => simp [cells]
  | cons b l ih => rw [cells]; split
                   · simp
                   · exact ih _
theorem sepAt_go (c : UInt8) (a : List UInt8) (ha : c ∉ a) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64), Seg x i j a → (j = e ∨ j < e ∧ rd x j = c.toUInt64) → a.length ≤ n → sepAt n x c.toUInt64 i e = j := by
  induction a with
  | nil =>
    intro n x i j e h h' _; cases h.nil_eq
    cases n with
    | zero => rfl
    | succ n => rcases h' with rfl | ⟨h1, h2⟩ <;> simp_all [sepAt]
  | cons b a ih =>
    intro n x i j e h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hie : i < e := by rcases h' with rfl | ⟨h4, _⟩ <;> simp only [lt64] at * <;> omega
      simp only [List.mem_cons, not_or] at ha
      rw [sepAt, if_pos (by simp [hie, h2, u8c, Ne.symm ha.1]), ih ha.2 n x _ j e h3 h' (by simpa using hn)]
/-- the first `c` in a piece, or its end -/
theorem sepAt_eq {x i e l} (c : UInt8) (h : Seg x i e l) :
    (c ∉ l ∧ sepAt (len' x) x c.toUInt64 i e = e) ∨ ∃ a b, l = a ++ c :: b ∧ c ∉ a ∧ Seg x i (sepAt (len' x) x c.toUInt64 i e) a ∧ sepAt (len' x) x c.toUInt64 i e < e ∧ Seg x (sepAt (len' x) x c.toUInt64 i e + 1) e b := by
  rcases cellCases (· == c) l with h1 | ⟨a, d, b, rfl, h1, h2⟩
  · have : c ∉ l := fun q => h1 c q (by simp)
    exact .inl ⟨this, sepAt_go c l this _ x i e e h (.inl rfl) h.fuel⟩
  · have hd : d = c := by simpa using h2
    subst hd
    have ha : d ∉ a := fun q => h1 d q (by simp)
    obtain ⟨j, j1, j2⟩ := h.append
    obtain ⟨g1, g2, g3, _⟩ := j2.cons
    have hj := sepAt_go d a ha (len' x) x i j e j1 (.inr ⟨g1, g2⟩) j1.fuel
    rw [hj]; exact .inr ⟨a, b, rfl, ha, j1, g1, g3⟩
theorem numGo2_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j k : UInt64), Seg x i j a → a.length ≤ n → k.toNat ≤ 1099511627776 →
    (numGo2 n x i j k).toNat = if a.all digit? then min (a.foldl (fun n d => n * 10 + (d.toNat - 48)) k.toNat) 1099511627776 else 2199023255552 := by
  induction a with
  | nil => intro n x i j k h _ hk; cases n <;> simp [numGo2, h.nil] <;> omega
  | cons d a ih =>
    intro n x i j k h hn hk
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [numGo2, if_pos h1, h2]
      by_cases hg : digit? d
      · have hg' : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by simpa [digit?, UInt8.le_iff_toNat_le] using hg
        rw [if_neg (by simp [UInt64.lt_iff_toNat_lt]; omega)]
        have e : (k * 10 + (d.toUInt64 - 48)).toNat = k.toNat * 10 + (d.toNat - 48) := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
        have em : (if k * 10 + (d.toUInt64 - 48) < 1099511627776 then k * 10 + (d.toUInt64 - 48) else 1099511627776).toNat = min (k.toNat * 10 + (d.toNat - 48)) 1099511627776 := by
          split <;> rename_i q <;> simp only [UInt64.lt_iff_toNat_lt, e, UInt64.reduceToNat] at q ⊢ <;> omega
        have := ih n x (i + 1) j _ h3 (by simpa using hn) (Nat.le_trans (Nat.le_of_eq em) (Nat.min_le_right _ _))
        simp only []
        rw [this, em, fold_min]; simp [hg]
      · rw [if_pos (by simp [digit?, UInt8.le_iff_toNat_le] at hg; simp [UInt64.lt_iff_toNat_lt]; omega)]
        simp [hg]
/-- `numIn` reads the number in a piece -/
theorem numIn_eq {x i j a} (h : Seg x i j a) : (numIn x i j).toNat = (number a).getD 2199023255552 := by
  rw [numIn]
  cases a with
  | nil => simp [h.nil, number]
  | cons d a => rw [if_pos h.cons.1, numGo2_eq _ _ x i j 0 h h.fuel (by simp), number]; simp only [UInt64.toNat_zero, ne_eq, reduceCtorEq, not_false_eq_true, true_and]; split <;> simp
theorem takeWhile_self (p : UInt8 → Bool) (a : List UInt8) (h : ∀ b ∈ a, p b) : a.takeWhile p = a := by
  have := List.takeWhile_append_of_pos (l₂ := []) h; simpa using this
theorem intercalate_cons (c : UInt8) (a : List UInt8) (L : List (List UInt8)) : [c].intercalate (a :: L) = a ++ L.flatMap (c :: ·) := by
  induction L generalizing a with
  | nil => simp [List.intercalate]
  | cons b L ih => have := ih b; simp only [List.intercalate, List.intersperse, List.flatten_cons] at this ⊢; rw [this]; simp

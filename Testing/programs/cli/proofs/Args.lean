-- uses: Seg Block
/-! The proofs of lib/Args.lean. -/
theorem zero8 (b : UInt8) : (b.toUInt64 = 0) = (b = 0) := u8c b 0
theorem argEnd_eq (a : List UInt8) (ha : 0 ∉ a) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64), Seg x i j a → rd x j = 0 → a.length ≤ n → argEnd n x i = j := by
  induction a with
  | nil => intro n x i j h h0 _; cases h.nil_eq; cases n <;> simp [argEnd, h0]
  | cons b a ih =>
    intro n x i j h h0 hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons; simp at ha
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb : ¬ b = 0 := Ne.symm ha.1
      rw [argEnd, if_neg (by simp [h2, zero8, hb]), ih ha.2 n x _ j h3 h0 (by simpa using hn)]
/-- the first argument, and the others behind it -/
theorem arg_step {x i e a as} (h : Seg x i e (words (a :: as))) (ha : 0 ∉ a) :
    Seg x i (argEnd (len' x) x i) a ∧ rd x (argEnd (len' x) x i) = 0 ∧ Seg x (argEnd (len' x) x i + 1) e (words as) ∧ i < e := by
  have hw : words (a :: as) = a ++ 0 :: words as := by simp [words]
  rw [hw] at h
  obtain ⟨j, h1, h2⟩ := h.append
  obtain ⟨h3, h4, h5, _⟩ := h2.cons
  have hj := argEnd_eq a ha (len' x) x i j h1 h4 h1.fuel
  rw [hj]; refine ⟨h1, h4, h5, ?_⟩
  have := h1.le; rw [lt64] at *; omega
theorem words_nil : words [] = [] := rfl
theorem skipArgs_eq (as : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (k i e : UInt64), (∀ a ∈ as, 0 ∉ a) → Seg x i e (words as) → k.toNat = as.length → as.length ≤ n → skipArgs n x k i = e := by
  induction as with
  | nil =>
    intro n x k i e _ h hk _
    have : k = 0 := UInt64.toNat_inj.1 hk
    cases n <;> simp [skipArgs, this, Seg.nil_eq h]
  | cons a as ih =>
    intro n x k i e h0 h hk hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨_, _, h3, _⟩ := arg_step h (h0 a (by simp))
      simp only [List.length_cons] at hk
      have hk0 : ¬ k = 0 := fun q => by subst q; simp at hk
      have hk1 : (k - 1).toNat = as.length := by rw [UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
      rw [skipArgs, if_neg (by simpa using hk0)]; exact ih n x _ _ e (fun b hb => h0 b (by simp [hb])) h3 hk1 (by simpa using hn)
/-- where everything is in the block -/
theorem block_at {args files inp} (h : Fine args files inp) :
    Seg (block args files inp) 1 (argsEnd (block args files inp)) (words args) ∧
    Seg (block args files inp) (argsEnd (block args files inp)) (len (block args files inp)) (files.flatMap (fun f => size4 f.length ++ f) ++ inp) ∧
    (rd (block args files inp) 0).toNat = args.length := by
  have hs := h.size
  generalize hx : block args files inp = x at *
  have h0 := Seg.all x hs
  have h0' : Seg x 0 (len x) (args.length.toUInt8 :: (words args ++ (files.flatMap (fun f => size4 f.length ++ f) ++ inp))) := by rw [← block, hx]; exact h0
  obtain ⟨_, h1, h2, _⟩ := h0'.cons
  obtain ⟨k, h3, h4⟩ := Seg.append h2
  have hc : (rd x 0).toNat = args.length := by rw [h1]; have := h.count; simp [Nat.toUInt8]; omega
  have he : argsEnd x = k := skipArgs_eq args 256 x _ _ k h.zero h3 hc (by have := h.count; omega)
  rw [he]; exact ⟨h3, h4, hc⟩
/-- the byte k of an argument, 0 at its end -/
theorem arg_rd (a : List UInt8) : ∀ {x i j}, Seg x i j a → rd x j = 0 → ∀ k : UInt64, k.toNat ≤ a.length → rd x (i + k) = (a.getD k.toNat 0).toUInt64 := by
  intro x i j h h0 k hk
  have hl := h.le
  have e1 : (i + k).toNat = i.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  by_cases hk' : k.toNat < a.length
  · have hi : (i + k).toNat < x.length := by omega
    rw [rd_at x _ hi]; congr 1
    have h2 := h.2.1
    have : (x.drop i.toNat)[k.toNat]? = (a ++ x.drop j.toNat)[k.toNat]? := by rw [h2]
    rw [List.getElem?_drop, List.getElem?_append_left hk', List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk'] at this
    simp only [e1]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; simpa using this
  · have : i + k = j := UInt64.toNat_inj.1 (by omega)
    rw [this, h0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
theorem Seg.empty_iff {x i e a} (h : Seg x i e a) : i = e ↔ a = [] := by
  have := h.le
  exact ⟨fun q => by subst q; exact List.eq_nil_of_length_eq_zero (by omega), fun q => by subst q; exact h.nil_eq⟩
theorem Seg.size {x i e a} (h : Seg x i e a) : (e - i).toNat = a.length := by
  have := h.le; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
theorem Seg.empty_iff' {x i e a} (h : Seg x i e a) : e = i ↔ a = [] := by rw [← h.empty_iff]; exact eq_comm
/-- `(cond) then p.val != 0` and similar: numbers and lengths -/
theorem lt_size {x i e a k} (h : Seg x i e a) : k < e - i ↔ k.toNat < a.length := by rw [lt64, h.size]

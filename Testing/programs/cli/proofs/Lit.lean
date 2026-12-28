-- uses: Args Chars
theorem lit_eq (n : Nat) : ∀ (x : List UInt8) (i j s : UInt64) (l : List UInt8), 0 ∉ l → 0 ∉ unpack n s → Seg x i j l → rd x j = 0 → lit n x i s = if (unpack n s).isPrefixOf l then 1 else 0 := by
  induction n with
  | zero => intro x i j s l _ _ _ _; rfl
  | succ n ih =>
    intro x i j s l hl hs h h0
    rw [lit, unpack] at *
    by_cases q : s = 0
    · simp [q]
    · simp only [beq_iff_eq, if_neg q] at hs ⊢
      simp only [List.mem_cons, not_or] at hs
      have hc : (s &&& 255) = (s &&& 255).toUInt8.toUInt64 := UInt64.toNat_inj.1 (by
        have := Nat.and_two_pow_sub_one_eq_mod s.toNat 8
        simp only [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; simp at this ⊢; omega)
      cases l with
      | nil => rw [h.nil_eq, h0, hc, if_neg (by rw [show (0 : UInt64) = UInt8.toUInt64 0 from rfl, u8c]; exact hs.1)]; rfl
      | cons b l =>
        obtain ⟨g1, g2, g3, _⟩ := h.cons
        simp only [List.mem_cons, not_or] at hl
        have he : (b.toUInt64 = s &&& 255) ↔ b = (s &&& 255).toUInt8 := ⟨fun e => by rw [← e]; simp, fun e => (congrArg UInt8.toUInt64 e).trans hc.symm⟩
        rw [g2, ih x _ j _ l hl.2 hs.2 g3 h0]
        by_cases e : b = (s &&& 255).toUInt8
        · rw [if_pos (he.2 e)]; simp [e]
        · have hf : ((s &&& 255).toUInt8 == b) = false := beq_eq_false_iff_ne.2 (Ne.symm e)
          rw [if_neg (fun q => e (he.1 q)), List.isPrefixOf, hf]; rfl
theorem low_byte (s : UInt64) : (s &&& 255) = (s &&& 255).toUInt8.toUInt64 := UInt64.toNat_inj.1 (by
  have := Nat.and_two_pow_sub_one_eq_mod s.toNat 8
  simp only [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; simp at this ⊢; omega)
/-- `isArg` compares the whole argument -/
theorem isArg_eq (n : Nat) : ∀ (x : List UInt8) (i j s : UInt64) (l : List UInt8), s.toNat < 256 ^ n → 0 ∉ l → 0 ∉ unpack n s → Seg x i j l → rd x j = 0 → isArg (n + 1) x i s = if l = unpack n s then 1 else 0 := by
  induction n with
  | zero =>
    intro x i j s l hs hl _ h h0
    have : s = 0 := UInt64.toNat_inj.1 (by simp at hs; simpa using hs)
    subst this
    cases l with
    | nil => simp [isArg, unpack, h.nil_eq, h0]
    | cons b l => simp only [List.mem_cons, not_or] at hl; simp [isArg, unpack, h.cons.2.1, zero8, Ne.symm hl.1]
  | succ n ih =>
    intro x i j s l hs hl hu h h0
    rw [isArg, unpack] at *
    by_cases q : s = 0
    · subst q
      cases l with
      | nil => simp [h.nil_eq, h0]
      | cons b l => simp only [List.mem_cons, not_or] at hl; simp [h.cons.2.1, zero8, Ne.symm hl.1]
    · simp only [beq_iff_eq, if_neg q, List.mem_cons, not_or] at hu ⊢
      have hc := low_byte s
      cases l with
      | nil => rw [h.nil_eq, h0, hc, if_pos (by simp only [bne_iff_ne, ne_eq]; rw [show (0 : UInt64) = UInt8.toUInt64 0 from rfl, u8c]; exact hu.1)]; simp
      | cons b l =>
        obtain ⟨g1, g2, g3, _⟩ := h.cons
        simp only [List.mem_cons, not_or] at hl
        have he : (b.toUInt64 = s &&& 255) ↔ b = (s &&& 255).toUInt8 := ⟨fun e => by rw [← e]; simp, fun e => (congrArg UInt8.toUInt64 e).trans hc.symm⟩
        rw [g2, ih x _ j _ l (by rw [UInt64.toNat_shiftRight]; rw [Nat.pow_succ] at hs; simp [Nat.shiftRight_eq_div_pow]; omega) hl.2 hu.2 g3 h0]
        by_cases e : b = (s &&& 255).toUInt8
        · rw [if_neg (by simpa using he.2 e)]; simp [e]
        · rw [if_pos (by simpa using fun q => e (he.1 q)), if_neg (fun r => e (List.cons.inj r).1)]
theorem word_eq {x i j l} (s : UInt64) (w : List UInt8) (hs : s.toNat < 256 ^ 7 ∧ 0 ∉ unpack 7 s ∧ unpack 7 s = w) (hl : 0 ∉ l) (h : Seg x i j l) (h0 : rd x j = 0) : (isArg 8 x i s == 1) = decide (l = w) := by
  rw [isArg_eq 7 x i j s l hs.1 hl hs.2.1 h h0, hs.2.2]; by_cases q : l = w <;> simp [q]
/-- the argument at p is `a` -/
def IsAt (x : List UInt8) (p : UInt64) (a : List UInt8) : Prop := 0 ∉ a ∧ ∃ j, Seg x p j a ∧ rd x j = 0
theorem IsAt.word {x p a} (h : IsAt x p a) (s : UInt64) (w : List UInt8) (hs : s.toNat < 256 ^ 7 ∧ 0 ∉ unpack 7 s ∧ unpack 7 s = w) : (isArg 8 x p s == 1) = decide (a = w) := by
  obtain ⟨h0, j, h1, h2⟩ := h; exact word_eq s w hs h0 h1 h2
/-- the first of the arguments at i -/
theorem atArg {x i e a as} (h : Seg x i e (words (a :: as))) (h0 : 0 ∉ a) : IsAt x i a ∧ Seg x (argEnd (len' x) x i + 1) e (words as) := by
  obtain ⟨g1, g2, g3, _⟩ := arg_step h h0; exact ⟨⟨h0, _, g1, g2⟩, g3⟩

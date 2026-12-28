-- uses: Args
/-- a word as bytes -/
def text (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8
/-- the characters packed in a number, the lowest first -/
def unpack : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, s => if s == 0 then [] else (s &&& 255).toUInt8 :: unpack n (s >>> 8)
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

-- uses: Args Print
/-- a remainder of 32 bits after one more bit 0: polynomial 04C11DB7 -/
def bit32 (r : UInt32) : UInt32 := if r &&& 0x80000000 = 0 then r <<< 1 else (r <<< 1) ^^^ 0x04C11DB7
def bits32 : Nat → UInt32 → UInt32
  | 0, r => r
  | n + 1, r => bits32 n (bit32 r)
/-- one more byte -/
def step (r : UInt32) (b : UInt8) : UInt32 := bits32 8 (r ^^^ (b.toUInt32 <<< 24))
/-- a number as bytes, low one first, none for 0 -/
def sizeBytes (n : Nat) : List UInt8 := if n = 0 then [] else n.toUInt8 :: sizeBytes (n / 256)
/-- all bytes and then their number go through `step`; all bits are turned over at the end -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  if args = [] then (0, digits (~~~ (inp ++ sizeBytes inp.length).foldl step 0).toNat ++ [32] ++ digits inp.length ++ [10]) else (1, [])
/-- the same number in 32 and in 64 bits -/
def Like (r : UInt64) (s : UInt32) : Prop := r.toNat = s.toNat
theorem Like.xor {r r' s s'} (h : Like r s) (h' : Like r' s') : Like (r ^^^ r') (s ^^^ s') := by unfold Like at *; rw [UInt64.toNat_xor, UInt32.toNat_xor, h, h']
theorem and_low (r : UInt64) : (r &&& 4294967295).toNat = r.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod r.toNat 32
theorem bits_eq (n : Nat) (x : List UInt8) : ∀ r s, Like r s → Like (bits n x r) (bits32 n s) := by
  induction n with
  | zero => intro r s h; exact h
  | succ n ih =>
    intro r s h
    rw [bits, bits32, bit32]
    have hs : Like ((r <<< 1) &&& 4294967295) (s <<< 1) := by
      have := s.toNat_lt
      unfold Like at *; rw [and_low, UInt64.toNat_shiftLeft, UInt32.toNat_shiftLeft, h]; simp [Nat.shiftLeft_eq] <;> omega
    have hz : (r &&& 2147483648 = 0) ↔ (s &&& 0x80000000 = 0) := by
      rw [← UInt64.toNat_inj, ← UInt32.toNat_inj, UInt64.toNat_and, UInt32.toNat_and, h]; rfl
    refine ih _ _ ?_
    by_cases q : s &&& 0x80000000 = 0
    · rw [if_pos q, if_pos (by simpa using hz.2 q)]; exact hs
    · rw [if_neg q, if_neg (by simpa using fun p => q (hz.1 p))]; exact hs.xor (by rfl)
theorem step_eq (x : List UInt8) (r : UInt64) (s : UInt32) (b : UInt64) (c : UInt8) (h : Like r s) (hb : b.toNat = c.toNat) : Like (bits 8 x (r ^^^ (b <<< 24))) (step s c) := by
  refine bits_eq 8 x _ _ (h.xor ?_)
  have := c.toNat_lt
  unfold Like; rw [UInt64.toNat_shiftLeft, UInt32.toNat_shiftLeft, hb]; simp [Nat.shiftLeft_eq] <;> omega
theorem crc_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e r : UInt64) (s : UInt32), Seg x i e l → l.length ≤ n → Like r s → Like (crc n x i e r) (l.foldl step s) := by
  induction l with
  | nil => intro n x i e r s h _ hr; cases n <;> simpa [crc, h.nil] using hr
  | cons b l ih =>
    intro n x i e r s h hn hr
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n => rw [crc, if_pos h1]; exact ih n x _ e _ _ h3 (by simpa using hn) (step_eq x r s _ b hr (by rw [h2]; simp))
theorem size_eq (n : Nat) (x : List UInt8) : ∀ (k r : UInt64) (s : UInt32), k.toNat < 256 ^ n → Like r s → Like (size n x k r) ((sizeBytes k.toNat).foldl step s) := by
  induction n with
  | zero => intro k r s hk h; rw [sizeBytes, if_pos (by simpa using hk)]; exact h
  | succ n ih =>
    intro k r s hk h
    rw [size, sizeBytes]
    by_cases q : k = 0
    · subst q; simpa using h
    · have q' : ¬ k.toNat = 0 := fun p => q (UInt64.toNat_inj.1 p)
      have e : (k >>> 8).toNat = k.toNat / 256 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      rw [if_neg (by simpa using q), if_neg q', List.foldl_cons, ← e]
      refine ih _ _ _ (by rw [e]; rw [Nat.pow_succ] at hk; omega) (step_eq x r s _ _ h ?_)
      rw [UInt64.toNat_and]; have := Nat.and_two_pow_sub_one_eq_mod k.toNat 8; simp at this ⊢; exact this
theorem cksum_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hb := block_at h
  rw [List.length_eq_zero_iff.1 hf] at h hb ⊢
  obtain ⟨h1, h2, h3⟩ := hb
  generalize block args [] inp = x at *
  rw [m, spec]
  cases args with
  | nil =>
    have hr : rd x 0 = 0 := UInt64.toNat_inj.1 h3
    rw [← h1.nil_eq] at h2
    have h2 : Seg x 1 (len x) inp := h2
    have hz := h2.size
    have h4 := crc_eq inp _ x 1 _ 0 0 h2 h2.fuel rfl
    have h5 := size_eq 8 x (len x - 1) _ _ (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide)) h4
    rw [hz, ← List.foldl_append] at h5
    have h6 : (size 8 x (len x - 1) (crc (len' x) x 1 (len x) 0) ^^^ 4294967295).toNat = (~~~ (inp ++ sizeBytes inp.length).foldl step 0).toNat := by
      have : ∀ s : UInt32, ~~~ s = s ^^^ 4294967295 := fun s => by
        rw [← UInt32.toBitVec_inj]; simp; exact (BitVec.xor_allOnes (x := s.toBitVec)).symm
      rw [this]; exact h5.xor rfl
    rw [if_neg (by simp [hr]), if_pos rfl]
    simp only [dec20, h6, hz, put]; simp
  | cons a as =>
    have hr : ¬ rd x 0 = 0 := fun q => by rw [q] at h3; simp at h3
    rw [if_pos (by simpa using hr), if_neg (by simp)]; rfl

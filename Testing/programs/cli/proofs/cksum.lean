-- uses: Opts Files Print Text
/-- a remainder of 32 bits after one more bit 0: polynomial 04C11DB7 -/
def bit32 (r : UInt32) : UInt32 := if r &&& 0x80000000 = 0 then r <<< 1 else (r <<< 1) ^^^ 0x04C11DB7
def bits32 : Nat → UInt32 → UInt32
  | 0, r => r
  | n + 1, r => bits32 n (bit32 r)
/-- one more byte -/
def step (r : UInt32) (b : UInt8) : UInt32 := bits32 8 (r ^^^ (b.toUInt32 <<< 24))
/-- a number as bytes, low one first, none for 0 -/
def sizeBytes (n : Nat) : List UInt8 := if n = 0 then [] else n.toUInt8 :: sizeBytes (n / 256)
/-- checksum and length of one file: all bytes and then their number go through `step`; all bits are turned over at the end -/
def sumLine (f : List UInt8) : List UInt8 := digits (~~~ (f ++ sizeBytes f.length).foldl step 0).toNat ++ [32] ++ digits f.length
def named : List (List UInt8) → List (List UInt8) → List UInt8
  | a :: ops, f :: fs => sumLine f ++ [32] ++ a ++ [10] ++ named ops fs
  | _, _ => []
/-- no options. Without an operand the one file is stdin (the launcher puts it there) and no name is written -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [] [] [] args with
  | some (_, []) => (0, sumLine (files.headD []) ++ [10])
  | some (_, ops) => (0, named ops files)
  | none => (1, [])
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
theorem sized_eq (n : Nat) (x : List UInt8) : ∀ (k r : UInt64) (s : UInt32), k.toNat < 256 ^ n → Like r s → Like (sized n x k r) ((sizeBytes k.toNat).foldl step s) := by
  induction n with
  | zero => intro k r s hk h; rw [sizeBytes, if_pos (by simpa using hk)]; exact h
  | succ n ih =>
    intro k r s hk h
    rw [sized, sizeBytes]
    by_cases q : k = 0
    · subst q; simpa using h
    · have q' : ¬ k.toNat = 0 := fun p => q (UInt64.toNat_inj.1 p)
      have e : (k >>> 8).toNat = k.toNat / 256 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      rw [if_neg (by simpa using q), if_neg q', List.foldl_cons, ← e]
      refine ih _ _ _ (by rw [e]; rw [Nat.pow_succ] at hk; omega) (step_eq x r s _ _ h ?_)
      rw [UInt64.toNat_and]; have := Nat.and_two_pow_sub_one_eq_mod k.toNat 8; simp at this ⊢; exact this
theorem sumOf_eq {x i e f} (h : Seg x i e f) (o : List UInt8) : sumOf x i e o = o ++ sumLine f := by
  have hz := h.size
  have h4 := crc_eq f (len' x) x i e 0 0 h h.fuel rfl
  have h5 := sized_eq 8 x (e - i) _ _ (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (by decide)) h4
  rw [hz, ← List.foldl_append] at h5
  have h6 : (sized 8 x (e - i) (crc (len' x) x i e 0) ^^^ 4294967295).toNat = (~~~ (f ++ sizeBytes f.length).foldl step 0).toNat := by
    have : ∀ s : UInt32, ~~~ s = s ^^^ 4294967295 := fun s => by
      rw [← UInt32.toBitVec_inj]; simp; exact (BitVec.xor_allOnes (x := s.toBitVec)).symm
    rw [this]; exact h5.xor rfl
  simp only [sumOf, dec20, h6, hz, put, sumLine]; simp
theorem each_eq {x s inp} (ops : List (List UInt8)) : ∀ (fs : List (List UInt8)) (n : Nat) (p q : UInt64) (o : List UInt8), ops.length = fs.length → (∀ a ∈ ops, 0 ∉ a) →
    Seg x p s (words ops) → Seg x q (len x) (fs.flatMap (fun f => size4 f.length ++ f) ++ inp) → ops.length ≤ n → each n x p q s o = o ++ named ops fs := by
  induction ops with
  | nil => intro fs n p q o _ _ h _ _; cases n <;> simp [each, h.nil, named]
  | cons a ops ih =>
    intro fs n p q o hl h0 h hq hn
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨g1, _, g3, g4⟩ := arg_step h (h0 a (by simp))
        obtain ⟨f1, f2, _⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f) ++ inp) (hq.of_eq (by simp))
        rw [each, if_pos g4]
        simp only [sumOf_eq f1, copy_all g1]
        rw [ih fs n _ _ _ (by simpa using hl) (fun b hb => h0 b (by simp [hb])) g3 f2 (by simpa using hn)]
        simp [named, put]
theorem cksum_correct : ∀ args fs inp, Fine args fs inp → (∀ l ops, options [] [] [] args = some (l, ops) → fs.length = max 1 ops.length) →
    m (block args fs inp) = (spec args fs inp).1 :: (spec args fs inp).2 := by
  intro args fs inp h hf
  have op := opt_eq (f := 0) (w := 0) (F := []) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) 1
  have hb := (block_at h).1
  have hfs := (block_at h).2.1
  generalize block args fs inp = x at *
  rw [m, spec]
  simp only [show UInt8.toUInt64 1 = 1 from rfl] at op
  match ho : options [] [] [] args with
  | none =>
    rw [ho] at op
    have z : (optOf x 0 0 1).ops = 0 := op
    rw [if_pos (by simp [z])]; rfl
  | some (l, ops) =>
    rw [ho] at op
    obtain ⟨p0, pw, pz, _⟩ := op
    have hn := hf l ops ho
    rw [if_neg (by simpa using p0)]
    cases ops with
    | nil =>
      have q : (optOf x 0 0 1).ops = argsEnd x := pw.nil_eq
      obtain ⟨f, rfl⟩ : ∃ f, fs = [f] := by
        match fs, hn with | [f], _ => exact ⟨f, rfl⟩
      obtain ⟨f1, _, _⟩ := file_at (f := f) (l := inp) (hfs.of_eq (by simp))
      rw [if_pos (by simp [q])]
      simp only [sumOf_eq f1, List.headD_cons, put]; simp
    | cons a ops =>
      have q : ¬ (optOf x 0 0 1).ops = argsEnd x := fun q => by simpa using (ops_end pw).1 q
      rw [if_neg (by simpa using q)]
      have fuel : (a :: ops).length ≤ len' x := by
        have w : ∀ l : List (List UInt8), l.length ≤ (words l).length := by
          intro l; induction l with
          | nil => simp
          | cons b l ih => simp [words] at ih ⊢; omega
        exact Nat.le_trans (w _) pw.fuel
      rw [each_eq (a :: ops) fs _ _ _ _ (by rw [hn]; simp) pz pw hfs fuel]
      simp [put]

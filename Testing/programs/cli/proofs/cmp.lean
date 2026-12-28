-- uses: Text Opts Print Files
/-- where two files differ first: byte and line, both from 1 on. `none`: one is the start of the other -/
def firstDiff (byte line : Nat) : List UInt8 → List UInt8 → Option (Nat × Nat)
  | a :: s, b :: t => if a = b then firstDiff (byte + 1) (if a = 10 then line + 1 else line) s t else some (byte, line)
  | _, _ => none
/-- 115 is `s`; `p` and `q` are the names. The numbers say " differ: char " and ", line " -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [115] [] [] args with
  | some (l, [p, q]) =>
    let f := files.getD 0 []
    let g := files.getD 1 []
    if f = g then (0, []) else match firstDiff 1 1 f g with
    | some (byte, line) => (1, if has 115 l then [] else
        p ++ [32] ++ q ++ [32, 100, 105, 102, 102, 101, 114, 58, 32, 99, 104, 97, 114, 32] ++ digits byte ++ [44, 32, 108, 105, 110, 101, 32] ++ digits line ++ [10])
    | none => (1, [])
  | _ => (2, [])
theorem newlines_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 33 → (newlines n x i e a).toNat = a.toNat + l.count 10 := by
  induction l with
  | nil => intro n x i e a h _ _; cases n <;> simp [newlines, h.nil]
  | cons b l ih =>
    intro n x i e a h hn ha
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at ha
      have e1 := num_succ a (by omega)
      rw [newlines, if_pos h1, h2]
      by_cases hb : b = 10
      · subst hb; rw [if_pos (by rfl), ih n x _ e _ h3 (by simpa using hn) (by omega), e1, List.count_cons_self]; omega
      · rw [if_neg (by simp [eqn, hb]), ih n x _ e _ h3 (by simpa using hn) (by omega), List.count_cons_of_ne hb]
/-- the first difference, as `differ` gives it: `c - 2` equal bytes in front -/
theorem differ_eq (f : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e j d k : UInt64) (g : List UInt8), Seg x i e f → Seg x j d g → f.length < n → k.toNat + f.length < 2 ^ 33 →
    if f = g then differ n x i e j d k = 0 else ∀ line, match firstDiff (k.toNat + 1) line f g with
      | none => differ n x i e j d k = 1
      | some (byte, l) => (differ n x i e j d k).toNat = byte + 1 ∧ k.toNat < byte ∧ byte - 1 - k.toNat ≤ f.length ∧ l = line + (f.take (byte - 1 - k.toNat)).count 10 := by
  induction f with
  | nil =>
    intro n x i e j d k g h h' hn _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    cases g with
    | nil => simp [differ, h.nil, h'.nil]
    | cons b g => simp [differ, h.nil, h'.cons.1, firstDiff]
  | cons a f ih =>
    intro n x i e j d k g h h' hn hk
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    simp only [List.length_cons] at hk
    cases n with
    | zero => simp at hn
    | succ n =>
      cases g with
      | nil => simp [differ, h1, h'.nil, firstDiff]
      | cons b g =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        have hs := num_succ k (by omega)
        have he : differ (n + 1) x i e j d k = if a = b then differ n x (i + 1) e (j + 1) d (k + 1) else k + 2 := by
          rw [differ, if_pos (by simp [h1, g1]), h2, g2]; simp [u8c]
        rw [he]
        by_cases hab : a = b
        · subst hab
          have := ih n x _ e _ d (k + 1) g h3 g3 (by simpa using hn) (by rw [hs]; omega)
          simp only [if_true, List.cons.injEq, true_and, firstDiff, hs] at this ⊢
          split
          · rename_i q; rw [if_pos q] at this; exact this
          · rename_i q; rw [if_neg q] at this
            intro line
            have := this (if a = 10 then line + 1 else line)
            split <;> rename_i r <;> rw [r] at this
            · exact this
            · rename_i byte l
              obtain ⟨t1, t2, t3, t4⟩ := this
              refine ⟨t1, by omega, by simp only [List.length_cons]; omega, ?_⟩
              rw [show byte - 1 - k.toNat = byte - 1 - (k.toNat + 1) + 1 by omega, List.take_succ_cons, t4]
              by_cases h10 : a = 10 <;> simp [h10] <;> omega
        · have : (k + 2).toNat = k.toNat + 2 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
          simp [hab, u8c, firstDiff, this]
theorem cmp_correct : Correct m spec 2 := by
  intro args fs inp hf h
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have op := fun q => opt_eq (f := 0x73) (w := 0) (F := [115]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  have hfu : f.length < len' (block args [f, g] inp) := by
    have l1 := p1.le; have l2 := (block_at h).1.le; rw [UInt64.toNat_add] at l1; simp only [UInt64.reduceToNat] at l1 l2; unfold len'; omega
  generalize block args [f, g] inp = x at *
  have h0 := op 0
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  match ho : options [115] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x73 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, [p]) =>
    rw [ho] at h0; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_pos (by simp [g3.nil_eq])]; rfl
  | some (l, p :: q :: r :: ws) =>
    rw [ho] at h0; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    obtain ⟨u1, u2, u3, u4⟩ := arg_step g3 (k2 q (by simp))
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_neg (by simp; rw [ops_end g3]; simp), if_pos (by simp; rw [ops_end u3]; simp)]; rfl
  | some (l, [p, q]) =>
    rw [ho] at h0; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    obtain ⟨u1, u2, u3, u4⟩ := arg_step g3 (k2 q (by simp))
    have hs := op 115; rw [ho] at hs; have hs := hs.given
    simp only [show UInt8.toUInt64 115 = 115 from rfl] at hs
    have hd := differ_eq f (len' x) x _ _ _ _ 0 g p1 p2 hfu (by have := p1.le; simp; omega)
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_neg (by simp; rw [ops_end g3]; simp), if_neg (by simp [u3.nil_eq])]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases hfg : f = g
    · rw [if_pos hfg] at hd; simp [hd, hfg]; rfl
    · rw [if_neg hfg] at hd; have hd := hd 1; simp only [UInt64.toNat_zero, Nat.zero_add] at hd
      rw [if_neg hfg]
      split at hd <;> rename_i r <;> rw [r]
      · simp [hd]; rfl
      · rename_i byte ln
        obtain ⟨t1, t2, t3, t4⟩ := hd
        generalize differ (len' x) x (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (argsEnd x + 4 + size x (argsEnd x) + 4) (argsEnd x + 4 + size x (argsEnd x) + 4 + size x (argsEnd x + 4 + size x (argsEnd x))) 0 = c at *
        have c0 : ¬ c = 0 := fun q => by subst q; simp at t1
        have c1 : ¬ c = 1 := fun q => by subst q; simp at t1; omega
        cases hv : valueOf 115 l with
        | some a => simp [c0, c1, hs, hv, has]; rfl
        | none =>
          have hle := p1.le
          have e1 : (c - 1).toNat = byte := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), t1]; simp
          have e2 : (c - 2).toNat = byte - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), t1]; simp
          obtain ⟨z, z1, z2⟩ := (p1.of_eq (List.take_append_drop (byte - 1) f).symm).append
          have hz := z1.le; simp only [List.length_take] at hz
          have hz2 : argsEnd x + 4 + (c - 2) = z := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, e2]; omega)
          have hn := newlines_eq _ (len' x) x _ _ 1 z1 z1.fuel (by simp; omega)
          simp only [hs.2 hv, hv, has, hz2, copy_all g1, copy_all u1, dec20, e1, hn, text1, text2, put_eq]
          simp [t4, c0, c1]

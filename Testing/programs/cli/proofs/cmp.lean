-- uses: Text Opts Print Files
/-- where two files differ first: byte and line, both from 1 on. `none`: one is the start of the other -/
def firstDiff (byte line : Nat) : List UInt8 → List UInt8 → Option (Nat × Nat)
  | a :: s, b :: t => if a = b then firstDiff (byte + 1) (if a = 10 then line + 1 else line) s t else some (byte, line)
  | _, _ => none
/-- a byte in octal -/
def octalOf (v : Nat) : List UInt8 := (if v < 64 then [] else [(48 + v / 64).toUInt8]) ++ (if v < 8 then [] else [(48 + v / 8 % 8).toUInt8]) ++ [(48 + v % 8).toUInt8]
/-- `-l`: for each place where the two differ, its number and both bytes -/
def listOf (k : Nat) : List UInt8 → List UInt8 → List UInt8
  | a :: s, b :: t => (if a = b then [] else digits k ++ [32] ++ octalOf a.toNat ++ [32] ++ octalOf b.toNat ++ [10]) ++ listOf (k + 1) s t
  | _, _ => []
/-- `cmp: EOF on NAME` -/
def eofOn (name : List UInt8) : List UInt8 := [99, 109, 112, 58, 32, 69, 79, 70, 32, 111, 110, 32] ++ name ++ [10]
/-- 108 is `l`, 115 `s`; `p` and `q` are the names; the answer is the status, stdout and stderr. The numbers say
" differ: char " and ", line " -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 × List UInt8 :=
  match options [115, 108] [] [] args with
  | some (l, [p, q]) =>
    let f := files.getD 0 []
    let g := files.getD 1 []
    if has 108 l ∧ has 115 l then (2, [], []) else
    if f = g then (0, [], []) else
    if has 115 l then (1, [], []) else
    if has 108 l then (1, listOf 1 f g, if f.length = g.length then [] else eofOn (if f.length < g.length then p else q)) else
    match firstDiff 1 1 f g with
    | some (byte, line) => (1,
        p ++ [32] ++ q ++ [32, 100, 105, 102, 102, 101, 114, 58, 32, 99, 104, 97, 114, 32] ++ digits byte ++ [44, 32, 108, 105, 110, 101, 32] ++ digits line ++ [10], [])
    | none => (1, [], eofOn (if f.length < g.length then p else q))
  | _ => (2, [], [])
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
theorem octal_eq (x : List UInt8) (b : UInt8) (o : List UInt8) : octal x b.toUInt64 o = o ++ octalOf b.toNat := by
  have e1 : (b.toUInt64 < 64) ↔ b.toNat < 64 := by rw [lt64]; simp
  have e2 : (b.toUInt64 < 8) ↔ b.toNat < 8 := by rw [lt64]; simp
  have byte : ∀ (v : UInt64) (n : Nat), v.toNat = n → v.toUInt8 = n.toUInt8 := fun v n h => by
    rw [← UInt8.toNat_inj, UInt64.toNat_toUInt8, h]; simp [Nat.toUInt8]
  have := b.toNat_lt
  have d1 : (48 + b.toUInt64 / 64).toUInt8 = (48 + b.toNat / 64).toUInt8 := byte _ _ (by rw [UInt64.toNat_add, UInt64.toNat_div]; simp; omega)
  have d2 : (48 + b.toUInt64 / 8 % 8).toUInt8 = (48 + b.toNat / 8 % 8).toUInt8 := byte _ _ (by rw [UInt64.toNat_add, UInt64.toNat_mod, UInt64.toNat_div]; simp; omega)
  have d3 : (48 + b.toUInt64 % 8).toUInt8 = (48 + b.toNat % 8).toUInt8 := byte _ _ (by rw [UInt64.toNat_add, UInt64.toNat_mod]; simp; omega)
  simp only [octal, octalOf, e1, e2, put_eq, d1, d2, d3]
  by_cases q1 : b.toNat < 64 <;> by_cases q2 : b.toNat < 8 <;> simp [q1, q2]
theorem listing_eq (f : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e j d k : UInt64) (g o : List UInt8), Seg x i e f → Seg x j d g → f.length ≤ n → k.toNat + f.length < 2 ^ 33 →
    listing n x i e j d k o = o ++ listOf k.toNat f g := by
  induction f with
  | nil => intro n x i e j d k g o h _ _ _; cases n <;> simp [listing, h.nil, listOf]
  | cons a f ih =>
    intro n x i e j d k g o h h' hn hk
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    simp only [List.length_cons] at hk hn
    cases n with
    | zero => omega
    | succ n =>
      cases g with
      | nil => simp [listing, h'.nil, listOf]
      | cons b g =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        have hs := num_succ k (by omega)
        have same : (a.toUInt64 == b.toUInt64) = decide (a = b) := by rw [Bool.eq_iff_iff]; simp [u8c]
        rw [listing, if_pos (by simp [h1, g1]), h2, g2, ih n x _ e _ d (k + 1) g _ h3 g3 (by omega) (by rw [hs]; omega), hs, listOf, same]
        by_cases q : a = b
        · simp [q]
        · simp only [decide_eq_true_eq, if_neg q, octal_eq, dec20, put_eq]; simp
theorem eof_eq {x p q a} (h : Seg x p q a) (o : List UInt8) : eof x p q o = o ++ eofOn a := by
  rw [eof, copy_all h]; simp [eofOn, put]
theorem cmp_correct : ∀ args fs inp, Fine args fs inp → fs.length = 2 →
    m (block args fs inp) = (spec args fs inp).2.1 ++ [0] ++ (spec args fs inp).2.2 ++ [(spec args fs inp).1] := by
  intro args fs inp h hf
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have op := fun q => opt_eq (f := 0x736c) (w := 0) (F := [115, 108]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  have hfu : f.length < len' (block args [f, g] inp) := by
    have l1 := p1.le; have l2 := (block_at h).1.le; rw [UInt64.toNat_add] at l1; simp only [UInt64.reduceToNat] at l1 l2; unfold len'; omega
  generalize block args [f, g] inp = x at *
  have h0 := op 115
  rw [m, spec]
  simp only [show UInt8.toUInt64 115 = 115 from rfl] at h0
  match ho : options [115, 108] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x736c 0 115).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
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
    have hl := op 108; rw [ho] at hl; have hl := hl.given
    simp only [show UInt8.toUInt64 115 = 115 from rfl, show UInt8.toUInt64 108 = 108 from rfl] at hs hl
    have flag : ∀ (v : UInt64) (c : UInt8), (v = 0 ↔ valueOf c l = none) → (v != 0) = has c l := by
      intro v c h
      unfold has
      cases hv : valueOf c l with
      | none => simp [h.2 hv]
      | some a => simpa [bne_iff_ne] using fun z => by simpa [hv] using h.1 z
    have fs' := flag _ _ hs; have fl := flag _ _ hl
    have gz : ((optOf x 0x736c 0 115).val != 0) = has 115 l := fs'
    have hd := differ_eq f (len' x) x _ _ _ _ 0 g p1 p2 hfu (by have := p1.le; simp; omega)
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_neg (by simp; rw [ops_end g3]; simp), if_neg (by simp [u3.nil_eq])]
    simp only [List.getD_cons_zero, List.getD_cons_succ, fl, gz]
    by_cases both : has 108 l = true ∧ has 115 l = true
    · rw [if_pos (by simp [both.1, both.2]), if_pos both]; rfl
    rw [if_neg (by simpa using both), if_neg both]
    by_cases hfg : f = g
    · rw [if_pos hfg] at hd; simp [hd, hfg]; rfl
    rw [if_neg hfg] at hd; have hd := hd 1; simp only [UInt64.toNat_zero, Nat.zero_add] at hd
    rw [if_neg hfg]
    -- the two files differ
    have nz : ¬ differ (len' x) x (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (argsEnd x + 4 + size x (argsEnd x) + 4) (argsEnd x + 4 + size x (argsEnd x) + 4 + size x (argsEnd x + 4 + size x (argsEnd x))) 0 = 0 := by
      intro z
      split at hd
      · rw [z] at hd; simp at hd
      · obtain ⟨t1, _⟩ := hd; rw [z] at t1; simp at t1
    have e1 : size x (argsEnd x) = (argsEnd x + 4 + size x (argsEnd x)) - (argsEnd x + 4) := by rw [UInt64.add_comm (argsEnd x + 4), UInt64.add_sub_cancel]
    have e2 : ∀ a b : UInt64, (a + b) - a = b := fun a b => by rw [UInt64.add_comm, UInt64.add_sub_cancel]
    have n1 : (size x (argsEnd x)).toNat = f.length := by have := p1.size; rwa [e2] at this
    have n2 : (size x (argsEnd x + 4 + size x (argsEnd x))).toNat = g.length := by have := p2.size; rwa [e2] at this
    have eq : (size x (argsEnd x) == size x (argsEnd x + 4 + size x (argsEnd x))) = decide (f.length = g.length) := by
      rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj, n1, n2]
    have lt : (size x (argsEnd x) < size x (argsEnd x + 4 + size x (argsEnd x))) ↔ f.length < g.length := by rw [lt64, n1, n2]
    rw [if_neg (by simpa using nz)]
    cases s : has 115 l
    case true => simp only [if_true]; rfl
    cases ll : has 108 l
    case true =>
      have := listing_eq f (len' x) x _ _ _ _ 1 g [] p1 p2 (Nat.le_of_lt hfu) (by have := p1.le; simp; omega)
      simp only [Bool.false_eq_true, if_false, if_true, this, eq, lt, eof_eq g1, eof_eq u1, decide_eq_true_eq]
      by_cases z : f.length = g.length
      · simp [z, put]
      · by_cases w : f.length < g.length <;> simp [z, w, put]
    simp only [Bool.false_eq_true, if_false]
    split at hd <;> rename_i r <;> rw [r]
    · simp only [hd, beq_self_eq_true, if_true, lt, eof_eq g1, eof_eq u1]
      by_cases w : f.length < g.length <;> simp [w, put]
    · rename_i byte ln
      obtain ⟨t1, t2, t3, t4⟩ := hd
      generalize differ (len' x) x (argsEnd x + 4) (argsEnd x + 4 + size x (argsEnd x)) (argsEnd x + 4 + size x (argsEnd x) + 4) (argsEnd x + 4 + size x (argsEnd x) + 4 + size x (argsEnd x + 4 + size x (argsEnd x))) 0 = c at *
      have c1 : ¬ c = 1 := fun q => by subst q; simp at t1; omega
      have hle := p1.le
      have m1 : (c - 1).toNat = byte := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), t1]; simp
      have m2 : (c - 2).toNat = byte - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), t1]; simp
      obtain ⟨z, z1, z2⟩ := (p1.of_eq (List.take_append_drop (byte - 1) f).symm).append
      have hz := z1.le; simp only [List.length_take] at hz
      have hz2 : argsEnd x + 4 + (c - 2) = z := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, m2]; omega)
      have hn := newlines_eq _ (len' x) x _ _ 1 z1 z1.fuel (by simp; omega)
      rw [if_neg (by simpa using c1)]
      simp only [hz2, copy_all g1, copy_all u1, dec20, m1, hn, text1, text2, put_eq]
      simp [t4]

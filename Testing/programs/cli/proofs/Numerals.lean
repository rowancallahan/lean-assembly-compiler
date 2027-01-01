-- uses: Memory AwkSpec Whole
/-! ## Reading a number (lib/Heap.lean: `readNum`) is `decimal` and `whole` of the specification -/
theorem isDig_eq (c : UInt8) : (isDig c.toUInt64 == 1) = isDigit c := by
  rw [isDig, isDigit, show (48 : UInt64) = (48 : UInt8).toUInt64 from rfl, show (57 : UInt64) = (57 : UInt8).toUInt64 from rfl]; simp only [le8]; cases h : (decide (48 ≤ c) && decide (c ≤ 57)) <;> simp
theorem isBlk_eq (c : UInt8) : (isBlk c.toUInt64 == 1) = isBlank' c := by
  have e (d : UInt8) : (c.toUInt64 == d.toUInt64) = (c == d) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, u64_eq]
  rw [isBlk, isBlank', show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, show (9 : UInt64) = (9 : UInt8).toUInt64 from rfl, show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl]
  simp only [e]; cases h : (c == 32 || c == 9 || c == 10) <;> simp
theorem digEnd_eq {h i e l} (N : Nat) (s : Str h i e l) (hN : l.length ≤ N) : Str h i (digEnd N h i e) (l.takeWhile isDigit) ∧ Str h (digEnd N h i e) e (l.dropWhile isDigit) := by
  refine passing isDigit (fun n i => digEnd n h i e) (fun _ => by simp only [digEnd]) (fun n i q => by simp only [digEnd]; rw [if_neg (by simp [q])]) (fun n i c q g => ?_) l N i s hN
  simp only [digEnd]; rw [g, isDig_eq]; cases q' : isDigit c <;> simp [q]
theorem blkEnd_eq {h i e l} (N : Nat) (s : Str h i e l) (hN : l.length ≤ N) : Str h i (blkEnd N h i e) (l.takeWhile isBlank') ∧ Str h (blkEnd N h i e) e (l.dropWhile isBlank') := by
  refine passing isBlank' (fun n i => blkEnd n h i e) (fun _ => by simp only [blkEnd]) (fun n i q => by simp only [blkEnd]; rw [if_neg (by simp [q])]) (fun n i c q g => ?_) l N i s hN
  simp only [blkEnd]; rw [g, isBlk_eq]; cases q' : isBlank' c <;> simp [q]
/-! ### Digits -/
def digitsFrom (n : Nat) (l : List UInt8) : Nat := l.foldl (fun n c => n * 10 + (c.toNat - 48)) n
theorem digitsFrom_cons (n c l) : digitsFrom n (c :: l) = digitsFrom (n * 10 + (c.toNat - 48)) l := by simp only [digitsFrom, List.foldl_cons]
theorem digitsFrom_add (l : List UInt8) : ∀ n, digitsFrom n l = n * 10 ^ l.length + digitsFrom 0 l := by
  induction l with
  | nil => intro n; simp [digitsFrom]
  | cons c l ih => intro n; rw [digitsFrom_cons, digitsFrom_cons, ih, ih (0 * 10 + _), List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10, Nat.add_assoc]
theorem digitsFrom_append (n a b) : digitsFrom n (a ++ b) = digitsFrom (digitsFrom n a) b := by rw [digitsFrom, List.foldl_append]; rfl
theorem digit_lt {c : UInt8} (h : isDigit c = true) : 48 ≤ c.toNat ∧ c.toNat - 48 < 10 := by rw [isDigit, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at h; simp at h; omega
theorem digitsFrom_lt (l : List UInt8) (h : ∀ c ∈ l, isDigit c = true) : digitsFrom 0 l < 10 ^ l.length := by
  induction l with
  | nil => simp [digitsFrom]
  | cons c l ih =>
    rw [digitsFrom_cons, digitsFrom_add, List.length_cons, Nat.pow_succ]
    have h1 := ih fun d hd => h d (by simp [hd]); have h2 := (digit_lt (h c (by simp))).2
    have : (0 * 10 + (c.toNat - 48)) * 10 ^ l.length ≤ 9 * 10 ^ l.length := Nat.mul_le_mul_right _ (by omega)
    omega
theorem digitsFrom_zero (l : List UInt8) (h : ∀ c ∈ l, isDigit c = true) : digitsFrom 0 l = 0 ↔ l.all (· == 48) = true := by
  induction l with
  | nil => simp [digitsFrom]
  | cons c l ih =>
    have h1 := ih fun d hd => h d (by simp [hd]); have h2 := (digit_lt (h c (by simp)))
    rw [digitsFrom_cons, digitsFrom_add, List.all_cons, Bool.and_eq_true, ← h1, beq_iff_eq]
    have p : 0 < 10 ^ l.length := Nat.pow_pos (by decide)
    constructor
    · intro r
      have r1 : (0 * 10 + (c.toNat - 48)) * 10 ^ l.length = 0 := by omega
      rcases Nat.mul_eq_zero.1 r1 with q | q
      · exact ⟨UInt8.toNat_inj.1 (by show c.toNat = 48; omega), by omega⟩
      · omega
    · rintro ⟨rfl, r⟩; rw [r]; simp
/-- the first q digits are the number without the last ones, the others are the rest -/
theorem digits_cut (l : List UInt8) (h : ∀ c ∈ l, isDigit c = true) (q : Nat) (hq : q ≤ l.length) :
    digitsFrom 0 (l.take q) = digitsFrom 0 l / 10 ^ (l.length - q) ∧ digitsFrom 0 (l.drop q) = digitsFrom 0 l % 10 ^ (l.length - q) := by
  have e : digitsFrom 0 l = digitsFrom 0 (l.take q) * 10 ^ (l.length - q) + digitsFrom 0 (l.drop q) := by
    conv => lhs; rw [← List.take_append_drop q l]
    rw [digitsFrom_append, digitsFrom_add, List.length_drop]
  have lt := digitsFrom_lt (l.drop q) fun c hc => h c (List.mem_of_mem_drop hc)
  rw [List.length_drop] at lt
  have p : 0 < 10 ^ (l.length - q) := Nat.pow_pos (by decide)
  rw [e]; constructor
  · rw [Nat.mul_comm, Nat.mul_add_div p, Nat.div_eq_of_lt lt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
/-! ### Numbers cut at 2^53 + 1 -/
def C53 : Nat := 9007199254740993
theorem clip_eq (g : UInt64) : (clip g).toNat = min g.toNat C53 := by
  rw [clip]; by_cases q : g < 9007199254740993
  · rw [if_pos q]; rw [lt64] at q; simp only [UInt64.reduceToNat] at q; unfold C53; omega
  · rw [if_neg q]; rw [lt64] at q; simp only [UInt64.reduceToNat] at q ⊢; unfold C53; omega
theorem clip_step {a : UInt64} {A : Nat} (h : a.toNat = min A C53) (d : UInt64) (hd : d.toNat < 10) : (clip (a * 10 + d)).toNat = min (A * 10 + d.toNat) C53 := by
  rw [clip_eq, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; unfold C53 at *; omega
theorem front_eq {h : Buf} {e : UInt64} (l : List UInt8) : ∀ (n : Nat) (i q a z : UInt64) (A : Nat), Str h i e l → l.length ≤ n → (∀ c ∈ l, isDigit c = true ∨ c = 46) → a.toNat = min A C53 →
    let D := l.filter (· != 46)
    (front n h i e q a z).a.toNat = min (digitsFrom A (D.take q.toNat)) C53 ∧ (front n h i e q a z).q.toNat = q.toNat - D.length ∧ (front n h i e q a z).z = if (D.drop q.toNat).all (· == 48) then z else 1 := by
  induction l with
  | nil =>
    intro n i q a z A s _ _ ha
    have : front n h i e q a z = ⟨a, q, z⟩ := by cases n with | zero => rfl | succ n => rw [front, if_neg s.nil.2]
    rw [this]; simp [digitsFrom, ha]
  | cons c l ih =>
    intro n i q a z A s hn hc ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, _⟩ := s.cons
    have hc' : ∀ d ∈ l, isDigit d = true ∨ d = 46 := fun d hd => hc d (by simp [hd])
    have e46 : (c.toUInt64 == 46) = (c == 46) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact u64_eq c 46
    have e48 : (c.toUInt64 == 48) = (c == 48) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact u64_eq c 48
    simp only [front]; rw [if_pos h1, h2, e46]
    by_cases p : c = 46
    · subst p; rw [if_pos (show ((46 : UInt8) == 46) = true from rfl)]; have := ih n (i + 1) q a z A h3 (by simpa using hn) hc' ha; simpa using this
    have cd : isDigit c = true := by rcases hc c (by simp) with r | r; exact r; exact absurd r p
    have F : (c :: l).filter (· != 46) = c :: l.filter (· != 46) := by rw [List.filter_cons, if_pos (by simp [p])]
    rw [if_neg (by simp [p]), F, e48]
    by_cases q0 : q = 0
    · subst q0; rw [if_pos (by decide)]
      obtain ⟨r1, r2, r3⟩ := ih n (i + 1) 0 a (if (c == 48) = true then z else 1) A h3 (by simpa using hn) hc' ha
      refine ⟨by simpa using r1, by simpa using r2, ?_⟩
      rw [r3]; simp only [UInt64.toNat_zero, List.drop_zero, List.all_cons]
      by_cases u : c = 48 <;> simp [u]
    · rw [if_neg (by simpa using q0)]
      have qp : 1 ≤ q.toNat := Nat.pos_of_ne_zero fun r => q0 (UInt64.toNat_inj.1 r)
      have q1 : (q - 1).toNat = q.toNat - 1 := sub_nat _ _ qp
      have d1 := digit_lt cd
      have dv : (c.toUInt64 - 48).toNat = c.toNat - 48 := by rw [sub_nat _ _ (by simpa using d1.1)]; simp
      obtain ⟨r1, r2, r3⟩ := ih n (i + 1) (q - 1) (clip (a * 10 + (c.toUInt64 - 48))) z (A * 10 + (c.toNat - 48)) h3 (by simpa using hn) hc' (by rw [clip_step ha _ (by omega), dv])
      rw [q1] at r1 r2 r3
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show q.toNat ≠ 0 by omega)
      rw [hm] at r1 r2 r3 ⊢; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at r1 r2 r3
      exact ⟨by rw [r1, Nat.succ_eq_add_one, List.take_succ_cons, digitsFrom_cons], by rw [r2, List.length_cons]; omega, by rw [r3, Nat.succ_eq_add_one, List.drop_succ_cons]⟩
theorem tens_eq (n : Nat) : ∀ (q a : UInt64) (A : Nat), a.toNat = min A C53 → (q.toNat ≤ n ∨ A = 0 ∨ C53 ≤ A * 10 ^ n) → (tens n q a).toNat = min (A * 10 ^ q.toNat) C53 := by
  induction n with
  | zero =>
    intro q a A ha h
    rw [tens, ha]
    rcases h with h | h | h
    · rw [show q.toNat = 0 by omega]; simp
    · subst h; simp
    · have h : C53 ≤ A := by simpa using h
      have : A * 1 ≤ A * 10 ^ q.toNat := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide)); omega
  | succ n ih =>
    intro q a A ha h
    have big : (9007199254740992 < a) = (C53 ≤ A) := by rw [lt64]; simp only [UInt64.reduceToNat]; unfold C53 at *; exact propext (by omega)
    rw [tens]
    by_cases q0 : q = 0
    · subst q0; rw [if_pos (by simp), ha]; simp
    by_cases a0 : A = 0
    · subst a0; have : a = 0 := UInt64.toNat_inj.1 (by simpa using ha); rw [if_pos (by simp [this]), ha]; simp
    have a1 : ¬ a = 0 := fun r => by rw [r] at ha; simp at ha; unfold C53 at ha; omega
    by_cases l : C53 ≤ A
    · rw [if_pos (by simp [big, l]), ha]
      have : A * 1 ≤ A * 10 ^ q.toNat := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide)); omega
    rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, big]; simp [q0, a1, l])]
    have qp : 1 ≤ q.toNat := Nat.pos_of_ne_zero fun r => q0 (UInt64.toNat_inj.1 r)
    have q1 : (q - 1).toNat = q.toNat - 1 := sub_nat _ _ qp
    have c1 := clip_step ha 0 (by decide)
    have e0 : a * 10 + 0 = a * 10 := by simp
    rw [e0] at c1
    rw [ih (q - 1) _ (A * 10) (by simpa using c1) ?_, q1, Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel qp]
    rcases h with h | h | h
    · exact .inl (by omega)
    · exact absurd h a0
    · exact .inr (.inr (by rwa [Nat.pow_succ, Nat.mul_comm _ 10, ← Nat.mul_assoc] at h))
theorem expo_eq {h : Buf} {e : UInt64} (l : List UInt8) : ∀ (n : Nat) (i a : UInt64) (A : Nat), Str h i e l → l.length ≤ n → (∀ c ∈ l, isDigit c = true) → a.toNat = min A (2 ^ 40) → (expo n h i e a).toNat = min (digitsFrom A l) (2 ^ 40) := by
  induction l with
  | nil =>
    intro n i a A s _ _ ha
    have : expo n h i e a = a := by cases n with | zero => rfl | succ n => rw [expo, if_neg s.nil.2]
    rw [this, ha]; rfl
  | cons c l ih =>
    intro n i a A s hn hc ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, _⟩ := s.cons
    have d1 := digit_lt (hc c (by simp))
    have dv : (c.toUInt64 - 48).toNat = c.toNat - 48 := by rw [sub_nat _ _ (by simpa using d1.1)]; simp
    rw [expo, if_pos h1, h2, digitsFrom_cons]; simp only
    refine ih n (i + 1) _ _ h3 (by simpa using hn) (fun d hd => hc d (by simp [hd])) ?_
    have g : (a * 10 + (c.toUInt64 - 48)).toNat = a.toNat * 10 + (c.toNat - 48) := by rw [UInt64.toNat_add, UInt64.toNat_mul, dv]; simp only [UInt64.reduceToNat]; omega
    by_cases q : a * 10 + (c.toUInt64 - 48) < 1099511627776
    · rw [if_pos q, g]; rw [lt64, g] at q; simp only [UInt64.reduceToNat] at q; omega
    · rw [if_neg q]; rw [lt64, g] at q; simp only [UInt64.reduceToNat] at q ⊢; omega

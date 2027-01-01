-- uses: AwkTree Cell
/-! ## lib/Whole.lean calculates as `compute` says -/
/-- the word `u` is the number `n` -/
def IsNum (u : UInt64) (n : Int) : Prop := n.natAbs ≤ 2 ^ 53 ∧ u.toNat = (n % 2 ^ 64).toNat
/-- what the program answers is what the specification answers; the number in the text of the reason is not looked at here -/
def Same (c : Calc) (r : Except Reason Int) : Prop := match r with
  | .ok n => c.why = 0 ∧ IsNum c.k n
  | .error (.notWhole _) => c.why = 1
  | .error (.large _) => c.why = 2
  | .error .zero => c.why = 3
  | _ => False
theorem u53 : (9007199254740992 : UInt64).toNat = 2 ^ 53 := rfl
theorem isNeg_eq {u n} (h : IsNum u n) : isNeg u = if n < 0 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [isNeg]; by_cases q : n < 0
  · rw [if_pos q, if_pos (by rw [UInt64.le_iff_toNat_le, h2]; show 9223372036854775808 ≤ _; omega)]
  · rw [if_neg q, if_neg (by rw [UInt64.le_iff_toNat_le, h2]; show ¬ 9223372036854775808 ≤ _; omega)]
theorem neg_nat (u : UInt64) : (0 - u).toNat = (2 ^ 64 - u.toNat) % 2 ^ 64 := by rw [UInt64.toNat_sub]; simp
theorem size_eq {u n} (h : IsNum u n) : (size53 u).toNat = n.natAbs := by
  rw [size53, isNeg_eq h]; obtain ⟨h1, h2⟩ := h
  by_cases q : n < 0
  · rw [if_pos q, if_pos (by decide), neg_nat, h2]; omega
  · rw [if_neg q, if_neg (by decide), h2]; omega
theorem signed_num (g : Bool) (k : UInt64) (hk : k.toNat ≤ 2 ^ 53) : IsNum (signed (if g then 1 else 0) k) (if g then -(k.toNat : Int) else k.toNat) := by
  cases g
  · exact ⟨by simpa using hk, by show k.toNat = _; simp only [Bool.false_eq_true, if_false]; omega⟩
  · refine ⟨by simp only [if_true]; omega, ?_⟩
    show (0 - k).toNat = _; rw [neg_nat]; simp only [if_true]; omega
/-- a result of size k, too large or not -/
theorem fit_eq (g : Bool) (k : UInt64) (n : Int) (what : Bytes) (hn : n = if g then -(k.toNat : Int) else k.toNat) : Same (fit (if g then 1 else 0) k) (checked n what) := by
  have e : n.natAbs = k.toNat := by rw [hn]; cases g <;> simp
  rw [fit, checked, inRange, e]
  by_cases q : k.toNat ≤ 2 ^ 53
  · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, u53]; omega), if_pos (show decide (k.toNat ≤ 2 ^ 53) = true by simpa using q)]; exact ⟨rfl, by rw [hn]; exact signed_num g k q⟩
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, u53]; omega), if_neg (show ¬ decide (k.toNat ≤ 2 ^ 53) = true by simpa using q)]; exact rfl
theorem sum_eq {u n v m} (h : IsNum u n) (h' : IsNum v m) (what) : Same (sum53 u v) (checked (n + m) what) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  have e : (u + v).toNat = ((n + m) % 2 ^ 64).toNat := by rw [UInt64.toNat_add]; omega
  have g : isNeg (u + v) = if decide (n + m < 0) then 1 else 0 := by
    rw [isNeg]; by_cases q : n + m < 0
    · rw [if_pos (by rw [UInt64.le_iff_toNat_le, e]; show 9223372036854775808 ≤ _; omega), if_pos (by simpa using q)]
    · rw [if_neg (by rw [UInt64.le_iff_toNat_le, e]; show ¬ 9223372036854775808 ≤ _; omega), if_neg (by simpa using q)]
  have s : (size53 (u + v)).toNat = (n + m).natAbs := by
    rw [size53, g]; by_cases q : n + m < 0
    · simp only [q, decide_true, if_true, beq_self_eq_true]; rw [neg_nat, e]; omega
    · simp only [q, decide_false, Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl]; rw [e]; omega
  rw [sum53]
  rw [g]; exact fit_eq _ _ _ _ (by rw [s]; by_cases q : n + m < 0 <;> simp [q] <;> omega)
theorem neg_num {v m} (h : IsNum v m) : IsNum (0 - v) (-m) := by
  obtain ⟨h1, h2⟩ := h; exact ⟨by omega, by rw [neg_nat, h2]; omega⟩
/-- do the signs_eq differ? -/
theorem signs_eq {u n v m} (h : IsNum u n) (h' : IsNum v m) : (if isNeg u == isNeg v then (0 : UInt64) else 1) = if (decide (n < 0) != decide (m < 0)) then 1 else 0 := by
  rw [isNeg_eq h, isNeg_eq h']; by_cases p : n < 0 <;> by_cases q : m < 0 <;> simp [p, q]
theorem mul_sign (n m : Int) : n * m = if (decide (n < 0) != decide (m < 0)) then -((n.natAbs * m.natAbs : Nat) : Int) else ((n.natAbs * m.natAbs : Nat) : Int) := by
  rw [Int.natCast_mul]
  by_cases p : n < 0 <;> by_cases q : m < 0 <;> simp only [p, q, decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, Bool.true_bne, Bool.false_bne, Bool.not_false]
  · rw [show (n.natAbs : Int) = -n by omega, show (m.natAbs : Int) = -m by omega, Int.neg_mul_neg]
  · rw [show (n.natAbs : Int) = -n by omega, show (m.natAbs : Int) = m by omega, Int.neg_mul, Int.neg_neg]
  · rw [show (n.natAbs : Int) = n by omega, show (m.natAbs : Int) = -m by omega, Int.mul_neg, Int.neg_neg]
  · rw [show (n.natAbs : Int) = n by omega, show (m.natAbs : Int) = m by omega]
theorem mult_eq {u n v m} (h : IsNum u n) (h' : IsNum v m) (what) : Same (times53 u v) (checked (n * m) what) := by
  have p := size_eq h; have q := size_eq h'
  rw [times53]
  by_cases big : n.natAbs ≠ 0 ∧ 2 ^ 53 / n.natAbs < m.natAbs
  · rw [if_pos (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, u53, p, q, ← UInt64.toNat_inj]; exact big)]
    have : 2 ^ 53 < n.natAbs * m.natAbs := by have := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero big.1)).1 big.2; rwa [Nat.mul_comm] at this
    rw [checked, inRange, Int.natAbs_mul, if_neg (by simpa using this)]; exact rfl
  · rw [if_neg (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, u53, p, q, ← UInt64.toNat_inj]; exact big), signs_eq h h']
    have small : n.natAbs * m.natAbs ≤ 2 ^ 53 := by
      by_cases z : n.natAbs = 0
      · rw [z]; omega
      · have : m.natAbs ≤ 2 ^ 53 / n.natAbs := by omega
        have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).1 this; rwa [Nat.mul_comm] at this
    exact fit_eq _ _ _ _ (by rw [UInt64.toNat_mul, p, q, Nat.mod_eq_of_lt (by omega)]; exact mul_sign n m)
theorem power_eq {u a} (h : IsNum u a) (ha : 2 ≤ a.natAbs) (what) (n : Nat) : ∀ (f : Nat) (r : UInt64) (k : Int) (c : UInt64), n < f → c.toNat = n → IsNum r k → k ≠ 0 → Same (power f u c r) (checked (k * a ^ n) what) := by
  induction n with
  | zero =>
    intro f r k c hf hc hr _
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    rw [power, if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, hc]; rfl), Int.pow_zero, Int.mul_one, checked, inRange, if_pos (by simpa using hr.1)]; exact ⟨rfl, hr⟩
  | succ n ih =>
    intro f r k c hf hc hr hk
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    rw [power, if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, hc]; show ¬ n + 1 = 0; omega)]; simp only
    have t := mult_eq hr h what
    have e : k * a ^ (n + 1) = k * a * a ^ n := by rw [Int.pow_succ, Int.mul_comm (a ^ n), Int.mul_assoc]
    rw [e]
    by_cases q : inRange (k * a) = true
    · rw [checked, if_pos q] at t
      rw [if_neg (by rw [t.1]; decide)]
      exact ih f _ _ _ (by omega) (by rw [sub_nat _ _ (by rw [hc]; show 1 ≤ _; omega), hc]; rfl) t.2 (Int.mul_ne_zero hk (by intro z; subst z; simp at ha))
    · rw [checked, if_neg q] at t
      have t : (times53 r u).why = 2 := t
      rw [if_pos (by rw [t]; decide), checked, inRange, if_neg]; · exact rfl
      simp only [inRange, decide_eq_true_eq] at q ⊢
      rw [Int.natAbs_mul]
      have : 1 ≤ (a ^ n).natAbs := by rw [Int.natAbs_pow]; exact Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul_left (k * a).natAbs this; omega
def Op.code : Op → UInt64
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .mod => 4
  | .pow => 5
theorem small_num (k : Int) (u : UInt64) (h : k.natAbs ≤ 1) (hu : u.toNat = (k % 2 ^ 64).toNat) : IsNum u k := ⟨by omega, hu⟩
/-- **the six operations** -/
theorem calc_eq (o : Op) {u a v b} (h : IsNum u a) (h' : IsNum v b) : Same (calc53 o.code u v) (compute o a b) := by
  have p := size_eq h; have q := size_eq h'
  have p53 := h.1; have q53 := h'.1
  have q0 : (size53 v == 0) = decide (b = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, q]; show _ = 0 ↔ _; omega
  cases o with
  | add => exact sum_eq h h' _
  | sub => have := sum_eq h (neg_num h') (intText a ++ Op.sub.text ++ intText b); rwa [← Int.sub_eq_add_neg] at this
  | mul => exact mult_eq h h' _
  | div =>
    simp only [calc53, Op.code, compute, q0]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    by_cases z : b = 0
    · rw [if_pos (by simpa using z), if_pos z]; exact rfl
    rw [if_neg (by simpa using z), if_neg z]
    have m0 : (size53 u % size53 v == 0) = decide (a.tmod b = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, p, q, ← Int.natAbs_eq_zero, Int.natAbs_tmod]; exact Iff.rfl
    rw [m0]
    by_cases w : a.tmod b = 0
    · rw [if_pos (by simpa using w), if_pos w, signs_eq h h']
      refine ⟨rfl, ?_⟩
      have le : (size53 u / size53 v).toNat ≤ 2 ^ 53 := by rw [UInt64.toNat_div, p]; exact Nat.le_trans (Nat.div_le_self _ _) p53
      have e : a.tdiv b = if (decide (a < 0) != decide (b < 0)) then -((size53 u / size53 v).toNat : Int) else ((size53 u / size53 v).toNat : Int) := by
        rw [UInt64.toNat_div, p, q, Int.natCast_ediv]
        by_cases s : a < 0 <;> by_cases t : b < 0 <;> simp only [s, t, decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, Bool.true_bne, Bool.false_bne, Bool.not_false]
        · rw [show (a.natAbs : Int) = -a by omega, show (b.natAbs : Int) = -b by omega, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]
        · rw [show (a.natAbs : Int) = -a by omega, show (b.natAbs : Int) = b by omega, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
        · rw [show (a.natAbs : Int) = a by omega, show (b.natAbs : Int) = -b by omega, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_neg, Int.neg_neg]
        · rw [show (a.natAbs : Int) = a by omega, show (b.natAbs : Int) = b by omega, ← Int.tdiv_eq_ediv_of_nonneg (by omega)]
      rw [e]; exact signed_num _ _ le
    · rw [if_neg (by simpa using w), if_neg w]; exact rfl
  | mod =>
    simp only [calc53, Op.code, compute, q0]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    by_cases z : b = 0
    · rw [if_pos (by simpa using z), if_pos z]; exact rfl
    rw [if_neg (by simpa using z), if_neg z, isNeg_eq h]
    refine ⟨rfl, ?_⟩
    have le : (size53 u % size53 v).toNat ≤ 2 ^ 53 := by rw [UInt64.toNat_mod, p]; exact Nat.le_trans (Nat.mod_le _ _) p53
    have e : a.tmod b = if decide (a < 0) then -((size53 u % size53 v).toNat : Int) else ((size53 u % size53 v).toNat : Int) := by
      rw [UInt64.toNat_mod, p, q, ← Int.natAbs_tmod]
      by_cases s : a < 0
      · have := Int.tmod_nonneg b (show 0 ≤ -a by omega); rw [Int.neg_tmod] at this; simp only [s, decide_true, if_true]; omega
      · have := Int.tmod_nonneg b (show 0 ≤ a by omega); simp only [s, decide_false, Bool.false_eq_true, if_false]; omega
    have := signed_num (decide (a < 0)) _ le
    rw [← e] at this; simpa using this
  | pow =>
    simp only [calc53, Op.code, compute]
    simp only [show ((5 : UInt64) == 0) = false from rfl, show ((5 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, Bool.false_eq_true, if_false]
    rw [isNeg_eq h']
    have p1 : (size53 u == 1) = decide (a.natAbs = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, p]; rfl
    have p0 : (size53 u == 0) = decide (a = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, p]; show _ = 0 ↔ _; omega
    have even : (size53 v % 2 == 0) = decide (b % 2 = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, q]; show _ % 2 = 0 ↔ _; omega
    rw [p1, p0, q0, even]
    have one : IsNum 1 1 := small_num 1 1 (by decide) (by decide)
    by_cases s1 : a.natAbs = 1
    · rw [if_pos (by simpa using s1)]
      have ab : a = 1 ∨ a = -1 := by omega
      rcases ab with rfl | rfl
      · have r : ∀ x : Except Reason Int, x = .ok 1 → Same { why := 0, k := if decide (b % 2 = 0) = true then 1 else u } x := by
          rintro x rfl; exact ⟨rfl, by split; exact one; exact h⟩
        apply r; by_cases n : b < 0
        · rw [if_pos n, if_pos rfl]
        · rw [if_neg n, if_pos (.inr rfl)]; split <;> rfl
      · have r : ∀ x : Except Reason Int, x = .ok (if b % 2 = 0 then 1 else -1) → Same { why := 0, k := if decide (b % 2 = 0) = true then 1 else u } x := by
          rintro x rfl; refine ⟨rfl, ?_⟩; by_cases t : b % 2 = 0
          · simp only [t, decide_true, if_true]; exact one
          · simp only [t, decide_false, Bool.false_eq_true, if_false]; exact h
        apply r; by_cases n : b < 0
        · rw [if_pos n, if_neg (by decide), if_pos rfl]
        · rw [if_neg n, if_neg (by decide), if_pos rfl]
    rw [if_neg (by simpa using s1)]
    have a1 : ¬ a = 1 := by omega
    have a2 : ¬ a = -1 := by omega
    by_cases n : b < 0
    · simp only [if_pos n, a1, a2, if_false, beq_self_eq_true, if_true]
      by_cases z : a = 0
      · simp only [z, decide_true, if_true]; exact rfl
      · simp only [z, decide_false, Bool.false_eq_true, if_false]; exact rfl
    simp only [if_neg n, a1, a2, or_false, if_false, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true]
    by_cases z : a = 0
    · simp only [z, decide_true, if_true]
      refine ⟨rfl, ?_⟩; by_cases t : b = 0
      · simp only [t, decide_true, if_true]; exact one
      · simp only [t, decide_false, Bool.false_eq_true, if_false]; exact small_num 0 0 (by decide) (by decide)
    simp only [z, decide_false, Bool.false_eq_true, if_false]
    by_cases big : 53 < b
    · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, q]; show 53 < _; omega), if_pos big]; exact rfl
    · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, q]; show ¬ 53 < _; omega), if_neg big]
      have := power_eq h (by omega) (intText a ++ Op.pow.text ++ intText b) b.natAbs 54 1 1 (size53 v) (by omega) q one (by decide)
      rwa [Int.one_mul] at this

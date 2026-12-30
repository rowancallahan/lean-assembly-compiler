-- uses: Numerals
/-! ### The value -/
theorem digits_big (k : Nat) : k < 10 ^ (digits k).length := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    rw [digits]; split
    · simpa using ‹_›
    · rename_i q
      have := ih (k / 10) (by omega)
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_succ]; omega
theorem digits_small {m k : Nat} (h : (digits m).length ≤ k) : m < 10 ^ k := Nat.lt_of_lt_of_le (digits_big m) (Nat.pow_le_pow_right (by decide) h)
theorem digits_more {m k : Nat} (m0 : m ≠ 0) (h : ¬ (digits m).length ≤ k) : 10 ^ k ≤ m := by
  apply Nat.le_of_not_lt; intro q; apply h
  cases k with
  | zero => exact absurd (by simpa using q) m0
  | succ k => exact digits_upto k m q
/-- the number in the first q of L digits; if there are fewer, with zeros behind them -/
def upTo (N L q : Nat) : Nat := if q ≤ L then N / 10 ^ (L - q) else N * 10 ^ (q - L)
/-- what is behind them -/
def restOf (N L q : Nat) : Nat := if q ≤ L then N % 10 ^ (L - q) else 0
def WholeIs (w : Option (Int × Bool)) (P R : Nat) : Prop := match w with
  | none => 2 ^ 53 < P
  | some (n, exact) => n = P ∧ P ≤ 2 ^ 53 ∧ (exact = true ↔ R = 0)
theorem whole_eq (N L q : Nat) (e : Int) (hN : N < 10 ^ L) (hq : (q : Int) = L + e ∨ (L + e < 0 ∧ q = 0) ∨ (20 < e ∧ L + 20 < q)) :
    WholeIs (Decimal.mk false N e).whole (upTo N L q) (restOf N L q) := by
  have ten : ∀ a b : Nat, a ≤ b → 10 ^ a ≤ 10 ^ b := fun a b h => Nat.pow_le_pow_right (by decide) h
  rw [Decimal.whole]; simp only
  by_cases n0 : N = 0
  · subst n0; rw [if_pos rfl]; refine ⟨?_, ?_, ?_⟩ <;> simp [upTo, restOf]
  rw [if_neg n0]
  by_cases e0 : 0 ≤ e
  · rw [if_pos e0]
    by_cases e20 : 20 < e
    · rw [if_pos e20]
      show 2 ^ 53 < upTo N L q
      rw [upTo, if_neg (by omega)]
      have h1 := ten 21 (q - L) (by omega)
      have h2 : 1 * 10 ^ (q - L) ≤ N * 10 ^ (q - L) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (2 : Nat) ^ 53 < 10 ^ 21 := by decide
      omega
    · rw [if_neg e20]
      have qe : (q : Int) = L + e := by omega
      have pe : upTo N L q = N * 10 ^ e.natAbs := by
        rw [upTo]; split
        · have : e = 0 := by omega
          rw [show L - q = 0 by omega, this]; simp
        · rw [show q - L = e.natAbs by omega]
      have re : restOf N L q = 0 := by rw [restOf]; split; · rw [show L - q = 0 by omega, Nat.pow_zero, Nat.mod_one]
                                       rfl
      rw [pe, re]; split
      · exact ⟨by simp, ‹_›, by simp⟩
      · show 2 ^ 53 < _; omega
  · rw [if_neg e0]
    by_cases d : (digits N).length ≤ e.natAbs
    · rw [if_pos d]
      have lt := digits_small d
      have pe : upTo N L q = 0 := by
        rw [upTo, if_pos (by omega)]; rcases hq with h | h | h
        · rw [show L - q = e.natAbs by omega]; exact Nat.div_eq_of_lt lt
        · rw [show L - q = L by omega]; exact Nat.div_eq_of_lt hN
        · omega
      have re : restOf N L q = N := by
        rw [restOf, if_pos (by omega)]; rcases hq with h | h | h
        · rw [show L - q = e.natAbs by omega]; exact Nat.mod_eq_of_lt lt
        · rw [show L - q = L by omega]; exact Nat.mod_eq_of_lt hN
        · omega
      rw [pe, re]; exact ⟨rfl, by decide, by simp [n0]⟩
    · rw [if_neg d]
      have ge := digits_more n0 d
      have : e.natAbs < L := by
        apply Nat.lt_of_not_le; intro r; have := ten _ _ r; omega
      have qe : L - q = e.natAbs := by omega
      have pe : upTo N L q = N / 10 ^ e.natAbs := by rw [upTo, if_pos (by omega), qe]
      have re : restOf N L q = N % 10 ^ e.natAbs := by rw [restOf, if_pos (by omega), qe]
      rw [pe, re]; split
      · exact ⟨by simp, ‹_›, by simp⟩
      · show 2 ^ 53 < _; omega
def Reads (r : Read) (N : Nat) (e : Int) : Prop := r.got = 1 ∧ (r.z = 1 ↔ N = 0) ∧ (r.z = 1 ∨ r.z = 0) ∧ ∃ P R, WholeIs (Decimal.mk false N e).whole P R ∧ (P ≤ 2 ^ 53 → r.k.toNat = P ∧ r.why = if R = 0 then 0 else 1) ∧ (2 ^ 53 < P → r.why = 2)
theorem valued_eq {h i r D} (q to : UInt64) (e : Int) (s : Str h i r D) (hh : h.length < 2 ^ 32) (hc : ∀ c ∈ D, isDigit c = true ∨ c = 46)
    (hq : let L := (D.filter (· != 46)).length; (q.toNat : Int) = L + e ∨ (L + e < 0 ∧ q.toNat = 0) ∨ (20 < e ∧ L + 20 < q.toNat)) :
    Reads (valued h i r q to) (digitsFrom 0 (D.filter (· != 46))) e ∧ (valued h i r q to).to = to := by
  have l1 := s.le
  rw [valued]
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hn]; simp only
  obtain ⟨f1, f2, f3⟩ := front_eq D n i q 0 0 0 s (by omega) hc (by decide)
  generalize front n h i r q 0 0 = f at f1 f2 f3 ⊢
  have dd : ∀ c ∈ D.filter (· != 46), isDigit c = true := by
    intro c hc'; rw [List.mem_filter] at hc'; rcases hc c hc'.1 with r | r; exact r; subst r; simp at hc'
  generalize D.filter (· != 46) = E at *
  have lt := digitsFrom_lt E dd
  simp only at hq
  have fin : (tens n f.q f.a).toNat = min (upTo (digitsFrom 0 E) E.length q.toNat) C53 := by
    rw [tens_eq n f.q f.a _ f1 ?_, f2, upTo]
    · by_cases c : q.toNat ≤ E.length
      · rw [if_pos c, (digits_cut E dd _ c).1, show q.toNat - E.length = 0 by omega]; simp
      · rw [if_neg c, List.take_of_length_le (by omega)]
    · by_cases z : digitsFrom 0 (E.take q.toNat) = 0
      · exact .inr (.inl z)
      · refine .inr (.inr ?_)
        have h1 : 10 ^ 17 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 1 * 10 ^ n ≤ digitsFrom 0 (E.take q.toNat) * 10 ^ n := Nat.mul_le_mul_right _ (by omega)
        have h3 : C53 ≤ 10 ^ 17 := by decide
        omega
  have rst : f.z = if restOf (digitsFrom 0 E) E.length q.toNat = 0 then 0 else 1 := by
    rw [f3, restOf]
    by_cases c : q.toNat ≤ E.length
    · rw [if_pos c, ← (digits_cut E dd _ c).2]
      have := digitsFrom_zero (E.drop q.toNat) fun c hc => dd c (List.mem_of_mem_drop hc)
      by_cases w : digitsFrom 0 (E.drop q.toNat) = 0
      · rw [if_pos w, if_pos (this.1 w)]
      · rw [if_neg w, if_neg fun r => w (this.2 r)]
    · rw [if_neg c, List.drop_of_length_le (by omega)]; simp
  have wh := whole_eq (digitsFrom 0 E) E.length q.toNat e lt hq
  generalize hP : upTo (digitsFrom 0 E) E.length q.toNat = P at *
  generalize hR : restOf (digitsFrom 0 E) E.length q.toNat = R at *
  have big : (9007199254740992 < tens n f.q f.a) = (2 ^ 53 < P) := by rw [lt64, fin]; simp only [UInt64.reduceToNat]; unfold C53; exact propext (by omega)
  have zero : (tens n f.q f.a = 0) = (P = 0) := by rw [← UInt64.toNat_inj, fin]; simp only [UInt64.toNat_zero]; unfold C53; exact propext (by omega)
  have nz : digitsFrom 0 E = 0 ↔ P = 0 ∧ R = 0 := by
    rw [← hP, ← hR, upTo, restOf]; split
    · constructor
      · intro r; rw [r]; simp
      · rintro ⟨r1, r2⟩; have := Nat.div_add_mod (digitsFrom 0 E) (10 ^ (E.length - q.toNat)); rw [r1, r2] at this; simpa using this.symm
    · constructor
      · intro r; rw [r]; simp
      · rintro ⟨r1, _⟩; rcases Nat.mul_eq_zero.1 r1 with r | r; exact r; exact absurd r (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have rz : f.z = 0 ↔ R = 0 := by rw [rst]; split <;> simp [*]
  refine ⟨⟨rfl, ?_, ?_, P, R, wh, ?_, ?_⟩, trivial⟩
  · rw [nz]; simp only [Bool.and_eq_true, beq_iff_eq, zero, rz]; split <;> simp [*]
  · simp only; split <;> simp
  · intro p; simp only [big]; rw [if_neg (by omega)]; exact ⟨by rw [fin]; unfold C53; omega, rst⟩
  · intro p; simp only [big]; rw [if_pos p]
/-! ### The parts -/
theorem all_take (l : List UInt8) (f : UInt8 → Bool) : ∀ c ∈ l.takeWhile f, f c = true := by
  induction l with
  | nil => simp
  | cons d l ih =>
    intro c hc; rw [List.takeWhile_cons] at hc; split at hc
    · rcases List.mem_cons.1 hc with rfl | h; assumption; exact ih c h
    · simp at hc
theorem noPoint {l : List UInt8} (h : ∀ c ∈ l, isDigit c = true) : l.filter (· != 46) = l := by
  rw [List.filter_eq_self]; intro c hc; have := h c hc; by_cases q : c = 46
  · subst q; exact absurd this (by decide)
  · simp [q]
theorem byte_is (c : UInt8) (n : UInt64) (hn : n.toNat < 256) : (c.toUInt64 == n) = decide (c = n.toUInt8) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn c n hn]
theorem Str.pos_iff {h i e l} (s : Str h i e l) : i < e ↔ l ≠ [] := by
  cases l with
  | nil => simp [s.nil.2]
  | cons c l => simp [s.cons.1]
/-- **a number without a sign** -/
theorem plainNum_eq {h i e l} (s : Str h i e l) (hh : h.length < 2 ^ 32) : match unsigned l with
    | none => (plainNum h i e).got = 0
    | some (N, k, r) => Reads (plainNum h i e) N k ∧ Str h (plainNum h i e).to e r ∧ ∃ w, w ≠ [] ∧ l = w ++ r := by
  have l0 := s.le
  rw [plainNum, unsigned]
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hn]; simp only
  obtain ⟨p1, p2⟩ := digEnd_eq n s (by omega)
  have da := all_take l isDigit
  have cut : l = l.takeWhile isDigit ++ l.dropWhile isDigit := (List.takeWhile_append_dropWhile).symm
  generalize digEnd n h i e = p at *
  generalize l.takeWhile isDigit = a at *
  generalize l.dropWhile isDigit = r at *
  have l1 := p1.le; have l2 := p2.le
  -- behind the point
  obtain ⟨u, hu, m1, m2, db, u1, u2, cut2⟩ : ∃ u : UInt64, (if (decide (p < e) && bget h p == 46) = true then digEnd n h (p + 1) e else p) = u ∧ Str h i u (a ++ (if r.head? = some 46 then 46 :: (pointOf r).1 else [])) ∧ Str h u e (pointOf r).2 ∧
      (∀ c ∈ (pointOf r).1, isDigit c = true) ∧ ((u == p || u == p + 1) = decide ((pointOf r).1 = [])) ∧ u.toNat ≤ e.toNat ∧ r = (if r.head? = some 46 then 46 :: (pointOf r).1 else []) ++ (pointOf r).2 := by
    have non : ∀ r : List UInt8, r.head? ≠ some 46 → pointOf r = ([], r) := by
      intro r q; rw [pointOf.eq_def]; split; · simp at q
      · rfl
    by_cases q : r.head? = some 46
    · obtain ⟨r', rfl⟩ : ∃ r', r = 46 :: r' := by cases r with | nil => simp at q | cons c r => simp at q; exact ⟨r, by rw [q]⟩
      obtain ⟨c1, c2, c3, c4⟩ := p2.cons
      obtain ⟨g1, g2⟩ := digEnd_eq n c3 (by simp at l0 l2; have := congrArg List.length cut; simp at this; omega)
      refine ⟨_, by rw [if_pos (by simp [c1, c2])], ?_, g2, all_take _ _, ?_, by have := g2.le; omega, by simp [pointOf]⟩
      · have one : Str h p (p + 1) [46] := ⟨by simp [c4], by have := g1.le; have := c3.le; omega, fun k hk => by simp at hk; subst hk; exact p2.2.2 0 (by simp)⟩
        rw [if_pos q]; exact p1.join (one.join g1)
      · have := g1.le; simp only [pointOf]
        rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro r; apply List.eq_nil_of_length_eq_zero; rcases r with r | r <;> rw [r] at this <;> omega
        · intro r; rw [r] at this; exact .inr (UInt64.toNat_inj.1 (by simpa using this.1.symm))
    · rw [non r q]
      refine ⟨p, by rw [if_neg]; cases r with | nil => simp [p2.nil.2] | cons c r => (obtain ⟨c1, c2, _⟩ := p2.cons; rw [c2, byte_is _ _ (by decide)]; simp at q ⊢; intro _; exact q), by simpa [q] using p1, p2, by simp, by simp, by omega, by simp [q]⟩
  rw [hu]
  have dab : ∀ c ∈ a ++ (pointOf r).1, isDigit c = true := by intro c hc; rcases List.mem_append.1 hc with h | h; exact da c h; exact db c h
  have fil : (a ++ (if r.head? = some 46 then 46 :: (pointOf r).1 else [])).filter (· != 46) = a ++ (pointOf r).1 := by
    rw [List.filter_append, noPoint da]; split
    · rw [List.filter_cons, if_neg (by decide), noPoint db]
    · rename_i q; have : (pointOf r).1 = [] := by rw [pointOf.eq_def]; split; · simp at q
                                                  rfl
      rw [this]; rfl
  have all46 : ∀ c ∈ a ++ (if r.head? = some 46 then 46 :: (pointOf r).1 else []), isDigit c = true ∨ c = 46 := by
    intro c hc; rcases List.mem_append.1 hc with h | h; exact .inl (da c h)
    split at h
    · rcases List.mem_cons.1 h with h | h; exact .inr h; exact .inl (db c h)
    · simp at h
  have none1 : (p == i && (u == p || u == p + 1)) = decide (a = [] ∧ (pointOf r).1 = []) := by
    rw [u1, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have : p = i ↔ a = [] := ⟨fun r => List.eq_nil_of_length_eq_zero (by rw [r] at l1; omega), fun r => UInt64.toNat_inj.1 (by rw [r] at l1; simpa using l1.1.symm)⟩
    rw [this]
  rw [none1]
  by_cases z : a = [] ∧ (pointOf r).1 = []
  · rw [if_pos z, if_pos (by simpa using z)]
  rw [if_neg z, if_neg (by simpa using z)]
  have V := fun (q to : UInt64) (k : Int) hq => valued_eq (h := h) (i := i) (r := u) (e := k) q to m1 hh all46 hq
  rw [fil] at V
  have val : valueOfDigits (a ++ (pointOf r).1) = digitsFrom 0 (a ++ (pointOf r).1) := rfl
  have pi : (p - i).toNat = a.length := by rw [sub_nat _ _ (by omega)]; omega
  have ne : ∀ t : List UInt8, a ++ ((if r.head? = some 46 then 46 :: (pointOf r).1 else []) ++ t) ≠ [] := by
    intro t q; have q1 := List.append_eq_nil_iff.1 q; have q2 := List.append_eq_nil_iff.1 q1.2; apply z; refine ⟨q1.1, ?_⟩
    have := fil; rw [q1.1, q2.1] at this; simpa using this.symm
  have whole : l = a ++ ((if r.head? = some 46 then 46 :: (pointOf r).1 else []) ++ (pointOf r).2) := by rw [← cut2]; exact cut
  generalize (if r.head? = some 46 then 46 :: (pointOf r).1 else []) = mid at *
  generalize (pointOf r).1 = b at *
  generalize (pointOf r).2 = t at *
  have la : a.length + b.length ≤ l.length := by have := congrArg List.length fil; have := List.length_filter_le (· != 46) (a ++ mid); have := congrArg List.length whole; simp at *; omega
  -- no exponent
  have plain : Reads (valued h i u (p - i) u) (valueOfDigits (a ++ b)) (-(b.length : Int)) ∧ Str h (valued h i u (p - i) u).to e t ∧ ∃ w, w ≠ [] ∧ l = w ++ t := by
    obtain ⟨v1, v2⟩ := V (p - i) u (-(b.length : Int)) (.inl (by rw [pi]; simp; omega))
    rw [val, v2]; exact ⟨v1, m2, a ++ mid, by have := ne []; simpa using this, by rw [whole]; simp⟩
  cases t with
  | nil => rw [if_neg (by simp [m2.nil.2])]; exact plain
  | cons c t =>
    obtain ⟨c1, c2, c3, c4⟩ := m2.cons
    have e1 : (decide (u < e) && (bget h u == 101 || bget h u == 69)) = decide (c = 101 ∨ c = 69) := by
      rw [c2, byte_is _ _ (by decide), byte_is _ _ (by decide)]; simp [c1]
    rw [e1]; simp only [expOf]
    by_cases q : c = 101 ∨ c = 69
    · rw [if_pos (by simpa using q), if_pos q]
      -- the sign of the exponent
      have sg : Str h (if (decide (u + 1 < e) && (bget h (u + 1) == 45 || bget h (u + 1) == 43)) = true then u + 2 else u + 1) e (signOf t).2 ∧
          (decide (u + 1 < e) && bget h (u + 1) == 45) = (signOf t).1 ∧ ∃ w, t = w ++ (signOf t).2 := by
        cases t with
        | nil => simp only [c3.nil.2]; exact ⟨by simpa [signOf] using c3, by simp [signOf], [], by simp [signOf]⟩
        | cons d t =>
          obtain ⟨d1, d2, d3, _⟩ := c3.cons
          rw [d2, byte_is _ _ (by decide), byte_is _ _ (by decide)]
          have u2 : u + 1 + 1 = u + 2 := by rw [UInt64.add_assoc]; rfl
          rw [u2] at d3
          by_cases q1 : d = 45
          · subst q1; simp only [d1]; exact ⟨by simpa [signOf] using d3, by simp [signOf], [45], by simp [signOf]⟩
          by_cases q2 : d = 43
          · subst q2; simp only [d1]; exact ⟨by simpa [signOf] using d3, by simp [signOf], [43], by simp [signOf]⟩
          have : signOf (d :: t) = (false, d :: t) := by rw [signOf.eq_def]; split <;> simp_all
          rw [this]; exact ⟨by simpa [q1, q2] using c3, by simp [q1], [], by simp⟩
      obtain ⟨g1, g2, w, g3⟩ := sg
      generalize (if (decide (u + 1 < e) && (bget h (u + 1) == 45 || bget h (u + 1) == 43)) = true then u + 2 else u + 1) = d at *
      obtain ⟨x1, x2⟩ := digEnd_eq n g1 (by have := g1.le; omega)
      have dx := all_take (signOf t).2 isDigit
      have cut3 : (signOf t).2 = (signOf t).2.takeWhile isDigit ++ (signOf t).2.dropWhile isDigit := (List.takeWhile_append_dropWhile).symm
      generalize digEnd n h d e = f at *
      generalize (signOf t).2.takeWhile isDigit = X at *
      generalize (signOf t).2.dropWhile isDigit = T at *
      have lx := x1.le
      have fd : (f == d) = decide (X = []) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact ⟨fun r => List.eq_nil_of_length_eq_zero (by rw [r] at lx; omega), fun r => UInt64.toNat_inj.1 (by rw [r] at lx; simpa using lx.1.symm)⟩
      rw [fd]
      by_cases y : X = []
      · rw [if_pos (by simpa using y), if_pos y]; exact plain
      · rw [if_neg (by simpa using y), if_neg y, g2]
        have ex := expo_eq X n d 0 0 x1 (by omega) dx (by decide)
        have vx : valueOfDigits X = digitsFrom 0 X := rfl
        have big : a.length < 2 ^ 32 := by omega
        have lb : b.length < 2 ^ 32 := by omega
        have := UInt64.toNat_lt u
        have ok : ∀ q' : UInt64, (q'.toNat : Int) = (a ++ b).length + expVal (-(b.length : Int)) (some ((signOf t).1, X, T)) ∨ ((a ++ b).length + expVal (-(b.length : Int)) (some ((signOf t).1, X, T)) < 0 ∧ q'.toNat = 0) ∨
            (20 < expVal (-(b.length : Int)) (some ((signOf t).1, X, T)) ∧ (a ++ b).length + 20 < q'.toNat) →
            Reads (valued h i u q' f) (valueOfDigits (a ++ b)) (expVal (-(b.length : Int)) (some ((signOf t).1, X, T))) ∧ Str h (valued h i u q' f).to e T ∧ ∃ w, w ≠ [] ∧ l = w ++ T := by
          intro q' hq'
          obtain ⟨v1, v2⟩ := V q' f _ hq'
          rw [val, v2]; refine ⟨v1, x2, a ++ (mid ++ (c :: (w ++ X))), ne _, ?_⟩
          rw [whole]; conv => lhs; rw [g3, cut3]
          simp
        apply ok
        rw [expVal, vx]
        cases hs : (signOf t).1
        · simp only [Bool.false_eq_true, if_false]
          have : (p - i + expo n h d f 0).toNat = a.length + min (digitsFrom 0 X) (2 ^ 40) := by rw [UInt64.toNat_add, pi, ex]; omega
          rw [this]; simp only [List.length_append]; omega
        · simp only [if_true]
          by_cases lt : expo n h d f 0 < p - i
          · rw [if_pos lt]; rw [lt64, pi, ex] at lt
            rw [sub_nat _ _ (by rw [pi, ex]; omega), pi, ex]; simp only [List.length_append]; omega
          · rw [if_neg lt]; rw [lt64, pi, ex] at lt; simp only [List.length_append, UInt64.toNat_zero, and_true]; omega
    · rw [if_neg (by simpa using q), if_neg q]; exact plain
/-! ### With blanks and a sign: what the interpreter asks for -/
theorem reads_num {r : Read} {N : Nat} {e : Int} (neg : Bool) (h : Reads r N e) : match (Decimal.mk neg N e).whole with
    | none => r.why = 2
    | some (n, exact) => IsNum (if neg then 0 - r.k else r.k) n ∧ r.why = if exact then 0 else 1 := by
  obtain ⟨_, _, _, P, R, w, h1, h2⟩ := h
  have e : (Decimal.mk neg N e).whole = (Decimal.mk false N e).whole.map fun p => (if neg then -p.1 else p.1, p.2) := by
    rw [Decimal.whole, Decimal.whole]; simp only
    cases neg
    · simp
    · simp only [if_true, Bool.false_eq_true, if_false]
      split
      · rfl
      · split
        · split
          · rfl
          · split <;> rfl
        · split
          · rfl
          · split <;> rfl
  rw [e]; generalize (Decimal.mk false N _).whole = w' at w ⊢
  cases w' with
  | none => exact h2 w
  | some p =>
    obtain ⟨n, ex⟩ := p
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨k1, k2⟩ := h1 w2
    have w1 : n = (P : Int) := w1
    refine ⟨?_, by rw [k2]; cases ex <;> simp_all⟩
    have i : IsNum r.k n := ⟨by rw [w1]; simpa using w2, by rw [k1, w1]; omega⟩
    cases neg
    · exact i
    · exact neg_num i
theorem readNum_eq {h i e l} (s : Str h i e l) (hh : h.length < 2 ^ 32) : match decimal l with
    | none => (readNum h i e).got = 0
    | some (d, r) => (readNum h i e).got = 1 ∧ Str h (readNum h i e).to e r ∧ ((readNum h i e).z = if d.m = 0 then 1 else 0) ∧
        Str h i (readNum h i e).to (l.take (l.length - r.length)) ∧ match d.whole with
        | none => (readNum h i e).why = 2
        | some (n, exact) => IsNum (readNum h i e).k n ∧ (readNum h i e).why = if exact then 0 else 1 := by
  have l0 := s.le
  rw [readNum, decimal]
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hn]; simp only
  obtain ⟨p1, p2⟩ := blkEnd_eq n s (by omega)
  have cut : l = l.takeWhile isBlank' ++ l.dropWhile isBlank' := (List.takeWhile_append_dropWhile).symm
  generalize blkEnd n h i e = j at *
  generalize l.takeWhile isBlank' = a at *
  generalize l.dropWhile isBlank' = b at *
  -- what remains after `unsigned`
  have fin : ∀ (r : Read) (neg : Bool) (N : Nat) (k : Int) (t w : List UInt8), Reads r N k → Str h r.to e t → l = w ++ t → ∀ r' : Read, r' = ⟨r.got, r.why, if neg then 0 - r.k else r.k, r.z, r.to⟩ →
      r'.got = 1 ∧ Str h r'.to e t ∧ (r'.z = if N = 0 then 1 else 0) ∧ Str h i r'.to (l.take (l.length - t.length)) ∧ match (Decimal.mk neg N k).whole with
        | none => r'.why = 2
        | some (n, exact) => IsNum r'.k n ∧ r'.why = if exact then 0 else 1 := by
    rintro r neg N k t w rd st lw r' rfl
    refine ⟨rd.1, st, ?_, ?_, reads_num neg rd⟩
    · by_cases q : N = 0
      · rw [if_pos q]; exact rd.2.1.2 q
      · rw [if_neg q]; rcases rd.2.2.1 with z | z; exact absurd (rd.2.1.1 z) q; exact z
    · obtain ⟨u, u1, u2⟩ := (s.of_eq lw).append
      have : u = r.to := UInt64.toNat_inj.1 (by have := u2.le; have := st.le; omega)
      subst this; rw [lw]; simpa using u1
  have key : ∀ (neg : Bool) (j' : UInt64) (c d : List UInt8), Str h j' e d → l = c ++ d → ∀ r' : Read, r' = ⟨(plainNum h j' e).got, (plainNum h j' e).why, if neg then 0 - (plainNum h j' e).k else (plainNum h j' e).k, (plainNum h j' e).z, (plainNum h j' e).to⟩ →
      match (unsigned d).map (fun (m, e, r) => (Decimal.mk neg m e, r)) with
      | none => r'.got = 0
      | some (d, r) => r'.got = 1 ∧ Str h r'.to e r ∧ (r'.z = if d.m = 0 then 1 else 0) ∧ Str h i r'.to (l.take (l.length - r.length)) ∧ match d.whole with
        | none => r'.why = 2
        | some (n, exact) => IsNum r'.k n ∧ r'.why = if exact then 0 else 1 := by
    intro neg j' c d sd lc r' hr'
    have := plainNum_eq sd hh
    generalize plainNum h j' e = r at *
    cases hu : unsigned d with
    | none => rw [hu] at this; subst hr'; exact this
    | some t =>
      obtain ⟨N, k, t⟩ := t
      rw [hu] at this; obtain ⟨t1, t2, w, _, t3⟩ := this
      exact fin r neg N k t (c ++ w) t1 t2 (by rw [lc, t3]; simp) r' hr'
  cases b with
  | nil =>
    rw [if_neg (by simp [p2.nil.2])]; exact key false j a [] p2 cut _ rfl
  | cons c b =>
    obtain ⟨c1, c2, c3, _⟩ := p2.cons
    rw [c2, byte_is _ _ (by decide), byte_is _ _ (by decide)]; simp only [c1, decide_true, Bool.true_and]
    by_cases q1 : c = 45
    · subst q1; rw [if_pos (by decide)]; exact key true (j + 1) (a ++ [45]) b c3 (by rw [cut]; simp) _ (by simp)
    by_cases q2 : c = 43
    · subst q2; rw [if_pos (by decide)]; exact key false (j + 1) (a ++ [43]) b c3 (by rw [cut]; simp) _ (by simp)
    have : signOf (c :: b) = (false, c :: b) := by rw [signOf.eq_def]; split <;> simp_all
    rw [if_neg (by simpa using ⟨q1, q2⟩), this]; exact key false j a (c :: b) p2 cut _ rfl
theorem all_blank (l : List UInt8) : l.dropWhile isBlank' = [] ↔ l.all isBlank' = true := by
  induction l with
  | nil => simp
  | cons c l ih => rw [List.dropWhile_cons, List.all_cons]; cases isBlank' c <;> simp [ih]
theorem looksNum_eq {h i e l} (s : Str h i e l) (hh : h.length < 2 ^ 32) : looksNum h i e = if looksNumber l then 1 else 0 := by
  have := readNum_eq s hh
  rw [looksNum, looksNumber]
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hn]; simp only
  cases hd : decimal l with
  | none => rw [hd] at this; rw [show (readNum h i e).got = 0 from this]; rfl
  | some p =>
    obtain ⟨d, r⟩ := p
    rw [hd] at this; obtain ⟨t1, t2, _⟩ := this
    rw [t1]; obtain ⟨b1, b2⟩ := blkEnd_eq n t2 (by have := t2.le; omega)
    have : (blkEnd n h (readNum h i e).to e == e) = r.all isBlank' := by
      rw [Bool.eq_iff_iff, beq_iff_eq, ← all_blank]
      exact ⟨fun q => List.eq_nil_of_length_eq_zero (by have := b2.le; rw [q] at this; omega), fun q => by rw [q] at b2; exact b2.nil.1⟩
    rw [this]; simp

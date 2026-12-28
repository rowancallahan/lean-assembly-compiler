-- uses: Lit Int Text Order Print
/-- a whole number, maybe with a `-` in front (43 is `+`), less than 2^40 away from 0 -/
def whole? (a : List UInt8) : Option Int := if a.head? = some 43 then none else integer a
def zero? (a : List UInt8) : Prop := a = [] ∨ whole? a = some 0
instance (a) : Decidable (zero? a) := inferInstanceAs (Decidable (_ ∨ _))
def grammar? (a : List UInt8) : Prop := a = text "(" ∨ a = text ")" ∨ a = text "+"
instance (a) : Decidable (grammar? a) := inferInstanceAs (Decidable (_ ∨ _))
def wrong : UInt8 × List UInt8 := (2, [])
/-- the status is 1 for the empty word and 0, else 0 -/
def aWord (a : List UInt8) : UInt8 × List UInt8 := (if zero? a then 1 else 0, a ++ [10])
def aNumber (k : Int) : UInt8 × List UInt8 := (if k = 0 then 1 else 0, (if k < 0 then [45] else []) ++ digits k.natAbs ++ [10])
/-- as numbers if both are numbers, else as in a dictionary -/
def compared (a b : List UInt8) : Ordering :=
  match whole? a, whole? b with
  | some m, some n => if m = n then .eq else if m < n then .lt else .gt
  | _, _ => if a = b then .eq else if a < b then .lt else .gt
def comparisons : List (List UInt8 × List Ordering) :=
  [(text "<", [.lt]), (text "=", [.eq]), (text "<=", [.lt, .eq]), (text ">", [.gt]), (text "!=", [.lt, .gt]), (text ">=", [.eq, .gt])]
/-- `/` and `%` round towards 0 -/
def arithmetic (o : List UInt8) (m n : Int) : UInt8 × List UInt8 :=
  if o = text "+" then aNumber (m + n) else if o = text "-" then aNumber (m - n) else
  if o = text "*" then (if m.natAbs < 2 ^ 32 ∧ n.natAbs < 2 ^ 32 then aNumber (m * n) else wrong) else
  if n = 0 then wrong else if o = text "/" then aNumber (m.tdiv n) else if o = text "%" then aNumber (m.tmod n) else wrong
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match args with
  | [a] => if grammar? a then wrong else aWord a
  | [a, o, b] =>
    if a = text "(" ∧ b = text ")" then (if grammar? o then wrong else aWord o) else
    if grammar? a ∨ grammar? b then wrong else
    if o = text "|" then (if ¬ zero? a then aWord a else if ¬ zero? b then aWord b else aNumber 0) else
    if o = text "&" then (if ¬ zero? a ∧ ¬ zero? b then aWord a else aNumber 0) else
    match comparisons.find? fun c => o = c.1 with
    | some c => aNumber (if compared a b ∈ c.2 then 1 else 0)
    | none => match whole? a, whole? b with
      | some m, some n => arithmetic o m n
      | _, _ => wrong
  | _ => wrong
def out (r : UInt8 × List UInt8) : List UInt8 := r.1 :: r.2
theorem whole_eq {x p a} (h : IsAt x p a) :
    match whole? a with
    | some k => ((whole x p).toNat : Int) = 2199023255552 + k ∧ -1099511627776 < k ∧ k < 1099511627776
    | none => whole x p = 0 := by
  obtain ⟨h0, j, h1, h2⟩ := h
  have hi := int_eq h0 h1 h2
  have key : (rd x p == 43) = decide (a.head? = some 43) := by
    cases a with
    | nil => rw [h1.nil_eq, h2]; rfl
    | cons b l => rw [h1.cons.2.1, Bool.eq_iff_iff]; simp [eqn]
  rw [whole?, whole, key]
  by_cases q : a.head? = some 43
  · simp only [q, if_true, decide_true]
  · simp only [q, if_false, decide_false, Bool.false_eq_true]; exact hi
theorem null_eq {x p a} (h : IsAt x p a) : null x p = if zero? a then 1 else 0 := by
  have hw := whole_eq h
  obtain ⟨h0, j, h1, h2⟩ := h
  have e : (rd x p == 0) = decide (a = []) := by
    cases a with
    | nil => rw [h1.nil_eq, h2]; rfl
    | cons b l => simp only [List.mem_cons, not_or] at h0; rw [h1.cons.2.1]; simp [zero8, Ne.symm h0.1]
  have f : (whole x p == 2199023255552) = decide (whole? a = some 0) := by
    cases hv : whole? a with
    | none => rw [hv] at hw; simp only at hw; rw [hw]; simp
    | some k =>
      rw [hv] at hw; simp only at hw
      by_cases q : k = 0
      · subst q; have : whole x p = 2199023255552 := UInt64.toNat_inj.1 (by simp; omega)
        simp [this]
      · have : ¬ whole x p = 2199023255552 := fun r => by rw [r] at hw; simp at hw; omega
        simp [this, q]
  rw [null, e, f]; by_cases q : zero? a
  · rw [if_pos q, if_pos (by simpa [zero?] using q)]
  · rw [if_neg q, if_neg (by simpa [zero?] using q)]
theorem special_eq {x p a} (h : IsAt x p a) : (special x p == 1) = decide (grammar? a) := by
  have k1 := h.word 0x28 (text "(") (by decide); have k2 := h.word 0x29 (text ")") (by decide); have k3 := h.word 0x2b (text "+") (by decide)
  simp only [special, k1, k2, k3]
  by_cases q1 : a = text "(" <;> by_cases q2 : a = text ")" <;> by_cases q3 : a = text "+" <;> simp [grammar?, q1, q2, q3]
theorem word_out {x p a} (h : IsAt x p a) : word x p = out (aWord a) := by
  have hn := null_eq h
  obtain ⟨h0, j, h1, h2⟩ := h
  rw [word, argEnd_eq a h0 _ x p j h1 h2 h1.fuel, copy_all h1, hn, out, aWord]
  split <;> simp [put]
theorem answer_eq (x : List UInt8) (s a : UInt64) (k : Int) (hs : s = 0 ∨ s = 1) (hk : k = if s = 1 then -(a.toNat : Int) else a.toNat) : answer x s a = out (aNumber k) := by
  have ha : a = 0 ↔ k = 0 := by rw [← UInt64.toNat_inj]; simp only [UInt64.toNat_zero]; split at hk <;> omega
  have hd : k.natAbs = a.toNat := by split at hk <;> omega
  have hn : (s == 1 && a != 0) = decide (k < 0) := by
    by_cases q : s = 1
    · subst q; simp only [if_true] at hk
      by_cases r : a = 0
      · simp [r, ha.1 r]
      · have := mt ha.2 r; have : k < 0 := by omega
        simp [r, this]
    · have : ¬ k < 0 := by rw [if_neg q] at hk; omega
      simp [q, this]
  simp only [answer, dec20, hn, out, aNumber, hd]
  by_cases q : k = 0
  · simp [q, ha.2 q, put]
  · have := mt ha.1 q
    by_cases r : k < 0 <;> simp [q, this, r, put]
theorem cmp_eq {x p r a b} (h : IsAt x p a) (h' : IsAt x r b) : cmpWords x p r = (match compared a b with | .lt => 0 | .eq => 1 | .gt => 2) := by
  have w1 := whole_eq h; have w2 := whole_eq h'
  obtain ⟨h0, j, h1, h2⟩ := h; obtain ⟨g0, j', g1, g2⟩ := h'
  have hw : order (len' x) x p (argEnd (len' x) x p) r (argEnd (len' x) x r) = (match (if a = b then .eq else if a < b then .lt else .gt : Ordering) with | .lt => 0 | .eq => 1 | .gt => 2) := by
    rw [argEnd_eq a h0 _ x p j h1 h2 h1.fuel, argEnd_eq b g0 _ x r j' g1 g2 g1.fuel, order_seg h1 g1]
    split
    · rfl
    · split <;> rfl
  simp only [cmpWords, compared, hw]
  cases v1 : whole? a with
  | none => rw [v1] at w1; simp only at w1; simp [w1]
  | some m => cases v2 : whole? b with
    | none => rw [v2] at w2; simp only at w2; simp [w2]
    | some n =>
      rw [v1] at w1; rw [v2] at w2; simp only at w1 w2
      have n1 : ¬ whole x p = 0 := fun q => by rw [q] at w1; simp at w1; omega
      have n2 : ¬ whole x r = 0 := fun q => by rw [q] at w2; simp at w2; omega
      have e1 : (whole x p = whole x r) = (m = n) := propext ⟨fun q => by rw [q] at w1; omega, fun q => UInt64.toNat_inj.1 (by omega)⟩
      have e2 : (whole x p < whole x r) = (m < n) := by rw [lt64]; exact propext ⟨fun q => by omega, fun q => by omega⟩
      simp only [bne_iff_ne, ne_eq, n1, n2, not_false_eq_true, Bool.and_eq_true, and_self, if_true, beq_iff_eq, e1, e2]
      split
      · rfl
      · split <;> rfl
theorem mag_eq {a : UInt64} {m : Int} (h : (a.toNat : Int) = 2199023255552 + m) (h1 : -1099511627776 < m) (h2 : m < 1099511627776) : (mag a).toNat = m.natAbs ∧ neg a = if m < 0 then 1 else 0 := by
  have e : (a < 2199023255552) = (m < 0) := by rw [lt64]; simp only [UInt64.reduceToNat]; exact propext ⟨fun q => by omega, fun q => by omega⟩
  have : a.toNat < 2 ^ 64 := a.toNat_lt
  simp only [mag, neg, e]
  refine ⟨?_, trivial⟩
  split
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
/-- the sign of a product or quotient -/
theorem by_sign (m n : Int) (f : Nat → Nat → Nat) (g : Int → Int → Int) (h1 : ∀ a b : Nat, g a b = f a b) (h2 : ∀ a b, g (-a) b = - g a b) (h3 : ∀ a b, g a (-b) = - g a b) :
    g m n = if (if (if m < 0 then 1 else 0 : UInt64) == (if n < 0 then 1 else 0 : UInt64) then 0 else 1 : UInt64) = 1 then -(f m.natAbs n.natAbs : Int) else f m.natAbs n.natAbs := by
  by_cases p : m < 0 <;> by_cases q : n < 0
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, m = -(a : Int) := ⟨m.natAbs, by omega⟩; obtain ⟨b, rfl⟩ : ∃ a : Nat, n = -(a : Int) := ⟨n.natAbs, by omega⟩
    simp only [p, q, if_true]; simp [h1, h2, h3]
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, m = -(a : Int) := ⟨m.natAbs, by omega⟩; obtain ⟨b, rfl⟩ : ∃ a : Nat, n = (a : Int) := ⟨n.natAbs, by omega⟩
    simp only [p, q, if_true, if_false]; simp [h1, h2]
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, m = (a : Int) := ⟨m.natAbs, by omega⟩; obtain ⟨b, rfl⟩ : ∃ a : Nat, n = -(a : Int) := ⟨n.natAbs, by omega⟩
    simp only [p, q, if_true, if_false]; simp [h1, h3]
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, m = (a : Int) := ⟨m.natAbs, by omega⟩; obtain ⟨b, rfl⟩ : ∃ a : Nat, n = (a : Int) := ⟨n.natAbs, by omega⟩
    simp only [p, q, if_false]; simp [h1]
theorem by_sign' (m n : Int) (f : Nat → Nat → Nat) (g : Int → Int → Int) (h1 : ∀ a b : Nat, g a b = f a b) (h2 : ∀ a b, g (-a) b = - g a b) (h3 : ∀ a b, g a (-b) = - g a b) :
    g m n = if (if (if m < 0 then 1 else 0 : UInt64) = (if n < 0 then 1 else 0 : UInt64) then 0 else 1 : UInt64) = 1 then -((f m.natAbs n.natAbs : Nat) : Int) else ((f m.natAbs n.natAbs : Nat) : Int) := by
  have := by_sign m n f g h1 h2 h3; simpa only [beq_iff_eq] using this
theorem tmod_sign (m n : Int) : m.tmod n = if (if m < 0 then 1 else 0 : UInt64) = 1 then -((m.natAbs % n.natAbs : Nat) : Int) else ((m.natAbs % n.natAbs : Nat) : Int) := by
  have hn : m.tmod n = m.tmod (n.natAbs : Int) := by
    rcases Int.natAbs_eq n with q | q
    · rw [← q]
    · conv => lhs; rw [q]
      rw [Int.tmod_neg]
  have hk : ∀ a k : Nat, (a : Int).tmod (k : Int) = ((a % k : Nat) : Int) := fun _ _ => rfl
  rw [hn]
  by_cases p : m < 0
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, m = -(a : Int) := ⟨m.natAbs, by omega⟩; simp only [p, if_true, Int.neg_tmod, hk, Int.natAbs_neg, Int.natAbs_natCast]
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, m = (a : Int) := ⟨m.natAbs, by omega⟩; simp only [p, if_false, hk, Int.natAbs_natCast]; rfl
theorem math_eq {x q o a b} (hq : IsAt x q o) (m n : Int) (ha : (a.toNat : Int) = 2199023255552 + m ∧ -1099511627776 < m ∧ m < 1099511627776) (hb : (b.toNat : Int) = 2199023255552 + n ∧ -1099511627776 < n ∧ n < 1099511627776) :
    math x q a b = out (arithmetic o m n) := by
  have k1 := hq.word 0x2b (text "+") (by decide); have k2 := hq.word 0x2d (text "-") (by decide); have k3 := hq.word 0x2a (text "*") (by decide)
  have k4 := hq.word 0x2f (text "/") (by decide); have k5 := hq.word 0x25 (text "%") (by decide)
  obtain ⟨a1, a2, a3⟩ := ha; obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨m1, m2⟩ := mag_eq a1 a2 a3; obtain ⟨n1, n2⟩ := mag_eq b1 b2 b3
  have za : ¬ a = 0 := fun r => by rw [r] at a1; simp at a1; omega
  have zb : ¬ b = 0 := fun r => by rw [r] at b1; simp at b1; omega
  have hs : ∀ (P : Prop) [Decidable P], (if P then 0 else 1 : UInt64) = 0 ∨ (if P then 0 else 1 : UInt64) = 1 := fun P _ => by by_cases q : P <;> simp [q]
  have hw : put [] 2 = out wrong := rfl
  have hab : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
  simp only [math, k1, k2, k3, k4, k5, arithmetic, beq_iff_eq, Bool.or_eq_true, za, zb, or_self, if_false, decide_eq_true_eq, hw]
  by_cases o1 : o = text "+"
  · simp only [if_pos o1]
    by_cases r : a + b < 4398046511104
    · rw [if_pos r]; rw [lt64, hab] at r; simp at r
      refine answer_eq x 1 _ _ (.inr rfl) ?_
      rw [if_pos rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hab]; simp; omega), hab]; simp; omega
    · rw [if_neg r]; rw [lt64, hab] at r; simp at r
      refine answer_eq x 0 _ _ (.inl rfl) ?_
      rw [if_neg (by decide), UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hab]; simp; omega), hab]; simp; omega
  · simp only [if_neg o1]
    by_cases o2 : o = text "-"
    · simp only [if_pos o2]
      by_cases r : a < b
      · rw [if_pos r]; rw [lt64] at r
        refine answer_eq x 1 _ _ (.inr rfl) ?_
        rw [if_pos rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
      · rw [if_neg r]; rw [lt64] at r
        refine answer_eq x 0 _ _ (.inl rfl) ?_
        rw [if_neg (by decide), UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    · simp only [if_neg o2]
      by_cases o3 : o = text "*"
      · simp only [if_pos o3, UInt64.le_iff_toNat_le, m1, n1, UInt64.reduceToNat]
        by_cases r : m.natAbs < 2 ^ 32 ∧ n.natAbs < 2 ^ 32
        · rw [if_pos r, if_neg (by omega)]
          refine answer_eq x _ _ _ (hs _) ?_
          have : (mag a * mag b).toNat = m.natAbs * n.natAbs := by
            rw [UInt64.toNat_mul, m1, n1, Nat.mod_eq_of_lt]
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' r.1 r.2) (by decide)
          rw [this, m2, n2]; exact by_sign' m n (· * ·) (· * ·) (fun a b => by simp) Int.neg_mul Int.mul_neg
        · rw [if_neg r, if_pos (by omega)]
      · simp only [if_neg o3]
        have zn : (mag b = 0) = (n = 0) := by rw [← UInt64.toNat_inj, n1]; simp
        simp only [zn]
        by_cases r : n = 0
        · rw [if_pos r, if_pos r]
        · rw [if_neg r, if_neg r]
          by_cases o4 : o = text "/"
          · simp only [if_pos o4]
            refine answer_eq x _ _ _ (hs _) ?_
            rw [UInt64.toNat_div, m1, n1, m2, n2]; exact by_sign' m n (· / ·) Int.tdiv (fun a b => (Int.ofNat_tdiv a b).symm) Int.neg_tdiv Int.tdiv_neg
          · simp only [if_neg o4]
            by_cases o5 : o = text "%"
            · simp only [if_pos o5]
              refine answer_eq x _ _ _ (by rw [m2]; split <;> simp) ?_
              rw [UInt64.toNat_mod, m1, n1, m2]; exact tmod_sign m n
            · simp only [if_neg o5]
theorem three_eq {x p q r a o b} (h1 : IsAt x p a) (h2 : IsAt x q o) (h3 : IsAt x r b) (fs inp) : three x p q r = out (spec [a, o, b] fs inp) := by
  have a1 := h1.word 0x28 (text "(") (by decide); have b1 := h3.word 0x29 (text ")") (by decide)
  have o1 := h2.word 0x7c (text "|") (by decide); have o2 := h2.word 0x26 (text "&") (by decide)
  have e1 := h2.word 0x3c (text "<") (by decide); have e2 := h2.word 0x3d (text "=") (by decide); have e3 := h2.word 0x3d3c (text "<=") (by decide)
  have e4 := h2.word 0x3e (text ">") (by decide); have e5 := h2.word 0x3d21 (text "!=") (by decide); have e6 := h2.word 0x3d3e (text ">=") (by decide)
  have s0 := special_eq h2; have s1 := special_eq h1; have s2 := special_eq h3
  have z1 := null_eq h1; have z2 := null_eq h3
  have hz : ∀ (P : Prop) [Decidable P], ((if P then 1 else 0 : UInt64) == 0) = decide (¬ P) := fun P _ => by by_cases q : P <;> simp [q]
  have hw : put [] 2 = out wrong := rfl
  have h0 : answer x 0 0 = out (aNumber 0) := answer_eq x 0 0 0 (.inl rfl) rfl
  have yes : ∀ (k : UInt64) (l : List Ordering), ((k >>> (match compared a b with | .lt => 0 | .eq => 1 | .gt => 2)) &&& 1) = (if compared a b ∈ l then 1 else 0) → answer x 0 ((k >>> cmpWords x p r) &&& 1) = out (aNumber (if compared a b ∈ l then 1 else 0)) := by
    intro k l hk; rw [cmp_eq h1 h3, hk]; refine answer_eq x 0 _ _ (.inl rfl) ?_; split <;> rfl
  have w1 := whole_eq h1; have w2 := whole_eq h3
  simp only [three, spec, a1, b1, s0, s1, s2, z1, z2, hz, o1, o2, word_out h1, word_out h2, word_out h3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hw, h0]
  by_cases c1 : a = text "(" ∧ b = text ")"
  · rw [if_pos c1, if_pos c1]; split <;> rfl
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : grammar? a ∨ grammar? b
    · rw [if_pos c2, if_pos c2]
    · rw [if_neg c2, if_neg c2]
      by_cases c3 : o = text "|"
      · rw [if_pos c3, if_pos c3]; split
        · rfl
        · split <;> rfl
      · rw [if_neg c3, if_neg c3]
        by_cases c4 : o = text "&"
        · rw [if_pos c4, if_pos c4]; split <;> rfl
        · rw [if_neg c4, if_neg c4]
          simp only [cmpOp, e1, e2, e3, e4, e5, e6, comparisons, List.find?]
          by_cases p1 : o = text "<"
          · simp only [p1, if_true, decide_true]; exact yes 1 _ (by cases compared a b <;> decide)
          · by_cases p2 : o = text "="
            · simp only [p1, p2, if_true, if_false, decide_true, decide_false]; exact yes 2 _ (by cases compared a b <;> decide)
            · by_cases p3 : o = text "<="
              · simp only [p1, p2, p3, if_true, if_false, decide_true, decide_false]; exact yes 3 _ (by cases compared a b <;> decide)
              · by_cases p4 : o = text ">"
                · simp only [p1, p2, p3, p4, if_true, if_false, decide_true, decide_false]; exact yes 4 _ (by cases compared a b <;> decide)
                · by_cases p5 : o = text "!="
                  · simp only [p1, p2, p3, p4, p5, if_true, if_false, decide_true, decide_false]; exact yes 5 _ (by cases compared a b <;> decide)
                  · by_cases p6 : o = text ">="
                    · simp only [p1, p2, p3, p4, p5, p6, if_true, if_false, decide_true, decide_false]; exact yes 6 _ (by cases compared a b <;> decide)
                    · simp only [p1, p2, p3, p4, p5, p6, if_false, decide_false, bne_self_eq_false, Bool.false_eq_true]
                      cases v1 : whole? a with
                      | none => rw [v1] at w1; simp only at w1; rw [math, if_pos (by simp [w1])]; rfl
                      | some m => cases v2 : whole? b with
                        | none => rw [v2] at w2; simp only at w2; rw [math, if_pos (by simp [w2])]; rfl
                        | some n => rw [v1] at w1; rw [v2] at w2; exact math_eq h2 m n w1 w2
theorem expr_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have h0 := h.zero
  generalize block args fs inp = x at *
  have k : ∀ n : UInt64, n.toNat = args.length → rd x 0 = n := fun n hn => UInt64.toNat_inj.1 (by omega)
  have no : ∀ n : UInt64, n.toNat ≠ args.length → (rd x 0 == n) = false := fun n hn => by simp; intro r; rw [r] at h3; exact hn h3
  rw [m]
  match args, h1, h3, h0, k, no with
  | [], _, _, _, _, no => simp only [no 1 (by decide), no 3 (by decide), Bool.false_eq_true, if_false]; rfl
  | [a], h1, _, h0, k, _ =>
    have g1 := (atArg h1 (h0 a (by simp))).1
    simp only [k 1 rfl, beq_self_eq_true, if_true, special_eq g1, word_out g1, spec, decide_eq_true_eq]; split <;> rfl
  | [a, b], _, _, _, _, no => simp only [no 1 (by simp), no 3 (by simp), Bool.false_eq_true, if_false]; rfl
  | [a, b, c], h1, _, h0, k, no =>
    obtain ⟨g1, h1⟩ := atArg h1 (h0 a (by simp)); obtain ⟨g2, h1⟩ := atArg h1 (h0 b (by simp)); have g3 := (atArg h1 (h0 c (by simp))).1
    simp only [no 1 (by simp), k 3 rfl, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, three_eq g1 g2 g3 fs inp]; rfl
  | a :: b :: c :: d :: as, _, _, _, _, no => simp only [no 1 (by simp), no 3 (by simp), Bool.false_eq_true, if_false]; rfl

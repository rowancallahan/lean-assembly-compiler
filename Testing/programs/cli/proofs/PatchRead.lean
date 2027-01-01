-- uses: PatchSpec Cell Same
/-! ## Reading a line -/
theorem begins_eq (n : Nat) : ∀ {x : List UInt8} {i e s : UInt64} {l : List UInt8}, Seg x i e l → 0 < i.toNat →
    (∃ r, after (unpack n s) l = some r ∧ Seg x (begins n x i e s) e r ∧ 0 < (begins n x i e s).toNat) ∨ (after (unpack n s) l = none ∧ begins n x i e s = 0) := by
  induction n with
  | zero => intro x i e s l h h0; exact .inl ⟨l, rfl, h, h0⟩
  | succ n ih =>
    intro x i e s l h h0
    rw [unpack, begins]
    by_cases z : (s == 0) = true
    · rw [if_pos z, if_pos z]; exact .inl ⟨l, rfl, h, h0⟩
    rw [if_neg z, if_neg z]
    cases l with
    | nil => rw [if_neg (by simp [h.nil])]; exact .inr ⟨rfl, rfl⟩
    | cons d l =>
      obtain ⟨h1, h2, h3, _⟩ := h.cons
      have c : (rd x i == s &&& 255) = decide (d = (s &&& 255).toUInt8) := by
        rw [h2, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← UInt8.toNat_inj]
        have : (s &&& 255).toNat < 256 := by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt this]; simp
      rw [after, c]
      by_cases q : d = (s &&& 255).toUInt8
      · rw [if_pos q, if_pos (by simp [h1, q])]
        exact ih h3 (by have := h.le; have := h3.le; simp at *; omega)
      · rw [if_neg q, if_neg (by simp only [q, decide_false, Bool.and_false]; decide)]; exact .inr ⟨rfl, rfl⟩
theorem digit_rd (d : UInt8) : (decide (48 ≤ d.toUInt64) && decide (d.toUInt64 ≤ 57)) = digit? d := by
  rw [digit?, Bool.eq_iff_iff]; simp [UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le]
theorem digitsEnd_eq (l : List UInt8) : ∀ {n : Nat} {x : List UInt8} {i e : UInt64}, Seg x i e l → l.length ≤ n →
    Seg x i (digitsEnd n x i e) (l.takeWhile digit?) ∧ Seg x (digitsEnd n x i e) e (l.dropWhile digit?) := by
  induction l with
  | nil =>
    intro n x i e h _
    have : digitsEnd n x i e = i := by cases n with | zero => rfl | succ n => rw [digitsEnd, if_neg (by simp [h.nil])]
    rw [this]; cases h.nil_eq; exact ⟨h, h⟩
  | cons d l ih =>
    intro n x i e h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    have c : (decide (i < e) && decide (48 ≤ rd x i) && decide (rd x i ≤ 57)) = digit? d := by rw [h2, ← digit_rd]; simp [h1]
    rw [digitsEnd, c]
    by_cases q : digit? d = true
    · rw [if_pos q, List.takeWhile_cons_of_pos q, List.dropWhile_cons_of_pos q]
      have w := ih h3 (by simpa using hn)
      obtain ⟨u, u1, u2⟩ := (h.of_eq (show d :: l = (d :: l.takeWhile digit?) ++ l.dropWhile digit? by simp)).append
      have e1 : u = digitsEnd n x (i + 1) e := UInt64.toNat_inj.1 (by have := u2.le; have := w.2.le; omega)
      rw [← e1]; exact ⟨u1, u2⟩
    · rw [if_neg q, List.takeWhile_cons_of_neg q, List.dropWhile_cons_of_neg q]
      obtain ⟨u, u1, u2⟩ := (h.of_eq (show d :: l = [] ++ (d :: l) from rfl)).append
      cases u1.nil_eq; exact ⟨u1, h⟩
theorem value_eq (l : List UInt8) : ∀ {n : Nat} {x : List UInt8} {i e k : UInt64}, Seg x i e l → l.length ≤ n → l.all digit? = true → k.toNat ≤ 1099511627776 →
    (value n x i e k).toNat = min (l.foldl (fun n d => n * 10 + (d.toNat - 48)) k.toNat) 1099511627776 := by
  induction l with
  | nil =>
    intro n x i e k h _ _ hk
    have : value n x i e k = k := by cases n with | zero => rfl | succ n => rw [value, if_neg (by simp [h.nil])]
    rw [this]; simp; omega
  | cons d l ih =>
    intro n x i e k h hn ha hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have hg' : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by simpa [digit?, UInt8.le_iff_toNat_le] using ha.1
    have e1 : (k * 10 + (d.toUInt64 - 48)).toNat = k.toNat * 10 + (d.toNat - 48) := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
    have em : (if k * 10 + (d.toUInt64 - 48) < 1099511627776 then k * 10 + (d.toUInt64 - 48) else 1099511627776).toNat = min (k.toNat * 10 + (d.toNat - 48)) 1099511627776 := by
      split <;> rename_i q <;> simp only [UInt64.lt_iff_toNat_lt, e1, UInt64.reduceToNat] at q ⊢ <;> omega
    rw [value, if_pos (by simpa using h1), h2]
    simp only []
    rw [ih h3 (by simpa using hn) ha.2 (Nat.le_trans (Nat.le_of_eq em) (Nat.min_le_right _ _)), em, fold_min]; rfl
theorem all_take (l : List UInt8) : (l.takeWhile digit?).all digit? = true := by
  induction l with
  | nil => rfl
  | cons d l ih => by_cases q : digit? d = true
                   · rw [List.takeWhile_cons_of_pos q]; simp [q]
                   · rw [List.takeWhile_cons_of_neg q]; rfl
/-- a number in front of the text -/
theorem oneNumber_eq {x i e l} (h : Seg x i e l) :
    (oneNumber l = none ∧ digitsEnd (len' x) x i e = i) ∨ ∃ a r, oneNumber l = some (a, r) ∧ digitsEnd (len' x) x i e ≠ i ∧ (value (len' x) x i (digitsEnd (len' x) x i e) 0).toNat = a ∧ a ≤ 1099511627776 ∧ Seg x (digitsEnd (len' x) x i e) e r ∧ i.toNat ≤ (digitsEnd (len' x) x i e).toNat := by
  obtain ⟨h1, h2⟩ := digitsEnd_eq l h h.fuel
  rw [oneNumber, number]
  by_cases q : l.takeWhile digit? = []
  · rw [if_neg (by simp [q])]; rw [q] at h1; exact .inl ⟨rfl, h1.nil_eq.symm⟩
  · rw [if_pos ⟨q, all_take l⟩]
    refine .inr ⟨_, _, rfl, fun r => ?_, value_eq _ h1 h1.fuel (all_take l) (by simp), Nat.min_le_right _ _, h2, by have := h1.le; omega⟩
    have := h1.le; have := List.length_pos_iff.2 q; rw [r] at *; omega
structure SpanIs (x : List UInt8) (i e : UInt64) (p : Span) (a : Nat) (b : Option Nat) (r : List UInt8) : Prop where
  count : p.n = if b = none then 1 else 2
  first : p.a.toNat = a
  le : a ≤ 1099511627776
  second : ∀ c, b = some c → p.b.toNat = c ∧ c ≤ 1099511627776
  place : i.toNat ≤ p.j.toNat
  rest : Seg x p.j e r
theorem span_eq {x i e l} (h : Seg x i e l) : (oneOrTwo l = none ∧ (span x i e).n = 0) ∨ ∃ a b r, oneOrTwo l = some (a, b, r) ∧ SpanIs x i e (span x i e) a b r := by
  rw [span, oneOrTwo]
  rcases oneNumber_eq h with ⟨h1, h2⟩ | ⟨a, r, h1, h2, h3, h4, h5, h6⟩
  · rw [h1]; simp only [h2, beq_self_eq_true, if_true]; exact .inl ⟨trivial, rfl⟩
  · rw [h1]
    generalize digitsEnd (len' x) x i e = j at *
    simp only [beq_iff_eq, h2, if_false]
    cases r with
    | nil =>
      rw [if_neg (by simp [h5.nil])]
      exact .inr ⟨a, none, [], rfl, rfl, h3, h4, by simp, h6, h5⟩
    | cons d r =>
      obtain ⟨g1, g2, g3, g4⟩ := h5.cons
      by_cases q : d = 44
      · subst q
        rw [if_pos (by simp [g1, g2])]
        simp only [after, if_true]
        rcases oneNumber_eq g3 with ⟨k1, k2⟩ | ⟨c, r', k1, k2, k3, k4, k5, k6⟩
        · rw [k1, if_pos k2]; exact .inl ⟨rfl, rfl⟩
        · rw [k1, if_neg k2]; exact .inr ⟨a, some c, r', rfl, rfl, h3, h4, fun c' hc => by cases hc; exact ⟨k3, k4⟩, by simp only; omega, k5⟩
      · have q' : ¬ (d.toUInt64 = 44) := fun r => q ((u64_eq d 44).1 r)
        rw [if_neg (by simp [g2, q'])]
        simp only [after, if_neg q]
        exact .inr ⟨a, none, d :: r, rfl, rfl, h3, h4, by simp, h6, h5⟩
/-- a head as it is read, and what the spec reads -/
def HeadIs (h : Head) (p : Option Piece) : Prop := (h.ok = 0 ∧ p = none) ∨ ∃ q, p = some q ∧ h.ok = 1 ∧ h.a.toNat = q.before ∧ h.g.toNat = q.gone ∧ h.c.toNat = q.come ∧ h.s = (if q.between then 1 else 0) ∧ q.before ≤ 1099511627776

theorem SpanIs.zero {x i e p a b r} (h : SpanIs x i e p a b r) : (p.n == 0) = false ∧ (p.n == 1) = decide (b = none) ∧ (p.n == 2) = decide (b ≠ none) := by
  rw [h.count]; by_cases q : b = none <;> simp [q]
theorem SpanIs.or {x i e p a b r} (h : SpanIs x i e p a b r) (w : UInt64) : (if p.n == 1 then w else p.b).toNat = b.getD w.toNat ∧ (w.toNat ≤ 1099511627776 → b.getD w.toNat ≤ 1099511627776) := by
  rw [h.zero.2.1]; cases b with
  | none => simp
  | some c => have := h.second c rfl; simp [this.1, this.2]
theorem zero_nat (a : UInt64) : (a == 0) = decide (a.toNat = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
theorem unified_eq {x i e l} (h : Seg x i e l) (h0 : 0 < i.toNat) {rv : UInt64} {bk : Bool} (hr : (rv == 1) = bk) : HeadIs (unifiedHead x i e rv) (unifiedLine bk l) := by
  have none' : HeadIs (noHead 0) none := .inl ⟨rfl, rfl⟩
  rw [unifiedHead, unifiedLine, show text "@@ -" = unpack 8 0x2d204040 by decide, show text " +" = unpack 8 0x2b20 by decide, show text " @@" = unpack 8 0x404020 by decide]
  rcases begins_eq 8 h h0 (s := 0x2d204040) with ⟨r, a1, a2, a3⟩ | ⟨a1, a2⟩
  · rw [a1]; generalize begins 8 x i e 0x2d204040 = j at *
    simp only [zero_nat j, show ¬ j.toNat = 0 by omega, decide_false, Bool.false_eq_true, if_false, Option.bind_some]
    rcases span_eq a2 with ⟨b1, b2⟩ | ⟨a, b, r, b1, B⟩
    · rw [b1]; simp only [b2, beq_self_eq_true, if_true]; exact none'
    · rw [b1]; generalize span x j e = p at *
      simp only [B.zero.1, Bool.false_eq_true, if_false]
      rcases begins_eq 8 B.rest (by have := B.place; omega) (s := 0x2b20) with ⟨r2, c1, c2, c3⟩ | ⟨c1, c2⟩
      · rw [c1]; generalize begins 8 x p.j e 0x2b20 = k at *
        simp only [zero_nat k, show ¬ k.toNat = 0 by omega, decide_false, Bool.false_eq_true, if_false, Option.bind_some]
        rcases span_eq c2 with ⟨d1, d2⟩ | ⟨c, d, r3, d1, D⟩
        · rw [d1]; simp only [d2, beq_self_eq_true, Bool.true_or, if_true]; exact none'
        · rw [d1]; generalize span x k e = q at *
          simp only [D.zero.1, Bool.false_or]
          rcases begins_eq 8 D.rest (by have := D.place; omega) (s := 0x404020) with ⟨r4, e1, e2, e3⟩ | ⟨e1, e2⟩
          · have ne : r3 ≠ [] := by rintro rfl; revert e1; simp [show unpack 8 0x404020 = [32, 64, 64] by decide, after]
            obtain ⟨u, z, rfl⟩ : ∃ u z, r3 = u ++ [z] := ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
            have last := D.rest.snoc.2.1
            rw [e1, zero_nat (begins 8 x q.j e 0x404020), last, List.getLast?_concat]
            simp only [show ¬ (begins 8 x q.j e 0x404020).toNat = 0 by omega, decide_false, Bool.false_or, reduceCtorEq, false_or]
            by_cases z0 : z = 10
            · subst z0
              have o1 := B.or 1; have o2 := D.or 1
              rw [if_neg (by decide), if_neg (show ¬ some (10 : UInt8) ≠ some 10 by simp), hr]
              have la := B.le; have lc := D.le
              have fin : ∀ (A G C : UInt64) (a0 g0 c0 : Nat), A.toNat = a0 → G.toNat = g0 → C.toNat = c0 → a0 ≤ 1099511627776 →
                  HeadIs (if G == 0 then { ok := 1, a := A, g := 0, c := C, s := 0 } else if A == 0 then noHead 0 else { ok := 1, a := A - 1, g := G, c := C, s := 0 })
                    (if g0 = 0 then some ⟨a0, 0, c0, false⟩ else if a0 = 0 then none else some ⟨a0 - 1, g0, c0, false⟩) := by
                intro A G C a0 g0 c0 hA hG hC hl
                rw [zero_nat G, zero_nat A, hA, hG]
                by_cases q1 : g0 = 0
                · simp only [q1, decide_true, if_true]; exact .inr ⟨_, rfl, rfl, hA, rfl, hC, rfl, hl⟩
                · simp only [q1, decide_false, Bool.false_eq_true, if_false]
                  by_cases q2 : a0 = 0
                  · simp only [q2, decide_true, if_true]; exact none'
                  · simp only [q2, decide_false, Bool.false_eq_true, if_false]
                    refine .inr ⟨_, rfl, rfl, ?_, hG, hC, rfl, by simp only; omega⟩
                    show (A - 1).toNat = a0 - 1
                    rw [sub_nat _ _ (by rw [hA]; simp; omega), hA]; rfl
              cases bk
              · simp only [Bool.false_eq_true, if_false]
                exact fin p.a _ _ a (b.getD 1) (d.getD 1) B.first o1.1 o2.1 la
              · simp only [if_true]
                exact fin q.a _ _ c (d.getD 1) (b.getD 1) D.first o2.1 o1.1 lc
            · have z1 : ¬ z.toUInt64 = 10 := fun r => z0 ((u64_eq z 10).1 r)
              rw [if_pos (by simp [z1]), if_pos (by simp [z0])]; exact none'
          · rw [e1, e2]; simp only [beq_self_eq_true, Bool.true_or, if_true, true_or]; exact none'
      · rw [c1]; simp only [c2, beq_self_eq_true, if_true]; exact none'
  · rw [a1]; simp only [a2, beq_self_eq_true, if_true]; exact none'

theorem normal_eq {x i e l} (h : Seg x i e l) {rv : UInt64} {bk : Bool} (hr : (rv == 0) = !bk) : HeadIs (normalHead x i e rv) (normalLine bk l) := by
  have none' : HeadIs (noHead 0) none := .inl ⟨rfl, rfl⟩
  rw [normalHead, normalLine]
  rcases span_eq h with ⟨b1, b2⟩ | ⟨a, b, r, b1, B⟩
  · rw [b1]; simp only [b2, beq_self_eq_true, Bool.true_or, if_true]; exact none'
  rw [b1]; generalize span x i e = p at *
  simp only [B.zero.1, Bool.false_or]
  cases r with
  | nil => rw [if_pos (by simp [B.rest.nil])]; exact none'
  | cons s r =>
    obtain ⟨g1, g2, g3, g4⟩ := B.rest.cons
    rw [if_neg (by simp [g1]), g2]
    simp only
    rcases span_eq g3 with ⟨d1, d2⟩ | ⟨c, d, r3, d1, D⟩
    · rw [d1]; simp only [d2, beq_self_eq_true, Bool.true_or, if_true]; exact none'
    rw [d1]; generalize span x (p.j + 1) e = q at *
    simp only [D.zero.1, Bool.false_or]
    cases r3 with
    | nil => rw [if_pos (by simp [D.rest.nil])]; exact none'
    | cons z r3 =>
      obtain ⟨k1, k2, k3, k4⟩ := D.rest.cons
      by_cases z0 : z = 10
      · subst z0
        rw [if_neg (by simp [k1, k2])]
        have o1 := B.or p.a; have o2 := D.or q.a
        rw [B.first] at o1; rw [D.first] at o2
        have l1 := B.le; have l2 := D.le
        have o1l := o1.2 l1; have o2l := o2.2 l2
        generalize (if (p.n == 1) = true then p.a else p.b) = b' at *
        generalize (if (q.n == 1) = true then q.a else q.b) = d' at *
        have s1 : ∀ k : UInt8, (s.toUInt64 == k.toUInt64) = decide (s = k) := fun k => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq s k
        have cd : decide (d' < q.a) = decide (d.getD c < c) := by rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, lt64, o2.1, D.first]
        have ab : (p.a == 0 || decide (b' < p.a)) = decide (a = 0 ∨ b.getD a < a) := by rw [Bool.eq_iff_iff, zero_nat, B.first]; simp only [Bool.or_eq_true, decide_eq_true_eq, lt64, o1.1, B.first]
        have cn : ¬ d.getD c < c → (d' - q.a + 1).toNat = d.getD c - c + 1 := fun w => by
          have : (d' - q.a).toNat = d.getD c - c := by rw [sub_nat _ _ (by rw [o2.1, D.first]; omega), o2.1, D.first]
          rw [add_nat _ _ (by rw [this]; simp; omega), this]; rfl
        have an : ¬ b.getD a < a → (b' - p.a + 1).toNat = b.getD a - a + 1 := fun w => by
          have : (b' - p.a).toNat = b.getD a - a := by rw [sub_nat _ _ (by rw [o1.1, B.first]; omega), o1.1, B.first]
          rw [add_nat _ _ (by rw [this]; simp; omega), this]; rfl
        have am : ¬ a = 0 → (p.a - 1).toNat = a - 1 := fun w => by rw [sub_nat _ _ (by rw [B.first]; simp; omega), B.first]; rfl
        rw [show (97 : UInt64) = (97 : UInt8).toUInt64 from rfl, show (99 : UInt64) = (99 : UInt8).toUInt64 from rfl, show (100 : UInt64) = (100 : UInt8).toUInt64 from rfl, bne, s1, s1, s1, cd, ab, B.zero.2.2, D.zero.2.2]
        simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        have c0 : (q.a == 0) = decide (c = 0) := by rw [zero_nat, D.first]
        have cm : ¬ c = 0 → (q.a - 1).toNat = c - 1 := fun w => by rw [sub_nat _ _ (by rw [D.first]; simp; omega), D.first]; rfl
        rw [hr]
        by_cases q1 : s = 97
        · simp only [if_pos q1]
          by_cases q2 : b ≠ none ∨ d.getD c < c
          · rw [if_pos q2, if_pos q2]; exact none'
          rw [if_neg q2, if_neg q2]
          cases bk
          · simp only [Bool.not_false, if_true]; exact .inr ⟨_, rfl, rfl, B.first, rfl, cn (fun w => q2 (.inr w)), rfl, l1⟩
          · simp only [Bool.not_true, Bool.false_eq_true, if_false, c0, decide_eq_true_eq]
            by_cases q3 : c = 0
            · rw [if_pos q3, if_pos q3]; exact none'
            · rw [if_neg q3, if_neg q3]; exact .inr ⟨_, rfl, rfl, cm q3, cn (fun w => q2 (.inr w)), rfl, rfl, by simp only; omega⟩
        simp only [if_neg q1]
        by_cases q2 : a = 0 ∨ b.getD a < a
        · rw [if_pos q2, if_pos q2]; exact none'
        rw [if_neg q2, if_neg q2]
        by_cases q3 : s = 100
        · simp only [if_pos q3]
          by_cases q4 : d ≠ none
          · rw [if_pos q4, if_pos q4]; exact none'
          rw [if_neg q4, if_neg q4]
          cases bk
          · simp only [Bool.not_false, if_true]; exact .inr ⟨_, rfl, rfl, am (fun w => q2 (.inl w)), an (fun w => q2 (.inr w)), rfl, rfl, by simp only; omega⟩
          · simp only [Bool.not_true, Bool.false_eq_true, if_false]; exact .inr ⟨_, rfl, rfl, D.first, rfl, an (fun w => q2 (.inr w)), rfl, l2⟩
        simp only [if_neg q3]
        by_cases q4 : ¬ s = 99 ∨ d.getD c < c
        · rw [if_pos q4, if_pos q4]; exact none'
        rw [if_neg q4, if_neg q4]
        cases bk
        · simp only [Bool.not_false, if_true]; exact .inr ⟨_, rfl, rfl, am (fun w => q2 (.inl w)), an (fun w => q2 (.inr w)), cn (fun w => q4 (.inr w)), rfl, by simp only; omega⟩
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, c0, decide_eq_true_eq]
          by_cases q5 : c = 0
          · rw [if_pos q5, if_pos q5]; exact none'
          · rw [if_neg q5, if_neg q5]; exact .inr ⟨_, rfl, rfl, cm q5, cn (fun w => q4 (.inr w)), an (fun w => q2 (.inr w)), rfl, by simp only; omega⟩
      · have z1 : ¬ z.toUInt64 = 10 := fun r => z0 ((u64_eq z 10).1 r)
        rw [if_pos (by simp [k2, z1])]
        split
        · next w => simp at w; exact absurd w.2.2.1 z0
        · exact none'
theorem head_eq {x i e l} (h : Seg x i e l) (h0 : 0 < i.toNat) (u : Bool) {k : UInt64} (hk : (k == 1) = u) {rv : UInt64} {bk : Bool} (hr : (rv == 1) = bk) (hr0 : (rv == 0) = !bk) : HeadIs (head x k i e rv) (pieceLine u bk l) := by
  rw [head, pieceLine, hk]; cases u
  · exact normal_eq h hr0
  · exact unified_eq h h0 hr
/-! ## The run -/
theorem row_eq {x p e P} (h : Seg x p e P) (hP : P ≠ []) (h0 : 0 < p.toNat) :
    ∃ l P', Seg x p (row x p e).z l ∧ Seg x (row x p e).j e P' ∧ joined (cuts P) = l :: joined (cuts P') ∧ l.length + P'.length ≤ P.length ∧ P'.length < P.length ∧ p.toNat < (row x p e).j.toNat := by
  obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := line_cut h hP
  have hc := List.length_pos_iff.2 h5
  have hl := congrArg List.length h4; simp only [List.length_append] at hl
  have hle := h1.le
  rw [row, h3]
  generalize nextLine (lineEnd (len' x) x p e) e = q at *
  cases d with
  | nil => rw [if_neg (by simp [h2.nil])]; exact ⟨c, [], h1, h2, rfl, by simp at hl ⊢; omega, by simp at hl ⊢; omega, by simp only; omega⟩
  | cons a d =>
    obtain ⟨g1, g2, g3, g4⟩ := h2.cons
    obtain ⟨m, d', k1, k2, k3, k4, k5⟩ := line_cut h2 (by simp)
    have mh : m.head? = some a := by cases m with | nil => exact absurd rfl k5 | cons b m => simp at k4; simp [k4.1]
    rw [k3, joined, mh, g2]
    by_cases z : a = 92
    · subst z
      rw [if_pos (show (decide (q < e) && (92 : UInt8).toUInt64 == 92) = true by simp [g1]), if_pos rfl]
      obtain ⟨u, z, rfl⟩ : ∃ u z, c = u ++ [z] := ⟨_, _, (List.dropLast_concat_getLast h5).symm⟩
      have hk := congrArg List.length k4; simp only [List.length_append, List.length_cons] at hk
      have := k1.le; have := List.length_pos_iff.2 k5
      exact ⟨u, d', h1.snoc.2.2, k2, by simp, by simp at hl ⊢; omega, by simp at hl ⊢; omega, by simp only; omega⟩
    · have z1 : ¬ a.toUInt64 = 92 := fun r => z ((u64_eq a 92).1 r)
      rw [if_neg (show ¬ (decide (q < e) && a.toUInt64 == 92) = true by simp [z1]), if_neg (by simpa using z), ← k3]
      exact ⟨c, a :: d, h1, h2, rfl, by omega, by omega, by simp only; omega⟩
theorem after_len (t : List UInt8) : ∀ l r, after t l = some r → r.length ≤ l.length := by
  induction t with
  | nil => intro l r h; cases h; exact Nat.le_refl _
  | cons c t ih => intro l r h; cases l with
    | nil => cases h
    | cons d l => rw [after] at h; split at h; have := ih l r h; simp; omega; cases h
theorem sign_eq {x i e l} (h : Seg x i e l) (h0 : 0 < i.toNat) (u : Bool) {k : UInt64} (hk : (k == 1) = u) {rv : UInt64} {bk : Bool} (hr : (rv == 1) = bk) :
    (signed u bk l = none ∧ ((sign x k i e rv).r = 0 ∨ (sign x k i e rv).t ≠ 43 ∧ (sign x k i e rv).t ≠ 45 ∧ (sign x k i e rv).t ≠ 32)) ∨
      ∃ c b, signed u bk l = some (c, b) ∧ (sign x k i e rv).t = c.toUInt64 ∧ (sign x k i e rv).r ≠ 0 ∧ Seg x (sign x k i e rv).r e b ∧ (c = 32 ∨ c = 43 ∨ c = 45) ∧ b.length ≤ l.length := by
  have nz : ∀ j : UInt64, 0 < j.toNat → j ≠ 0 := fun j h q => by subst q; simp at h
  have fl : ∀ c : UInt8, flipped c.toUInt64 rv = (turned bk c).toUInt64 := fun c => by
    have e : ∀ v : UInt8, (c.toUInt64 == v.toUInt64) = decide (c = v) := fun v => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq c v
    rw [flipped, turned, hr, show (43 : UInt64) = (43 : UInt8).toUInt64 from rfl, show (45 : UInt64) = (45 : UInt8).toUInt64 from rfl, e, e]
    cases bk <;> by_cases a : c = 43 <;> by_cases b : c = 45 <;> simp [a, b]
  have tm : ∀ c : UInt8, c = 32 ∨ c = 43 ∨ c = 45 → turned bk c = 32 ∨ turned bk c = 43 ∨ turned bk c = 45 := by
    rintro c (rfl | rfl | rfl) <;> cases bk <;> decide
  rw [sign, signed.eq_def, hk]
  cases u with
  | true =>
    simp only [if_true]
    cases l with
    | nil => rw [if_neg h.nil]; exact .inl ⟨rfl, .inl rfl⟩
    | cons c l =>
      obtain ⟨g1, g2, g3, g4⟩ := h.cons
      rw [if_pos g1]
      simp only
      by_cases q : c = 32 ∨ c = 43 ∨ c = 45
      · rw [if_pos q]; exact .inr ⟨turned bk c, l, rfl, by rw [g2]; exact fl c, nz _ (by omega), g3, tm c q, by simp⟩
      · have same : turned bk c = c := by
          rw [turned, if_neg (fun h => q (.inr (.inl h.2))), if_neg (fun h => q (.inr (.inr h.2)))]
        rw [if_neg q, g2, fl, same]
        refine .inl ⟨rfl, .inr ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩⟩
        · exact q (.inr (.inl ((u64_eq c 43).1 r)))
        · exact q (.inr (.inr ((u64_eq c 45).1 r)))
        · exact q (.inl ((u64_eq c 32).1 r))
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [show text "< " = unpack 8 0x203c by decide, show text "> " = unpack 8 0x203e by decide]
    rcases begins_eq 8 h h0 (s := 0x203c) with ⟨r, a1, a2, a3⟩ | ⟨a1, a2⟩
    · rw [a1, if_pos (by simpa using nz _ a3)]; exact .inr ⟨turned bk 45, r, rfl, fl 45, nz _ a3, a2, tm 45 (.inr (.inr rfl)), after_len _ _ _ a1⟩
    · rw [a1, a2]
      rcases begins_eq 8 h h0 (s := 0x203e) with ⟨r, b1, b2, b3⟩ | ⟨b1, b2⟩
      · rw [b1]; exact .inr ⟨turned bk 43, r, rfl, fl 43, nz _ b3, b2, tm 43 (.inr (.inl rfl)), after_len _ _ _ b1⟩
      · rw [b1]; exact .inl ⟨rfl, .inl b2⟩
theorem pass_eq (n : Nat) : ∀ {x : List UInt8} {f d k : UInt64} {F : List UInt8}, Seg x f d F → 0 < f.toNat → F.length < n →
    ((cuts F).length < k.toNat ∧ pass n x f d k = 0) ∨ (k.toNat ≤ (cuts F).length ∧ 0 < (pass n x f d k).toNat ∧ Seg x f (pass n x f d k) ((cuts F).take k.toNat).flatten ∧ ∃ F', Seg x (pass n x f d k) d F' ∧ cuts F' = (cuts F).drop k.toNat ∧ F'.length ≤ F.length) := by
  induction n with
  | zero => intro x f d k F _ _ h; omega
  | succ n ih =>
    intro x f d k F h h0 hn
    rw [pass]
    by_cases z : k.toNat = 0
    · rw [if_pos (by simpa [zero_nat] using z), z]
      obtain ⟨u, u1, u2⟩ := (h.of_eq (show F = [] ++ F from rfl)).append
      cases u1.nil_eq
      exact .inr ⟨Nat.zero_le _, h0, by simpa using u1, F, h, rfl, Nat.le_refl _⟩
    · rw [if_neg (by simpa [zero_nat] using z)]
      by_cases e : F = []
      · subst e; rw [if_neg (by simp [h.nil])]; exact .inl ⟨by simp [cuts]; omega, rfl⟩
      · obtain ⟨c, d', h1, h2, h3, h4, h5⟩ := line_cut h e
        rw [if_pos (h.pos e)]
        have hl := congrArg List.length h4; simp only [List.length_append] at hl
        have := List.length_pos_iff.2 h5
        have hle := h1.le
        have k1 : (k - 1).toNat = k.toNat - 1 := by rw [sub_nat _ _ (by simp; omega)]; rfl
        rcases ih (k := k - 1) h2 (by omega) (by omega) with ⟨a1, a2⟩ | ⟨a1, a2, a3, F', a4, a5, a6⟩
        · exact .inl ⟨by rw [h3, List.length_cons]; omega, a2⟩
        · obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero z
          rw [k1, hw, Nat.succ_eq_add_one, Nat.add_sub_cancel] at a1 a3 a5
          refine .inr ⟨by rw [h3, List.length_cons]; omega, a2, ?_, F', a4, by rw [a5, h3, hw]; rfl, by omega⟩
          rw [h3, hw, Nat.succ_eq_add_one, List.take_succ_cons, List.flatten_cons]; exact h1.join a3
theorem isOpen_eq (x o : List UInt8) (h : o.length < 2 ^ 32) : (isOpen x o == 1) = decide (Open o) := by
  have s := Seg.all o h
  rw [isOpen, zero_nat, len_nat o (by omega)]
  by_cases z : o = []
  · subst z; simp [Open]
  · obtain ⟨u, b, rfl⟩ : ∃ u z, o = u ++ [z] := ⟨_, _, (List.dropLast_concat_getLast z).symm⟩
    rw [s.snoc.2.1]
    by_cases q : b = 10
    · subst q; simp [Open]
    · have q1 : ¬ b.toUInt64 = 10 := fun r => q ((u64_eq b 10).1 r)
      simp [Open, q, q1]
theorem eq_end {x p e P} (h : Seg x p e P) : (p == e) = decide (P = []) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact h.empty_iff

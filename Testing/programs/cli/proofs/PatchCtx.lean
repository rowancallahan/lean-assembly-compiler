-- uses: PatchRun
/-! ## The context form -/
theorem row_pre {x p e P} (h : Seg x p e P) (hP : P ≠ []) (h0 : 0 < p.toNat) : ∃ l P' t, Seg x p (row x p e).z l ∧ Seg x (row x p e).j e P' ∧ joined (cuts P) = l :: joined (cuts P') ∧
    l.length + P'.length ≤ P.length ∧ P'.length < P.length ∧ p.toNat < (row x p e).j.toNat ∧ P = l ++ t ∧ (t = [] ∨ t.head? = some 10 ∨ l.getLast? = some 10) := by
  obtain ⟨l, P', r1, r2, r3, r0, r4, r5⟩ := row_eq h hP h0
  have hz := r1.2.2.1
  obtain ⟨t, t1, t2⟩ : ∃ t, P = l ++ t ∧ (t = [] ∨ t.head? = some 10 ∨ l.getLast? = some 10) := by
    obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := line_cut h hP
    have hq : nextLine (lineEnd (len' x) x p e) e = (row x p e).j ∨ True := .inr trivial
    have ends : d ≠ [] → c.getLast? = some 10 := by
      intro dn
      obtain ⟨a, d', k1, k2, k3, k4, k5, k6⟩ := line_step h hP
      have ed : d' = d := k5.unique h2
      rcases k6 with ⟨_, e0⟩ | k6
      · exact absurd (ed.symm.trans e0) dn
      · have : c = a ++ [10] := by
          have e2 := k6; rw [h4, ed, show a ++ 10 :: d = (a ++ [10]) ++ d by simp] at e2; exact List.append_cancel_right e2
        rw [this]; simp
    have : l = c ∨ ∃ u, c = u ++ [10] ∧ l = u := by
      have rz : (row x p e).z = nextLine (lineEnd (len' x) x p e) e ∨ ((row x p e).z = nextLine (lineEnd (len' x) x p e) e - 1 ∧ d ≠ []) := by
        rw [row]
        generalize nextLine (lineEnd (len' x) x p e) e = q at *
        by_cases cd : (decide (q < e) && rd x q == 92) = true
        · rw [if_pos cd]
          refine .inr ⟨rfl, fun dn => ?_⟩
          subst dn; rw [h2.nil_eq] at cd; simp at cd
        · rw [if_neg cd]; exact .inl rfl
      rcases rz with rz | ⟨rz, dn⟩
      · rw [rz] at r1; exact .inl (r1.unique h1)
      · obtain ⟨u, z, rfl⟩ : ∃ u z, c = u ++ [z] := ⟨_, _, (List.dropLast_concat_getLast h5).symm⟩
        have e10 : z = 10 := by have := ends dn; rw [List.getLast?_concat] at this; exact Option.some.inj this
        subst e10
        refine .inr ⟨u, rfl, ?_⟩
        rw [rz] at r1
        have := h1.snoc.2.2
        exact r1.unique this
    rcases this with rfl | ⟨u, cu, rfl⟩
    · by_cases dn : d = []
      · exact ⟨[], by rw [h4, dn], .inl rfl⟩
      · exact ⟨d, h4, .inr (.inr (ends dn))⟩
    · exact ⟨10 :: d, by rw [h4, cu]; simp, .inr (.inl rfl)⟩
  exact ⟨l, P', t, r1, r2, r3, r0, r4, r5, t1, t2⟩
theorem mark_eq {x p e P} (h : Seg x p e P) (h0 : 0 < p.toNat) (hP : P ≠ []) (w : UInt8) (hw : w = 43 ∨ w = 45) : ∃ l P', Seg x p (row x p e).z l ∧ Seg x (row x p e).j e P' ∧
    joined (cuts P) = l :: joined (cuts P') ∧ l.length + P'.length ≤ P.length ∧ P'.length < P.length ∧ p.toNat < (row x p e).j.toNat ∧
    ((marked w l = none ∧ mark x p e w.toUInt64 = 0) ∨ ∃ s t, marked w l = some (s, t) ∧ mark x p e w.toUInt64 = s.toUInt64 ∧ s.toUInt64 ≠ 0 ∧ Seg x (p + 2) (row x p e).z t ∧ t.length + 2 ≤ l.length ∧ (p + 2).toNat = p.toNat + 2) := by
  obtain ⟨l, P', t, r1, r2, r3, r0, r4, r5, r6, r7⟩ := row_pre h hP h0
  refine ⟨l, P', r1, r2, r3, r0, r4, r5, ?_⟩
  have u : ∀ a b : UInt8, (a.toUInt64 == b.toUInt64) = decide (a = b) := fun a b => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq a b
  have n10 : ∀ a : UInt8, a = 10 → (a.toUInt64 == 32 || a.toUInt64 == w.toUInt64 || a.toUInt64 == 33) = false := by
    rintro a rfl; rcases hw with rfl | rfl <;> decide
  cases P with
  | nil => exact absurd rfl hP
  | cons a P =>
    obtain ⟨g1, g2, g3, g4⟩ := h.cons
    have two : ∀ b Q, P = b :: Q → (decide (p + 1 < e) = true ∧ rd x (p + 1) = b.toUInt64 ∧ Seg x (p + 2) e Q ∧ (p + 2).toNat = p.toNat + 2) := by
      rintro b Q rfl
      obtain ⟨k1, k2, k3, k4⟩ := g3.cons
      have e2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
      rw [e2] at k3 k4
      exact ⟨by simpa using k1, k2, k3, by omega⟩
    have zero : ∀ w' : UInt64, (rd x (p + 1) == 32) = false ∨ decide (p + 1 < e) = false ∨ (rd x p == 32 || rd x p == w' || rd x p == 33) = false → mark x p e w' = 0 := by
      intro w' q
      unfold mark
      rcases q with q | q | q <;> simp [q]
    rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩
    · refine .inl ⟨rfl, zero _ (.inr (.inr ?_))⟩
      have a10 : a = 10 := by
        rcases r7 with rfl | r7 | r7
        · simp at r6
        · rw [List.nil_append] at r6; subst r6; simpa using r7
        · simp at r7
      rw [g2]; exact n10 a a10
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at r6
      obtain ⟨rfl, r6⟩ := r6
      refine .inl ⟨rfl, ?_⟩
      cases P with
      | nil =>
        refine zero _ (.inr (.inl ?_))
        have := g3.nil_eq; rw [this]; simp
      | cons b Q =>
        obtain ⟨k1, k2, k3, k4⟩ := two b Q rfl
        rcases r7 with r7 | r7 | r7
        · rw [r7] at r6; cases r6
        · rw [← r6] at r7
          have b10 : b = 10 := by simpa using r7
          exact zero _ (.inl (by rw [k2, b10]; rfl))
        · have a10 : a = 10 := by simpa using r7
          exact zero _ (.inr (.inr (by rw [g2]; exact n10 a a10)))
    · simp only [List.cons_append, List.cons.injEq] at r6
      obtain ⟨rfl, r6⟩ := r6
      obtain ⟨k1, k2, k3, k4⟩ := two d (l ++ t) r6
      have v : mark x p e w.toUInt64 = if d = 32 ∧ (a = 32 ∨ a = w ∨ a = 33) then a.toUInt64 else 0 := by
        unfold mark
        rw [k1, k2, g2, Bool.true_and, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, show (33 : UInt64) = (33 : UInt8).toUInt64 from rfl, u, u, u, u]
        by_cases q1 : d = 32 <;> by_cases q2 : a = 32 <;> by_cases q3 : a = w <;> by_cases q4 : a = 33 <;> simp [q1, q2, q3, q4]
      rw [v, marked]
      by_cases q : d = 32 ∧ (a = 32 ∨ a = w ∨ a = 33)
      · rw [if_pos q, if_pos q]
        have nz : a.toUInt64 ≠ 0 := fun r => by
          have a0 : a = 0 := (u64_eq a 0).1 r
          subst a0; rcases q.2 with h | h | h
          · exact absurd h (by decide)
          · rcases hw with rfl | rfl <;> exact absurd h (by decide)
          · exact absurd h (by decide)
        have seg : Seg x (p + 2) (row x p e).z l := by
          have zz := r1.2.2.1; simp only [List.length_cons] at zz
          obtain ⟨y, y1, y2⟩ := (k3.of_eq (show l ++ t = l ++ t from rfl)).append
          have : y = (row x p e).z := UInt64.toNat_inj.1 (by have := y1.2.2.1; omega)
          rwa [this] at y1
        exact .inr ⟨a, l, rfl, rfl, nz, seg, by simp, k4⟩
      · rw [if_neg q, if_neg q]; exact .inl ⟨rfl, rfl⟩
/-! ### A block -/
/-- from `p` the marked lines `B` follow one another, up to `j` -/
def Chain (x : List UInt8) (e : UInt64) (w : UInt8) : UInt64 → List (UInt8 × Line) → UInt64 → Prop
  | p, [], j => p = j ∧ mark x p e w.toUInt64 = 0
  | p, b :: B, j => mark x p e w.toUInt64 = b.1.toUInt64 ∧ b.1.toUInt64 ≠ 0 ∧ Seg x (p + 2) (row x p e).z b.2 ∧ p.toNat < (row x p e).j.toNat ∧ Chain x e w (row x p e).j B j
theorem Chain.le {x e w B} : ∀ {p j}, Chain x e w p B j → p.toNat ≤ j.toNat := by
  induction B with
  | nil => intro p j h; rw [h.1]; exact Nat.le_refl _
  | cons b B ih => intro p j h; have := ih h.2.2.2.2; have := h.2.2.2.1; omega
def cSize (B : List (UInt8 × Line)) : Nat := (B.map fun b => b.2.length + 2).sum
theorem cSize_cons (b : UInt8 × Line) (B) : cSize (b :: B) = b.2.length + 2 + cSize B := by simp [cSize]
theorem body_eq (w : UInt8) (hw : w = 43 ∨ w = 45) (fuel : Nat) : ∀ {x : List UInt8} {i e n k z : UInt64} {P : List UInt8}, Seg x i e P → 0 < i.toNat → P.length < fuel → n.toNat + P.length < 2 ^ 40 → k.toNat ≤ n.toNat →
    ∃ B R j, B = (cBlock w (joined (cuts P))).1 ∧ joined (cuts R) = (cBlock w (joined (cuts P))).2 ∧ Seg x j e R ∧ 0 < j.toNat ∧ Chain x e w i B j ∧ cSize B + R.length ≤ P.length ∧ B.length ≤ cSize B ∧
      (body fuel x i e w.toUInt64 n k z).j = j ∧ (body fuel x i e w.toUInt64 n k z).n.toNat = n.toNat + B.length ∧ (body fuel x i e w.toUInt64 n k z).k.toNat = k.toNat + staying B ∧
      ((body fuel x i e w.toUInt64 n k z).w == 1) = (z == 1 || changed B) := by
  induction fuel with
  | zero => intro x i e n k z P _ _ h; omega
  | succ fuel ih =>
    intro x i e n k z P h h0 hf hn hk
    rw [body]
    by_cases hP : P = []
    · subst hP
      have m0 : mark x i e w.toUInt64 = 0 := by
        have := h.nil; unfold mark
        have q : ¬ i + 1 < e := by
          have ie := h.nil_eq; rw [lt64]; have := h.2.2.2; have := h.1
          have : (i + 1).toNat = i.toNat + 1 := by
            have := h.2.2.1; have := h.2.2.2; have := h.1
            rw [add_nat _ _ (by simp; omega)]; rfl
          rw [← ie]; omega
        simp [q]
      simp only [m0, beq_self_eq_true, if_true]
      exact ⟨[], [], i, rfl, rfl, h, h0, ⟨rfl, m0⟩, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, by simp [changed]⟩
    obtain ⟨l, P', r1, r2, r3, r0, r4, r5, m⟩ := mark_eq h h0 hP w hw
    rcases m with ⟨m1, m2⟩ | ⟨s, t, m1, m2, m3, m4, m5, _⟩
    · have eb : cBlock w (joined (cuts P)) = ([], joined (cuts P)) := by rw [r3, cBlock, m1]
      simp only [m2, beq_self_eq_true, if_true]
      exact ⟨[], P, i, by rw [eb], by rw [eb], h, h0, ⟨rfl, m2⟩, by simp [cSize], Nat.le_refl _, rfl, rfl, rfl, by simp [changed]⟩
    have eb : cBlock w (joined (cuts P)) = ((s, t) :: (cBlock w (joined (cuts P'))).1, (cBlock w (joined (cuts P'))).2) := by rw [r3, cBlock, m1]
    have c0 : (mark x i e w.toUInt64 == 0) = false := by rw [m2]; simpa using m3
    simp only [c0, Bool.false_eq_true, if_false]
    have n1 : (n + 1).toNat = n.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have k1 : ((if mark x i e w.toUInt64 == 32 then k + 1 else k) : UInt64).toNat = k.toNat + (if s = 32 then 1 else 0) := by
      have u : (s.toUInt64 == 32) = decide (s = 32) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq s 32
      rw [m2, u]
      by_cases q : s = 32
      · simp only [q, decide_true, if_true]; rw [add_nat _ _ (by simp; omega)]; rfl
      · simp [q]
    have hP' : P'.length < fuel := by omega
    obtain ⟨B, R, j, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := ih (n := n + 1) (k := if mark x i e w.toUInt64 == 32 then k + 1 else k) (z := if mark x i e w.toUInt64 == 33 then 1 else z) (P := P') r2 (by omega) hP' (by omega) (by rw [k1, n1]; split <;> omega)
    have sz : cSize ((s, t) :: B) + R.length ≤ P.length := by rw [cSize_cons]; simp only; omega
    refine ⟨(s, t) :: B, R, j, by rw [eb, b1], by rw [eb, b2], b3, b4, ⟨m2, m3, m4, r5, b5⟩, sz, by rw [cSize_cons, List.length_cons]; omega, b8, by rw [b9, n1, List.length_cons]; omega, ?_, ?_⟩
    · rw [b10, k1]; unfold staying; rw [List.filter_cons]
      by_cases q : s = 32 <;> simp [q] <;> omega
    · rw [b11]
      have u : (s.toUInt64 == 33) = decide (s = 33) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq s 33
      rw [m2, u]; unfold changed; rw [List.any_cons]
      by_cases q : s = 33 <;> simp [q]
/-! ### The head of a piece -/
theorem range_eq {x i e l front behind b t} (h : Seg x i e l) (h0 : 0 < i.toNat) (hb : front = unpack 8 b) (ht : behind = unpack 8 t ++ [10]) :
    (rangeLine front behind l = none ∧ (range x i e b t).ok = 0) ∨ ∃ a n two, rangeLine front behind l = some (a, n, two) ∧ (range x i e b t).ok = 1 ∧ (range x i e b t).a.toNat = a ∧ (range x i e b t).n.toNat = n ∧ ((range x i e b t).two == 1) = two ∧ a ≤ 1099511627776 ∧ n ≤ 1099511627777 := by
  have after_app : ∀ (u v r : List UInt8), after (u ++ v) r = (after u r).bind (after v) := by
    intro u v
    induction u with
    | nil => intro r; rfl
    | cons c u ih => intro r; cases r with
      | nil => rfl
      | cons d r => rw [List.cons_append, after, after]; split; exact ih r; rfl
  rw [range, rangeLine, hb, ht]
  rcases begins_eq 8 h h0 (s := b) with ⟨r, a1, a2, a3⟩ | ⟨a1, a2⟩
  · rw [a1]; generalize begins 8 x i e b = j at *
    simp only [zero_nat j, show ¬ j.toNat = 0 by omega, decide_false, Bool.false_eq_true, if_false, Option.bind_some]
    rcases span_eq a2 with ⟨b1, b2⟩ | ⟨a, c, r', b1, B⟩
    · rw [b1]; simp only [b2, beq_self_eq_true, if_true]; exact .inl ⟨trivial, rfl⟩
    rw [b1]; generalize span x j e = p at *
    simp only [B.zero.1, Bool.false_eq_true, if_false, after_app]
    have fin : ∀ (R : Option (Nat × Nat × Bool)) (H : Range), (R = none ∧ H.ok = 0) ∨ (∃ a n two, R = some (a, n, two) ∧ H.ok = 1 ∧ H.a.toNat = a ∧ H.n.toNat = n ∧ (H.two == 1) = two ∧ a ≤ 1099511627776 ∧ n ≤ 1099511627777) →
        (R = none ∧ H.ok = 0) ∨ ∃ a n two, R = some (a, n, two) ∧ H.ok = 1 ∧ H.a.toNat = a ∧ H.n.toNat = n ∧ (H.two == 1) = two ∧ a ≤ 1099511627776 ∧ n ≤ 1099511627777 := fun _ _ h => h
    rcases begins_eq 8 B.rest (by have := B.place; omega) (s := t) with ⟨r2, c1, c2, c3⟩ | ⟨c1, c2⟩
    · rw [c1]; generalize begins 8 x p.j e t = k at *
      simp only [Option.bind_some]
      have k0 : (k == 0) = false := by rw [zero_nat]; exact decide_eq_false (by omega)
      cases r2 with
      | nil =>
        have c3 : (k == 0 || !decide (k < e) || rd x k != 10) = true := by simp [c2.nil]
        simp only [c3, if_true, show after [10] ([] : List UInt8) = none from rfl]
        exact .inl ⟨by trivial, rfl⟩
      | cons d r2 =>
        obtain ⟨g1, g2, g3, g4⟩ := c2.cons
        by_cases d10 : d = 10
        · subst d10
          have c3 : (k == 0 || !decide (k < e) || rd x k != 10) = false := by simp [k0, g1, g2]
          simp only [c3, Bool.false_eq_true, if_false, show after [10] (10 :: r2) = some r2 from rfl, reduceCtorEq]
          have cnt := B.zero.2.1
          cases c with
          | none =>
            simp only [cnt, decide_true, if_true]
            exact .inr ⟨a, 1, false, rfl, trivial, B.first, rfl, rfl, B.le, by omega⟩
          | some c =>
            obtain ⟨s1, s2⟩ := B.second c rfl
            simp only [cnt, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
            have lt : (p.b < p.a) = (c < a) := by rw [lt64, s1, B.first]
            simp only [lt]
            by_cases q : c < a
            · rw [if_pos q, if_pos q]; exact .inl ⟨by trivial, rfl⟩
            rw [if_neg q, if_neg q]
            have su : (p.b - p.a).toNat = c - a := by rw [sub_nat _ _ (by rw [s1, B.first]; omega), s1, B.first]
            refine .inr ⟨a, c - a + 1, true, rfl, rfl, B.first, ?_, rfl, B.le, by omega⟩
            show (p.b - p.a + 1).toNat = c - a + 1
            rw [add_nat _ _ (by rw [su]; simp; omega), su]; rfl
        · have q : ¬ d.toUInt64 = 10 := fun r => d10 ((u64_eq d 10).1 r)
          have c3 : (k == 0 || !decide (k < e) || rd x k != 10) = true := by simp [g2, q]
          simp only [c3, if_true, show after [10] (d :: r2) = none by rw [after, if_neg d10]]
          exact .inl ⟨by trivial, rfl⟩
    · rw [c1, c2]; exact .inl ⟨by trivial, rfl⟩
  · rw [a1, a2]; exact .inl ⟨by trivial, rfl⟩
theorem stars_eq {x i e l} (h : Seg x i e l) (h0 : 0 < i.toNat) : (stars x i e != 0) = isStars l := by
  have after_app : ∀ (u v r : List UInt8), after (u ++ v) r = (after u r).bind (after v) := by
    intro u v
    induction u with
    | nil => intro r; rfl
    | cons c u ih => intro r; cases r with
      | nil => rfl
      | cons d r => rw [List.cons_append, after, after]; split; exact ih r; rfl
  rw [stars, isStars, show text "***************" = unpack 8 0x2a2a2a2a2a2a2a2a ++ unpack 8 0x2a2a2a2a2a2a2a by decide, after_app]
  rcases begins_eq 8 h h0 (s := 0x2a2a2a2a2a2a2a2a) with ⟨r, a1, a2, a3⟩ | ⟨a1, a2⟩
  · rw [a1]; generalize begins 8 x i e 0x2a2a2a2a2a2a2a2a = j at *
    have j0 : (j == 0) = false := by rw [zero_nat]; exact decide_eq_false (by omega)
    rw [j0]; simp only [Bool.false_eq_true, if_false, Option.bind_some]
    rcases begins_eq 8 a2 a3 (s := 0x2a2a2a2a2a2a2a) with ⟨r2, c1, c2, c3⟩ | ⟨c1, c2⟩
    · rw [c1, bne, zero_nat, decide_eq_false (by omega)]; rfl
    · rw [c1, c2]; rfl
  · rw [a1, a2]; rfl
theorem row_any {x p e P} (h : Seg x p e P) (h0 : 0 < p.toNat) : ∃ l P', Seg x p (row x p e).z l ∧ Seg x (row x p e).j e P' ∧ 0 < (row x p e).j.toNat ∧ P'.length ≤ P.length ∧
    ((P = [] ∧ l = [] ∧ P' = []) ∨ (P ≠ [] ∧ joined (cuts P) = l :: joined (cuts P') ∧ l.length + P'.length ≤ P.length ∧ P'.length < P.length)) := by
  by_cases hP : P = []
  · subst hP
    have pe := h.nil_eq; subst pe
    have o := line_cut (x := x) (i := p) (e := p) (l := []) h
    have q : row x p p = { z := p, j := p } := by
      have le : lineEnd (len' x) x p p = p := by cases len' x with | zero => rfl | succ n => rw [lineEnd, if_neg (by simp [h.nil])]
      have nl : nextLine p p = p := by rw [nextLine, if_neg (by rw [lt64]; omega)]
      rw [row, le, nl, if_neg (by simp [h.nil])]
    rw [q]
    exact ⟨[], [], h, h, h0, Nat.le_refl _, .inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨l, P', t, a1, a2, a3, a4, a5, a6, _⟩ := row_pre h hP h0
    exact ⟨l, P', a1, a2, by omega, by omega, .inr ⟨hP, a3, a4, a5⟩⟩
theorem fits_eq (r : Range) (k : UInt64) (two : Bool) (n : Nat) (ht : (r.two == 1) = two) (hn : r.n.toNat = n) : (fits r k == 0) = decide (¬ Fit two n k.toNat) := by
  have e : (k == r.n) = decide (k.toNat = n) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hn]
  have l : (k ≤ 1) = (k.toNat ≤ 1) := by rw [UInt64.le_iff_toNat_le]; rfl
  rw [fits, ht, e]; unfold Fit
  simp only [l, decide_eq_true_eq]
  cases two
  · simp only [Bool.false_eq_true, if_false]; by_cases q : k.toNat ≤ 1 <;> simp [q]
  · simp only [if_true]; by_cases q : k.toNat = n <;> simp [q]
/-- a piece as it is read, and what the spec reads; `R`: the bytes from its first line on -/
def PieceIs (x : List UInt8) (e : UInt64) (bk : Bool) (h : Hunk) (R : List UInt8) (r : Option (CPiece × List Line)) : Prop :=
  (h.ok = 0 ∧ r = none) ∨ ∃ pc R' ja jb, r = some (pc, joined (cuts R')) ∧ h.ok = 1 ∧ h.a.toNat = pc.before ∧ h.g.toNat = pc.gone ∧ h.c.toNat = pc.come ∧
    0 < h.p.toNat ∧ 0 < h.q.toNat ∧ Chain x e (if bk then 43 else 45) h.p pc.own ja ∧ Chain x e (if bk then 45 else 43) h.q pc.other jb ∧
    Seg x (if ja < jb then jb else ja) e R' ∧ cSize pc.own + cSize pc.other + R'.length < R.length ∧ pc.own.length ≤ cSize pc.own ∧ pc.other.length ≤ cSize pc.other ∧ pc.before ≤ 1099511627778 ∧ pc.own.length ≤ pc.gone ∧ pc.other.length ≤ pc.come
theorem chain_sign {x e w p B j} (h : Chain x e w p B j) : mark x p e w.toUInt64 = (cSign B).toUInt64 := by
  cases B with
  | nil => exact h.2
  | cons b B => exact h.1
theorem paired_eq {x : List UInt8} {e : UInt64} (n : Nat) : ∀ (i j a b ji jj : UInt64) (P Q : List (UInt8 × Line)) (fa fb : Bool), Chain x e 45 i P ji → Chain x e 43 j Q jj → x.length < 2 ^ 32 →
    (∀ p ∈ P, True) → a = (if fa then 1 else 0) → b = (if fb then 1 else 0) → P.length + Q.length < n → paired n x i j e a b = if shape P fa = shape Q fb then 1 else 0 := by
  induction n with
  | zero => intro i j a b ji jj P Q fa fb _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro i j a b ji jj P Q fa fb cp cq xl _ ha hb hn
    have u : ∀ v w : UInt8, (v.toUInt64 == w.toUInt64) = decide (v = w) := fun v w => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq v w
    have e0 : ∀ v : UInt8, (v.toUInt64 == 0) = decide (v = 0) := fun v => u v 0
    have e32 : ∀ v : UInt8, (v.toUInt64 == 32) = decide (v = 32) := fun v => u v 32
    have e33 : ∀ v : UInt8, (v.toUInt64 == 33) = decide (v = 33) := fun v => u v 33
    have sg : ∀ {w p B k}, Chain x e w p B k → mark x p e w.toUInt64 = (cSign B).toUInt64 ∧ (cSign B = 0 ↔ B = []) := by
      intro w p B k h
      refine ⟨chain_sign h, ?_⟩
      cases B with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons c B => exact ⟨fun r => absurd ((u64_eq c.1 0).2 r) h.2.1, fun r => by cases r⟩
    obtain ⟨s1, s2⟩ := sg cp
    obtain ⟨t1, t2⟩ := sg cq
    rw [paired, show (45 : UInt64) = (45 : UInt8).toUInt64 from rfl, show (43 : UInt64) = (43 : UInt8).toUInt64 from rfl, s1, t1]
    simp only [e0, e32, e33]
    -- a changed line in front of one of the blocks
    have change : ∀ (B : List (UInt8 × Line)) (f : Bool), ¬ (cSign B = 0 ∨ cSign B = 32) → ∃ s l B', B = (s, l) :: B' ∧ s ≠ 32 ∧ cSign B = s ∧ shape B f = shape B' (f || s == 33) := by
      intro B f h
      cases B with
      | nil => exact absurd (.inl rfl) h
      | cons c B =>
        have c32 : c.1 ≠ 32 := fun r => h (.inr r)
        exact ⟨c.1, c.2, B, rfl, c32, rfl, by rw [shape, if_neg c32]⟩
    have flag : ∀ (v : UInt64) (f : Bool) (s : UInt8), v = (if f then 1 else 0) → (if decide (s = 33) = true then 1 else v : UInt64) = (if (f || s == 33) = true then 1 else 0) := by
      intro v f s hv
      by_cases q : s = 33
      · subst q; simp
      · have : (s == 33) = false := by simpa using q
        simp [q, this, hv]
    have c1 : ∀ s : UInt8, (!(decide (s = 0) || decide (s = 32))) = decide (¬ (s = 0 ∨ s = 32)) := fun s => by rw [Bool.eq_iff_iff]; simp
    simp only [c1, decide_eq_true_eq]
    by_cases q1 : ¬ (cSign P = 0 ∨ cSign P = 32)
    · rw [if_pos q1]
      obtain ⟨s, l, P', rfl, n32, es, sh⟩ := change P fa q1
      rw [sh, es]
      have cp' : Chain x e 45 (row x i e).j P' ji := cp.2.2.2.2
      have := flag a fa s ha
      simp only [decide_eq_true_eq] at this
      exact ih _ j _ b ji jj P' Q (fa || s == 33) fb cp' cq xl (fun _ _ => trivial) this hb (by simp at hn; omega)
    rw [if_neg q1]
    by_cases q2 : ¬ (cSign Q = 0 ∨ cSign Q = 32)
    · rw [if_pos q2]
      obtain ⟨s, l, Q', rfl, n32, es, sh⟩ := change Q fb q2
      rw [sh, es]
      have cq' : Chain x e 43 (row x j e).j Q' jj := cq.2.2.2.2
      have := flag b fb s hb
      simp only [decide_eq_true_eq] at this
      exact ih i _ a _ ji jj P Q' fa (fb || s == 33) cp cq' xl (fun _ _ => trivial) ha this (by simp at hn; omega)
    rw [if_neg q2]
    have ab : (a != b) = decide (fa ≠ fb) := by rw [ha, hb]; cases fa <;> cases fb <;> rfl
    rw [ab]; simp only [decide_eq_true_eq]
    replace q1 : cSign P = 0 ∨ cSign P = 32 := Decidable.byContradiction q1
    replace q2 : cSign Q = 0 ∨ cSign Q = 32 := Decidable.byContradiction q2
    -- a block is at its end, or its next line stays
    have form : ∀ {w p k} (B : List (UInt8 × Line)), Chain x e w p B k → (cSign B = 0 ∨ cSign B = 32) → B = [] ∨ ∃ l B', B = (32, l) :: B' := by
      intro w p k B h q
      cases B with
      | nil => exact .inl rfl
      | cons c B =>
        have c32 : c.1 = 32 := by
          rcases q with q | q
          · exact absurd ((u64_eq c.1 0).2 q) h.2.1
          · exact q
        exact .inr ⟨c.2, B, by rw [← c32]⟩
    rcases form P cp q1 with rfl | ⟨l, P', rfl⟩ <;> rcases form Q cq q2 with rfl | ⟨l', Q', rfl⟩
    · have s0 : (cSign [] = 0 ∨ cSign [] = 0) := .inl rfl
      by_cases q : fa = fb
      · subst q; simp [shape, cSign]
      · simp [shape, cSign, q]
    · by_cases q : fa = fb
      · simp [shape, cSign, q]
      · simp [shape, cSign, q]
    · by_cases q : fa = fb
      · simp [shape, cSign, q]
      · simp [shape, cSign, q]
    · have n0 : ¬ (cSign ((32, l) :: P') = 0 ∨ cSign ((32, l') :: Q') = 0) := by simp [cSign]
      have n1 : (decide (cSign ((32, l) :: P') = 0) || decide (cSign ((32, l') :: Q') = 0)) = false := by simp [cSign]
      simp only [n1, Bool.false_eq_true, if_false]
      rw [shape, shape, if_pos rfl, if_pos rfl]
      rcases Decidable.em (fa = fb) with q | q
      case inr => rw [if_pos q, if_neg (by simp [q])]
      subst q
      rw [if_neg (by simp)]
      have v1 : Seg x (i + 2) (row x i e).z l := cp.2.2.1
      have v2 : Seg x (j + 2) (row x j e).z l' := cq.2.2.1
      have cp' : Chain x e 45 (row x i e).j P' ji := cp.2.2.2.2
      have cq' : Chain x e 43 (row x j e).j Q' jj := cq.2.2.2.2
      rw [same_seg v1 v2]
      by_cases ql : l = l'
      · subst ql
        rw [if_pos rfl, if_neg (by decide), ih _ _ 0 0 ji jj P' Q' false false cp' cq' xl (fun _ _ => trivial) rfl rfl (by simp at hn; omega)]
        simp
      · rw [if_neg ql, if_pos (by rfl), if_neg (by simp [ql])]
theorem piece_eq {m e rv : UInt64} {X : List UInt8} {bk : Bool} {R : List UInt8} (h : Seg X m e R) (h0 : 0 < m.toNat) (hR : R ≠ []) (hr : (rv == 1) = bk) :
    PieceIs X e bk (hunk X m e rv) R (readPiece bk (joined (cuts R))) := by
  have none' : ∀ i, PieceIs X e bk (noHunk i) R none := fun _ => .inl ⟨rfl, rfl⟩
  have xl : X.length < 2 ^ 32 := h.1
  have short : ∀ {p : UInt64} {P : List UInt8}, Seg X p e P → 0 < p.toNat → P.length < len' X ∧ P.length < 2 ^ 32 := by
    intro p P s s0; have := s.2.2.1; have := s.2.2.2; unfold len'; omega
  obtain ⟨l1, P1, a1, a2, a3, _, a5⟩ := row_any h h0
  obtain ⟨_, j1, j2, j3⟩ := a5.resolve_left (fun q => hR q.1)
  rw [hunk, j1]
  have st := stars_eq a1 h0
  have s0 : (stars X m (row X m e).z == 0) = !isStars l1 := by rw [← st, bne, Bool.not_not]
  rw [s0]
  generalize (row X m e).z = z1 at *
  -- the stars line
  have n10 : (isStars l1 = true) → (rd X (z1 - 1) != 10) = decide (l1.getLast? ≠ some 10) := by
    intro q
    have ne : l1 ≠ [] := by rintro rfl; exact absurd q (by decide)
    obtain ⟨u, b, ub⟩ : ∃ u b, l1 = u ++ [b] := ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    rw [(a1.of_eq ub).snoc.2.1, ub, List.getLast?_concat]
    by_cases q : b = 10
    · subst q; rfl
    · have : ¬ b.toUInt64 = 10 := fun r => q ((u64_eq b 10).1 r)
      simp [q, this]
  obtain ⟨l2, P2, b1, b2, b3, b4, b5⟩ := row_any a2 a3
  by_cases c1 : ¬ isStars l1 = true ∨ l1.getLast? ≠ some 10
  · have : (!isStars l1 || rd X (z1 - 1) != 10) = true := by
      rcases c1 with c1 | c1
      · simp [c1]
      · cases st : isStars l1
        · rfl
        · rw [n10 st]; simp [c1]
    rw [if_pos this]
    refine .inl ⟨rfl, ?_⟩
    rcases b5 with ⟨e1, _, _⟩ | ⟨_, e2, _⟩
    · subst e1; rfl
    · rw [e2, readPiece, if_pos c1]
  have c2 : isStars l1 = true ∧ l1.getLast? = some 10 := by
    simp only [not_or, Bool.not_eq_true] at c1
    exact ⟨by simpa using c1.1, by simpa using c1.2⟩
  have : (!isStars l1 || rd X (z1 - 1) != 10) = false := by rw [n10 c2.1, c2.1, c2.2]; rfl
  rw [this]; simp only [Bool.false_eq_true, if_false]
  have rr := range_eq (front := text "*** ") (behind := text " ****\n") (b := 0x202a2a2a) (t := 0x2a2a2a2a20) b1 a3 (by decide) (by decide)
  rcases b5 with ⟨e1, e2, e3⟩ | ⟨_, e2, e4, e5⟩
  · -- nothing behind the stars
    subst e1 e2
    rcases rr with ⟨_, r⟩ | ⟨a, n, two, r, _⟩
    · simp only [r, beq_self_eq_true, if_true]
      exact .inl ⟨rfl, rfl⟩
    · exact absurd r (by simp [rangeLine, show text "*** " = [42, 42, 42, 32] by decide, after])
  rw [e2, readPiece, if_neg c1, show oldRange l2 = rangeLine (text "*** ") (text " ****\n") l2 from rfl]
  rcases rr with ⟨r1, r2⟩ | ⟨a, n, two, r1, r2, r3, r4, r5, r6, r7⟩
  · rw [r1]; simp only [r2, beq_self_eq_true, if_true]; exact none' 0
  rw [r1]
  generalize range X (row X m e).j (row X (row X m e).j e).z 0x202a2a2a 0x2a2a2a2a20 = r at *
  simp only [r2, show ((1 : UInt64) == 0) = false by decide, Bool.false_eq_true, if_false]
  generalize (row X (row X m e).j e).j = p at *
  have p0 : 0 < p.toNat := b3
  obtain ⟨oB, oR, jO, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := body_eq 45 (.inr rfl) (len' X) (i := p) (n := 0) (k := 0) (z := 0) b2 p0 (short b2 p0).1 (by have := (short b2 p0).2; simp; omega) (Nat.le_refl _)
  rw [show (45 : UInt64) = (45 : UInt8).toUInt64 from rfl]
  generalize body (len' X) X p e (45 : UInt8).toUInt64 0 0 0 = old at *
  rw [o8, ← o1, ← o2]
  obtain ⟨l3, P3, d1, d2, d3, d4, d5⟩ := row_any o3 o4
  have rn := range_eq (front := text "--- ") (behind := text " ----\n") (b := 0x202d2d2d) (t := 0x2d2d2d2d20) d1 o4 (by decide) (by decide)
  rcases d5 with ⟨e1, e6, e7⟩ | ⟨oRn, e6, e8, e9⟩
  · subst e1 e6
    rcases rn with ⟨_, q⟩ | ⟨a', n', two', q, _⟩
    · simp only [q, beq_self_eq_true, if_true]
      exact .inl ⟨rfl, rfl⟩
    · exact absurd q (by simp [rangeLine, show text "--- " = [45, 45, 45, 32] by decide, after])
  rw [e6]
  simp only [show newRange l3 = rangeLine (text "--- ") (text " ----\n") l3 from rfl]
  rcases rn with ⟨q1, q2⟩ | ⟨a', n', two', q1, q2, q3, q4, q5, q6, q7⟩
  · rw [q1]; simp only [q2, beq_self_eq_true, if_true]; exact none' 0
  rw [q1]
  generalize range X jO (row X jO e).z 0x202d2d2d 0x2d2d2d2d20 = mm at *
  simp only [q2, show ((1 : UInt64) == 0) = false by decide, Bool.false_eq_true, if_false]
  have jq : jO.toNat < (row X jO e).j.toNat := by
    have ne : l3 ≠ [] := by
      rintro rfl
      exact absurd q1 (by simp [rangeLine, show text "--- " = [45, 45, 45, 32] by decide, after])
    have zz := d1.2.2.1
    have := List.length_pos_iff.2 ne
    obtain ⟨_, _, _, _, _, _, _, _, w, _⟩ := row_pre o3 oRn o4
    exact w
  generalize (row X jO e).j = q at *
  obtain ⟨nB, nR, jN, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10', n11⟩ := body_eq 43 (.inl rfl) (len' X) (i := q) (n := 0) (k := 0) (z := 0) d2 d3 (short d2 d3).1 (by have := (short d2 d3).2; simp; omega) (Nat.le_refl _)
  rw [show (43 : UInt64) = (43 : UInt8).toUInt64 from rfl]
  generalize body (len' X) X q e (43 : UInt8).toUInt64 0 0 0 = new at *
  rw [← n1, ← n2]
  have on : (old.n == 0) = decide (oB = []) := by rw [Bool.eq_iff_iff, zero_nat, decide_eq_true_eq, decide_eq_true_eq, o9, ← List.length_eq_zero_iff]; simp
  have nn : (new.n == 0) = decide (nB = []) := by rw [Bool.eq_iff_iff, zero_nat, decide_eq_true_eq, decide_eq_true_eq, n9, ← List.length_eq_zero_iff]; simp
  have ow : (old.w == 1) = changed oB := by rw [o11]; rfl
  have nw : (new.w == 1) = changed nB := by rw [n11]; rfl
  have gn : (if old.n == 0 then new.k else old.n : UInt64).toNat = (if oB = [] then staying nB else oB.length) := by
    rw [on]; by_cases q : oB = []
    · simp [q, n10']
    · simp [q, o9]
  have cn : (if new.n == 0 then old.k else new.n : UInt64).toNat = (if nB = [] then staying oB else nB.length) := by
    rw [nn]; by_cases q : nB = []
    · simp [q, o10]
    · simp [q, n9]
  generalize (if old.n == 0 then new.k else old.n : UInt64) = g at *
  generalize (if new.n == 0 then old.k else new.n : UInt64) = c at *
  simp only [cPiece]
  rw [on, nn, ow, nw, ← gn, ← cn]
  have f1 := fits_eq r g two n r5 r4
  have f2 := fits_eq mm c two' n' q5 q4
  rw [f1, f2, zero_nat g, zero_nat c]
  by_cases k1 : nB = [] ∧ changed oB = true ∨ oB = [] ∧ changed nB = true
  · have : (decide (nB = []) && changed oB || decide (oB = []) && changed nB) = true := by simpa using k1
    rw [if_pos this, if_pos (by rcases k1 with k | k; exact .inl k; exact .inr (.inl k))]; exact none' 0
  have : (decide (nB = []) && changed oB || decide (oB = []) && changed nB) = false := by
    rw [← Bool.not_eq_true]; simpa using k1
  rw [this]; simp only [Bool.false_eq_true, if_false]
  have ag : (old.n != 0 && new.n != 0 && paired (len' X) X p q e 0 0 == 0) = decide (¬ Agree oB nB) := by
    have p1 : (old.n != 0) = decide (oB ≠ []) := by rw [bne, on]; simp
    have p2 : (new.n != 0) = decide (nB ≠ []) := by rw [bne, nn]; simp
    have pe := paired_eq (x := X) (e := e) (len' X) p q 0 0 jO jN oB nB false false o5 n5 xl (fun _ _ => trivial) rfl rfl (by have := (short b2 p0).1; omega)
    rw [p1, p2, pe, Bool.eq_iff_iff]
    unfold Agree
    by_cases u1 : oB = [] <;> by_cases u2 : nB = [] <;> by_cases u3 : shape oB false = shape nB false <;> simp [u1, u2, u3]
  rw [ag]; simp only [decide_eq_true_eq]
  by_cases k3 : ¬ Agree oB nB
  · rw [if_pos k3, if_pos (.inr (.inr (.inl k3)))]; exact none' 0
  rw [if_neg k3]
  by_cases k2 : g.toNat = 0 ∧ c.toNat = 0 ∨ ¬ Fit two n g.toNat ∨ ¬ Fit two' n' c.toNat
  · have : (decide (g.toNat = 0) && decide (c.toNat = 0) || decide (¬ Fit two n g.toNat) || decide (¬ Fit two' n' c.toNat)) = true := by
      simpa [or_assoc] using k2
    rw [if_pos this, if_pos (.inr (.inr (.inr k2)))]; exact none' 0
  have : (decide (g.toNat = 0) && decide (c.toNat = 0) || decide (¬ Fit two n g.toNat) || decide (¬ Fit two' n' c.toNat)) = false := by
    rw [← Bool.not_eq_true]; simpa [or_assoc] using k2
  rw [this]; simp only [Bool.false_eq_true, if_false]
  rw [if_neg (show ¬ (nB = [] ∧ changed oB = true ∨ oB = [] ∧ changed nB = true ∨ ¬ Agree oB nB ∨ g.toNat = 0 ∧ c.toNat = 0 ∨ ¬ Fit two n g.toNat ∨ ¬ Fit two' n' c.toNat) by
    rintro (h | h | h | h | h | h); exact k1 (.inl h); exact k1 (.inr h); exact k3 h; exact k2 (.inl h); exact k2 (.inr (.inl h)); exact k2 (.inr (.inr h)))]; simp only [hr]
  -- the sides
  have le1 := o5.le; have le2 := n5.le
  have far : (if jO < jN then jN else jO) = jN := by rw [if_pos (by rw [lt64]; omega)]
  have far' : (if jN < jO then jO else jN) = jN := by rw [if_neg (by rw [lt64]; omega)]
  have sz : cSize oB + cSize nB + nR.length < R.length := by omega
  have fin : ∀ (A G C F T : UInt64) (own other : List (UInt8 × Line)) (ja jb : UInt64) (aa gg cc : Nat), A.toNat = aa → G.toNat = gg → C.toNat = cc → aa ≤ 1099511627776 → 0 < F.toNat → 0 < T.toNat →
      Chain X e (if bk then 43 else 45) F own ja → Chain X e (if bk then 45 else 43) T other jb → (if ja < jb then jb else ja) = jN → cSize own + cSize other + nR.length < R.length → own.length ≤ cSize own → other.length ≤ cSize other → own.length ≤ gg → other.length ≤ cc →
      PieceIs X e bk (if G == 0 then { ok := 1, a := A, g := 0, c := C, p := F, q := T } else if A == 0 then noHunk 0 else { ok := 1, a := A - 1, g := G, c := C, p := F, q := T }) R
        (Option.map (fun p => (p, joined (cuts nR))) (if gg = 0 then some ⟨aa, 0, cc, own, other⟩ else if aa = 0 then none else some ⟨aa - 1, gg, cc, own, other⟩)) := by
    intro A G C F T own other ja jb aa gg cc hA hG hC hl hF hT c1 c2 cm hs l1 l2 u1 u2
    rw [zero_nat G, zero_nat A, hA, hG]
    by_cases q1 : gg = 0
    · simp only [q1, decide_true, if_true, Option.map]
      exact .inr ⟨_, nR, ja, jb, rfl, rfl, hA, rfl, hC, hF, hT, c1, c2, by rw [cm]; exact n3, hs, l1, l2, by simp only; omega, by simp only; omega, u2⟩
    simp only [q1, decide_false, Bool.false_eq_true, if_false]
    by_cases q2 : aa = 0
    · simp only [q2, decide_true, if_true, Option.map]; exact none' 0
    simp only [q2, decide_false, Bool.false_eq_true, if_false, Option.map]
    refine .inr ⟨_, nR, ja, jb, rfl, rfl, ?_, hG, hC, hF, hT, c1, c2, by rw [cm]; exact n3, hs, l1, l2, by simp only; omega, u1, u2⟩
    show (A - 1).toNat = aa - 1
    rw [sub_nat _ _ (by rw [hA]; simp; omega), hA]; rfl
  have ug : oB.length ≤ g.toNat := by rw [gn]; split <;> simp_all
  have uc : nB.length ≤ c.toNat := by rw [cn]; split <;> simp_all
  cases bk
  · simp only [Bool.false_eq_true, if_false]
    exact fin r.a g c p q oB nB jO jN a g.toNat c.toNat r3 rfl rfl r6 p0 d3 o5 n5 far sz o7 n7 ug uc
  · simp only [if_true]
    exact fin mm.a c g q p nB oB jN jO a' c.toNat g.toNat q3 rfl rfl q6 d3 p0 n5 o5 far' (by omega) n7 o7 uc ug
/-! ### Through the pieces -/
theorem ctx_eq {x : List UInt8} {d e lf rv : UInt64} (lo bk : Bool) (hl : (lf == 1) = lo) (hr : (rv == 1) = bk) (n : Nat) :
    ∀ (f p q i g c ja jb : UInt64) (o F R : List UInt8) (P Q : List (UInt8 × Line)) (k m : Nat), Chain x e (if bk then 43 else 45) p P ja → Chain x e (if bk then 45 else 43) q Q jb →
    Seg x (if ja < jb then jb else ja) e R → Seg x f d F → 0 < (if ja < jb then jb else ja).toNat → 0 < f.toNat → P.length ≤ g.toNat → Q.length ≤ c.toNat →
    cSize P + cSize Q + R.length < n → o.length + cSize P + cSize Q + R.length + F.length < 2 ^ 32 → i.toNat + (cuts F).length < 2 ^ 41 → P.length + Q.length < k → R.length < m →
    ctx n x d e lf rv f p q i g c o = ends (match walk lo k P Q (cuts F) i.toNat g.toNat c.toNat o with
      | .error r => r
      | .ok (F', i', o') => cApplied lo bk m (joined (cuts R)) F' i' o') := by
  induction n with
  | zero => intro f p q i g c ja jb o F R P Q k m _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro f p q i g c ja jb o F R P Q k m cp cq hR hf m0 f0 hg hc hn hsz hi hk hm
    have B : broken = (2, []) := rfl
    have U : unfit = (1, []) := rfl
    have cF : cuts F = [] ↔ F = [] := ⟨fun q => Classical.byContradiction fun r => cuts_ne r q, fun q => by rw [q]; rfl⟩
    have xl : x.length < 2 ^ 32 := hf.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [ctx, walk]
    simp only
    have op := isOpen_eq x o (by omega)
    generalize isOpen x o = z at *
    have gc : (g == 0 && c == 0) = decide (g.toNat = 0 ∧ c.toNat = 0) := by rw [zero_nat, zero_nat, Bool.eq_iff_iff]; simp
    rw [gc]; simp only [decide_eq_true_eq]
    by_cases q1 : g.toNat = 0 ∧ c.toNat = 0
    · rw [if_pos q1, if_pos q1]
      have P0 : P = [] := List.length_eq_zero_iff.1 (by omega)
      have Q0 : Q = [] := List.length_eq_zero_iff.1 (by omega)
      subst P0 Q0
      have pa : p = ja := cp.1
      have qb : q = jb := cq.1
      subst pa qb
      generalize (if p < q then q else p) = s at *
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      simp only []
      rw [cApplied, eq_end hR]
      by_cases hP : R = []
      · subst hP
        rw [if_pos (by simp), if_pos (show joined (cuts ([] : List UInt8)) = [] from rfl)]
        have c2 : (z == 1 && f != d) = decide (Open o ∧ cuts F ≠ []) := by rw [op, bne, eq_end hf, Bool.eq_iff_iff]; simp [cF]
        rw [c2]; simp only [decide_eq_true_eq]
        by_cases q2 : Open o ∧ cuts F ≠ []
        · rw [if_pos q2, if_pos q2]; rfl
        · rw [if_neg q2, if_neg q2, copy_all hf, cuts_flat]; rfl
      rw [if_neg (by simpa using hP)]
      obtain ⟨l0, P0, _, _, j1, _, _⟩ := row_eq hR hP m0
      rw [if_neg (show joined (cuts R) ≠ [] by rw [j1]; exact List.cons_ne_nil _ _)]
      rcases piece_eq (bk := bk) hR m0 hP hr with ⟨h1, h2⟩ | ⟨pc, R', ja', jb', h1, h2, h3, h4, h5, h6, h7, c1, c2, h8, h9, l1, l2, h10, u1, u2⟩
      · rw [h2, if_pos (by rw [h1]; rfl)]; rfl
      rw [h1, if_neg (by rw [h2]; decide)]
      simp only
      generalize hunk x s e rv = H at *
      have lF : (cuts F).length ≤ F.length := cuts_count F
      have lR : R.length < 2 ^ 32 := by have := hR.2.2.1; have := hR.2.2.2; omega
      by_cases q2 : pc.before < i.toNat
      · rw [if_pos (show H.a < i by rw [lt64]; omega), if_pos (by rfl), if_pos (.inl q2)]; rfl
      rw [if_neg (show ¬ H.a < i by rw [lt64]; omega)]
      have e1 : (H.a - i).toNat = pc.before - i.toNat := by rw [sub_nat _ _ (by omega), h3]
      rcases pass_eq (len' x) (k := H.a - i) hf f0 (by have := hf.le; unfold len'; omega) with ⟨a1, a2⟩ | ⟨a1, a2, a3, F', a4, a5, a6⟩
      · rw [a2, if_pos (by rfl), if_pos (.inr (.inl (by omega)))]; rfl
      rw [e1] at a1 a3 a5
      generalize pass (len' x) x f d (H.a - i) = v at *
      have em : ((cuts F).take (pc.before - i.toNat)).flatten = [] ↔ ¬ i.toNat < pc.before := by
        constructor
        · intro z q3
          have tn : (cuts F).take (pc.before - i.toNat) ≠ [] := fun r => by have := congrArg List.length r; rw [List.length_take, Nat.min_eq_left a1, List.length_nil] at this; omega
          obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil tn
          have bn := cuts_some F b (List.mem_of_mem_take (by rw [ht]; exact List.mem_cons_self))
          rw [ht] at z; simp at z; exact bn z.1
        · intro z; rw [show pc.before - i.toNat = 0 by omega]; rfl
      have c3 : (v == 0 || z == 1 && f != v) = decide (Open o ∧ i.toNat < pc.before) := by
        rw [zero_nat, decide_eq_false (by omega), Bool.false_or, op, bne, Bool.eq_iff_iff]
        have := a3.empty_iff
        rw [em] at this
        simp [this]
      rw [c3]; simp only [decide_eq_true_eq]
      by_cases q3 : Open o ∧ i.toNat < pc.before
      · rw [if_pos q3, if_pos (.inr (.inr q3))]; rfl
      rw [if_neg q3, if_neg (by rintro (r | r | r); exact q2 r; omega; exact q3 r), copy_all a3]
      have fl := a3.le; have fl2 := a4.le; have fl3 := hf.le
      have fs : F.length = ((cuts F).take (pc.before - i.toNat)).flatten.length + F'.length := by
        have e2 := congrArg (fun l => l.flatten.length) (List.take_append_drop (pc.before - i.toNat) (cuts F))
        simp only [List.flatten_append, List.length_append, cuts_flat] at e2
        rw [← a5, cuts_flat] at e2; omega
      have pos : 0 < (if ja' < jb' then jb' else ja').toNat := by
        have := c1.le; have := c2.le; split <;> omega
      have := ih v H.p H.q H.a H.g H.c ja' jb' (o ++ ((cuts F).take (pc.before - i.toNat)).flatten) F' R' pc.own pc.other (pc.own.length + pc.other.length + 1) m c1 c2 h8 a4
        pos a2 (by omega) (by omega) (by omega) (by rw [List.length_append]; omega) (by rw [a5, List.length_drop, h3]; omega) (by omega) (by omega)
      rw [this, a5, h3, h4, h5]
    rw [if_neg q1, if_neg q1]
    have u8 : ∀ a b : UInt8, (a.toUInt64 == b.toUInt64) = decide (a = b) := fun a b => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq a b
    have wp : (if (rv == 1) = true then 43 else 45 : UInt64) = (if bk then 43 else 45 : UInt8).toUInt64 := by rw [hr]; cases bk <;> rfl
    have wq : (if (rv == 1) = true then 45 else 43 : UInt64) = (if bk then 45 else 43 : UInt8).toUInt64 := by rw [hr]; cases bk <;> rfl
    rw [wp, wq, chain_sign cp, chain_sign cq]
    generalize hwP : (if bk then 43 else 45 : UInt8) = wP at *
    generalize hwQ : (if bk then 45 else 43 : UInt8) = wQ at *
    have sp : ∀ B : List (UInt8 × Line), ∀ {w p j}, Chain x e w p B j → (cSign B = 0 ↔ B = []) := by
      intro B w p j h
      cases B with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons b B => exact ⟨fun r => absurd ((u64_eq b.1 0).2 r) h.2.1, fun r => by cases r⟩
    have sP := sp P cp
    have sQ := sp Q cq
    have e0 : ∀ a : UInt8, (a.toUInt64 == 0) = decide (a = 0) := fun a => u8 a 0
    have e32 : ∀ a : UInt8, (a.toUInt64 == 32) = decide (a = 32) := fun a => u8 a 32
    simp only [e0, e32]
    generalize hs : cSign P = s at *
    generalize ht : cSign Q = t at *
    have two : ∀ {p : UInt64} {tx : List UInt8} {z : UInt64}, Seg x (p + 2) z tx → (z == p + 2) = decide (tx = []) := by
      intro p tx z h
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun r => (h.empty_iff).1 r.symm, fun r => ((h.empty_iff).2 r).symm⟩
    by_cases z0 : s = 0 ∧ t = 0
    · rw [if_pos (by simpa using z0), if_pos z0]; rfl
    rw [if_neg (by simpa using z0), if_neg z0]
    have cond : (!(decide (t = 0) || decide (t = 32)) && (decide (s = 0) || decide (s = 32))) = decide (¬ (t = 0 ∨ t = 32) ∧ (s = 0 ∨ s = 32)) := by
      rw [Bool.eq_iff_iff]; simp
    rw [cond]
    simp only [decide_eq_true_eq]
    have head : ∀ {B : List (UInt8 × Line)} {w p j}, Chain x e w p B j → B ≠ [] → Seg x (p + 2) (row x p e).z (textOf B) ∧ p.toNat < (row x p e).j.toNat ∧ Chain x e w (row x p e).j B.tail j ∧ cSize B = (textOf B).length + 2 + cSize B.tail := by
      intro B w p j h ne
      cases B with
      | nil => exact absurd rfl ne
      | cons b B => exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, cSize_cons _ _⟩
    by_cases add : ¬ (t = 0 ∨ t = 32) ∧ (s = 0 ∨ s = 32)
    · rw [if_pos add, if_pos add]
      have Qne : Q ≠ [] := fun r => add.1 (.inl (sQ.2 r))
      obtain ⟨t1, t2, t3, t4⟩ := head cq Qne
      have t5 := two t1
      have c0 : (c == 0 || (row x q e).z == q + 2) = decide (c.toNat = 0 ∨ textOf Q = []) := by rw [t5, zero_nat, Bool.eq_iff_iff]; simp
      rw [c0]; simp only [decide_eq_true_eq]
      by_cases q2 : c.toNat = 0 ∨ textOf Q = []
      · rw [if_pos q2, if_pos q2]; rfl
      rw [if_neg q2, if_neg q2, op]; simp only [decide_eq_true_eq]
      by_cases q3 : Open o
      · rw [if_pos q3, if_pos q3]; rfl
      rw [if_neg q3, if_neg q3, copy_all t1]
      have c1' : (c - 1).toNat = c.toNat - 1 := by rw [sub_nat _ _ (by simp; omega)]; rfl
      have ql : Q.tail.length = Q.length - 1 := List.length_tail
      have qp := List.length_pos_iff.2 Qne
      have := ih f p (row x q e).j i g (c - 1) ja jb (o ++ textOf Q) F R P Q.tail k m cp t3 hR hf m0 f0 hg (by omega) (by omega) (by rw [List.length_append]; omega) hi (by omega) hm
      rw [this, c1']
    rw [if_neg add, if_neg add, zero_nat]
    by_cases g0 : g.toNat = 0
    · rw [if_pos (by simpa using g0), if_pos g0]; rfl
    rw [if_neg (by simpa using g0), if_neg g0]
    have g1 : (g - 1).toNat = g.toNat - 1 := by rw [sub_nat _ _ (by simp; omega)]; rfl
    have i1 : (i + 1).toNat = i.toNat + 1 → True := fun _ => trivial
    -- the block that the line is taken from
    have pick : ∃ B w p' j, Chain x e w p' B j ∧ B ≠ [] ∧ (if s = 0 then q else p) = p' ∧ (if s = 0 then Q else P) = B := by
      by_cases s0 : s = 0
      · have Qne : Q ≠ [] := fun r => z0 ⟨s0, sQ.2 r⟩
        exact ⟨Q, wQ, q, jb, cq, Qne, by simp [s0], by simp [s0]⟩
      · exact ⟨P, wP, p, ja, cp, fun r => s0 (sP.2 r), by simp [s0], by simp [s0]⟩
    obtain ⟨Bk, w, at_, j, cb, Bne, e1, e2⟩ := pick
    rw [e1, e2]
    obtain ⟨l1, l2, l3, l4⟩ := head cb Bne
    have e3 := two l1
    rw [e3]; simp only [decide_eq_true_eq]
    generalize hle : textOf Bk = l at *
    by_cases l0 : l = []
    · rw [if_pos l0, if_pos l0]; rfl
    rw [if_neg l0, if_neg l0]
    have pos2 : 0 < (at_ + 2).toNat ∨ True := .inr trivial
    have keep : (decide (s = 0) || decide (s = 32)) = decide (s = 0 ∨ s = 32) := by rw [Bool.eq_iff_iff]; simp
    rw [keep]; simp only [decide_eq_true_eq]
    -- a line of the file, against the line of the patch
    have cmp : ∀ {a : List UInt8} (v : UInt64), Seg x f v a → (if lf == 1 then alike 1099511627776 x f v (at_ + 2) (row x at_ e).z else same (len' x) x f v (at_ + 2) (row x at_ e).z) = (if asRead lo a = asRead lo l then 1 else 0 : UInt64) := by
      intro a v b1
      rw [hl, asRead, asRead]
      cases lo
      · simp only [Bool.false_eq_true, if_false]; exact same_seg b1 l1
      · simp only [if_true]; exact alike_eq 1099511627776 _ _ _ _ b1 l1 (by have := b1.2.2.1; have := b1.2.2.2; have := b1.1; omega)
    have fits : ∀ (X : UInt64 → List UInt8) (Y : UInt64 → List UInt8) (r : Bool), (F = [] → (cuts F).head?.map (asRead lo) ≠ some (asRead lo l)) ∨ True := fun _ _ _ => .inr trivial
    have c1' : ¬ c.toNat = 0 → (c - 1).toNat = c.toNat - 1 := fun h => by rw [sub_nat _ _ (by simp; omega)]; rfl
    have il : i.toNat + 1 < 2 ^ 63 := by omega
    have i2 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    -- what happens when the file does not have the line
    have file : F = [] ∨ ∃ a F' v, nextLine (lineEnd (len' x) x f d) d = v ∧ Seg x f v a ∧ Seg x v d F' ∧ cuts F = a :: cuts F' ∧ F = a ++ F' ∧ a ≠ [] := by
      by_cases hF : F = []
      · exact .inl hF
      · obtain ⟨a, F', b1, b2, b3, b4, b5⟩ := line_cut hf hF
        exact .inr ⟨a, F', _, rfl, b1, b2, b3, b4, b5⟩
    have fd : (f == d) = decide (F = []) := eq_end hf
    rw [fd]
    by_cases st : s = 0 ∨ s = 32
    · rw [if_pos st, if_pos st, zero_nat c]
      by_cases c0 : c.toNat = 0
      · rw [if_pos (by simpa using c0), if_pos c0]; rfl
      rw [if_neg (by simpa using c0), if_neg c0]
      have both : (decide (s = 32) && decide (t = 32) && (if (row x q e).z == q + 2 then 0 else same (len' x) x (q + 2) (row x q e).z (at_ + 2) (row x at_ e).z) == 0) = decide (s = 32 ∧ t = 32 ∧ (textOf Q = [] ∨ textOf Q ≠ l)) := by
        by_cases a1 : s = 32
        · by_cases a2 : t = 32
          · have Qne : Q ≠ [] := fun r => by rw [sQ.2 r] at a2; exact absurd a2 (by decide)
            obtain ⟨t1, _, _, _⟩ := head cq Qne
            rw [two t1]
            by_cases a3 : textOf Q = []
            · simp [a1, a2, a3]
            rw [same_seg t1 l1]
            by_cases a4 : textOf Q = l <;> simp [a1, a2, a3, a4, l0]
          · simp [a2]
        · simp [a1]
      rw [both]; simp only [decide_eq_true_eq]
      by_cases q4 : s = 32 ∧ t = 32 ∧ (textOf Q = [] ∨ textOf Q ≠ l)
      · rw [if_pos q4, if_pos q4]; rfl
      rw [if_neg q4, if_neg q4]
      rcases file with hF | ⟨a, F', v, hv, b1, b2, b3, b4, b5⟩
      · subst hF
        rw [if_pos (by simp), if_pos (.inl (by simp [cuts]))]; rfl
      have hF : F ≠ [] := fun r => by rw [r] at b4; exact b5 (List.append_eq_nil_iff.1 b4.symm).1
      rw [hv, cmp v b1, b3, List.head?_cons, Option.map_some, List.tail_cons, List.headD_cons]
      have len4 : F.length = a.length + F'.length := by rw [b4, List.length_append]
      have cl : (cuts F).length = (cuts F').length + 1 := by rw [b3, List.length_cons]
      by_cases ab : asRead lo a = asRead lo l
      · rw [show (if asRead lo a = asRead lo l then 1 else 0 : UInt64) = 1 from if_pos ab]
        have c2 : (decide (F = []) || (1 : UInt64) == 0) = false := by simp [hF]
        simp only [c2, Bool.false_eq_true, if_false, op, decide_eq_true_eq]
        have c3 : ¬ (some (asRead lo a) ≠ some (asRead lo l) ∨ Open o) ↔ ¬ Open o := by simp [ab]
        by_cases q5 : Open o
        · rw [if_pos q5, if_pos (.inr q5)]; rfl
        rw [if_neg q5, if_neg (c3.2 q5), copy_all b1]
        -- the two blocks and their places
        have np : (if s = 0 then p else (row x at_ e).j) = (if s = 0 then p else (row x p e).j) := by
          by_cases s0 : s = 0
          · simp [s0]
          · have : at_ = p := by rw [← e1]; simp [s0]
            simp [s0, this]
        have advP : ∃ ja2, Chain x e wP (if s = 0 then p else (row x p e).j) (if s = 0 then P else P.tail) ja2 ∧ ja2 = ja ∧ (if s = 0 then P else P.tail).length ≤ (g - 1).toNat ∧ cSize (if s = 0 then P else P.tail) ≤ cSize P ∧ (s ≠ 0 → cSize (if s = 0 then P else P.tail) + 2 ≤ cSize P ∧ (if s = 0 then P else P.tail).length + 1 = P.length) := by
          by_cases s0 : s = 0
          · have P0 : P = [] := sP.1 s0
            simp only [if_pos s0]
            exact ⟨ja, cp, rfl, by rw [P0]; exact Nat.zero_le _, Nat.le_refl _, fun h => absurd s0 h⟩
          · have Pne : P ≠ [] := fun r => s0 (sP.2 r)
            obtain ⟨_, _, t3, t4⟩ := head cp Pne
            have pp := List.length_pos_iff.2 Pne
            have tl : P.tail.length = P.length - 1 := List.length_tail
            simp only [if_neg s0]
            exact ⟨ja, t3, rfl, by rw [g1]; omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
        have advQ : Chain x e wQ (if t = 0 then q else (row x q e).j) (if t = 0 then Q else Q.tail) jb ∧ (if t = 0 then Q else Q.tail).length ≤ (c - 1).toNat ∧ cSize (if t = 0 then Q else Q.tail) ≤ cSize Q ∧ (t ≠ 0 → cSize (if t = 0 then Q else Q.tail) + 2 ≤ cSize Q ∧ (if t = 0 then Q else Q.tail).length + 1 = Q.length) := by
          by_cases t0 : t = 0
          · have Q0 : Q = [] := sQ.1 t0
            simp only [if_pos t0]
            exact ⟨cq, by rw [Q0]; exact Nat.zero_le _, Nat.le_refl _, fun h => absurd t0 h⟩
          · have Qne : Q ≠ [] := fun r => t0 (sQ.2 r)
            obtain ⟨_, _, t3, t4⟩ := head cq Qne
            have pp := List.length_pos_iff.2 Qne
            have tl : Q.tail.length = Q.length - 1 := List.length_tail
            simp only [if_neg t0]
            exact ⟨t3, by rw [c1' c0]; omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
        obtain ⟨ja2, ap, rfl, ap2, ap3, ap4⟩ := advP
        obtain ⟨aq, aq2, aq3, aq4⟩ := advQ
        have one : s ≠ 0 ∨ t ≠ 0 := by
          by_cases s0 : s = 0
          · exact .inr fun h => z0 ⟨s0, h⟩
          · exact .inl s0
        have dec : cSize (if s = 0 then P else P.tail) + cSize (if t = 0 then Q else Q.tail) + 2 ≤ cSize P + cSize Q ∧ (if s = 0 then P else P.tail).length + (if t = 0 then Q else Q.tail).length + 1 ≤ P.length + Q.length := by
          rcases one with h | h
          · have := ap4 h
            have : (if t = 0 then Q else Q.tail).length ≤ Q.length := by split; exact Nat.le_refl _; rw [List.length_tail]; omega
            omega
          · have := aq4 h
            have : (if s = 0 then P else P.tail).length ≤ P.length := by split; exact Nat.le_refl _; rw [List.length_tail]; omega
            omega
        have := ih v (if s = 0 then p else (row x p e).j) (if t = 0 then q else (row x q e).j) (i + 1) (g - 1) (c - 1) ja2 jb (o ++ a) F' R (if s = 0 then P else P.tail) (if t = 0 then Q else Q.tail) k m ap aq hR b2 m0
          (by have := b1.2.2.1; have := List.length_pos_iff.2 b5; omega) ap2 aq2 (by omega) (by rw [List.length_append]; omega) (by omega) (by omega) hm
        rw [np, this, i2, g1, c1' c0]
      · rw [if_neg ab]
        have c2 : (decide (F = []) || (0 : UInt64) == 0) = true := by simp
        rw [if_pos c2, if_pos (.inl (by simpa using ab))]; rfl
    -- the line goes
    rw [if_neg st, if_neg st]
    have s0 : s ≠ 0 := fun h => st (.inl h)
    have at_p : at_ = p := by rw [← e1]; simp [s0]
    have BP : Bk = P := by rw [← e2]; simp [s0]
    subst BP
    rw [at_p] at cmp l3 ⊢
    rcases file with hF | ⟨a, F', v, hv, b1, b2, b3, b4, b5⟩
    · subst hF
      rw [if_pos (by simp), if_pos (by simp [cuts])]; rfl
    have hF : F ≠ [] := fun r => by rw [r] at b4; exact b5 (List.append_eq_nil_iff.1 b4.symm).1
    rw [hv, cmp v b1, b3, List.head?_cons, Option.map_some, List.tail_cons]
    have len4 : F.length = a.length + F'.length := by rw [b4, List.length_append]
    have cl : (cuts F).length = (cuts F').length + 1 := by rw [b3, List.length_cons]
    by_cases ab : asRead lo a = asRead lo l
    · rw [show (if asRead lo a = asRead lo l then 1 else 0 : UInt64) = 1 from if_pos ab]
      have c2 : (decide (F = []) || (1 : UInt64) == 0) = false := by simp [hF]
      simp only [c2, Bool.false_eq_true, if_false]
      rw [if_neg (show ¬ some (asRead lo a) ≠ some (asRead lo l) by simp [ab])]
      have pp := List.length_pos_iff.2 Bne
      have tl : Bk.tail.length = Bk.length - 1 := List.length_tail
      have := ih v (row x p e).j q (i + 1) (g - 1) c ja jb o F' R Bk.tail Q k m (head cp Bne).2.2.1 cq hR b2 m0
        (by have := b1.2.2.1; have := List.length_pos_iff.2 b5; omega) (by omega) hc (by omega) (by omega) (by omega) (by omega) hm
      rw [this, i2, g1]
    · rw [if_neg ab]
      have c2 : (decide (F = []) || (0 : UInt64) == 0) = true := by simp
      rw [if_pos c2, if_pos (by simpa using ab)]; rfl
theorem context_eq {x : List UInt8} {e rv : UInt64} (bk : Bool) (hr : (rv == 1) = bk) (hr0 : (rv == 0) = !bk) (n : Nat) : ∀ (p : UInt64) (P : List UInt8), Seg x p e P → 0 < p.toNat → P.length < n →
    (firstContext bk (joined (cuts P)) = none ∧ context n x p e rv = e) ∨ ∃ Q, firstContext bk (joined (cuts P)) = some (joined (cuts Q)) ∧ context n x p e rv ≠ e ∧ Seg x (context n x p e rv) e Q ∧ 0 < (context n x p e rv).toNat ∧ Q.length ≤ P.length ∧ (∀ w : UInt8, w = 43 ∨ w = 45 → mark x (context n x p e rv) e w.toUInt64 = 0) := by
  induction n with
  | zero => intro p P _ _ h; omega
  | succ n ih =>
    intro p P hp p0 hn
    rw [context, eq_end hp]
    by_cases hP : P = []
    · subst hP; rw [if_pos (by simp)]; exact .inl ⟨rfl, rfl⟩
    rw [if_neg (by simpa using hP)]
    obtain ⟨l, P', t, r1, r2, r3, r0, r4, r5, _⟩ := row_pre hp hP p0
    simp only
    generalize row x p e = z at *
    have ok : ∀ {h : Head} {q : Option Piece}, HeadIs h q → (h.ok == 1) = decide (q ≠ none) := fun H => by
      rcases H with ⟨h1, h2⟩ | ⟨_, h1, h2, _⟩ <;> rw [h2, h1] <;> simp
    have rg : ((range x p z.z 0x202a2a2a 0x2a2a2a2a20).ok == 1) = decide (oldRange l ≠ none) := by
      rcases range_eq (front := text "*** ") (behind := text " ****\n") (b := 0x202a2a2a) (t := 0x2a2a2a2a20) r1 p0 (by decide) (by decide) with ⟨h1, h2⟩ | ⟨a, m, two, h1, h2, _⟩
      · rw [h2, show oldRange l = none from h1]; rfl
      · rw [h2, show oldRange l = some (a, m, two) from h1]; simp
    have c1 : ((unifiedHead x p z.z rv).ok == 1 || (normalHead x p z.z rv).ok == 1) = decide (unifiedLine bk l ≠ none ∨ normalLine bk l ≠ none) := by
      rw [ok (unified_eq r1 p0 hr), ok (normal_eq r1 hr0)]; simp
    have c3 : (decide (p < z.z) && (rd x p == 64 || rd x p == 60 || rd x p == 62)) = decide (l.head? = some 64 ∨ l.head? = some 60 ∨ l.head? = some 62) := by
      cases l with
      | nil => simp [r1.nil]
      | cons a l =>
        obtain ⟨g1, g2, _⟩ := r1.cons
        have s1 : ∀ k : UInt8, (a.toUInt64 == k.toUInt64) = decide (a = k) := fun k => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq a k
        rw [g2, show (64 : UInt64) = (64 : UInt8).toUInt64 from rfl, show (60 : UInt64) = (60 : UInt8).toUInt64 from rfl, show (62 : UInt64) = (62 : UInt8).toUInt64 from rfl, s1, s1, s1, Bool.eq_iff_iff]
        simp [g1, or_assoc]
    rw [r3, firstContext, stars_eq r1 p0, rg, c1, c3]
    simp only [decide_eq_true_eq]
    by_cases q1 : isStars l = true
    · rw [if_pos q1, if_pos q1]
      have pe : p ≠ e := fun r => hP (hp.empty_iff.1 r)
      refine .inr ⟨P, by rw [r3], pe, hp, p0, Nat.le_refl _, fun w hw => ?_⟩
      obtain ⟨l2, _, m1, _, m3, _, _, _, m⟩ := mark_eq hp p0 hP w hw
      rcases m with ⟨_, m⟩ | ⟨sg, tx, m, _⟩
      · exact m
      have : l2 = l := by rw [r3] at m3; exact (List.cons.inj m3).1.symm
      subst this
      unfold isStars at q1
      rw [show text "***************" = [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42] by decide] at q1
      cases l2 with
      | nil => cases m
      | cons a l2 =>
        cases l2 with
        | nil => cases m
        | cons b l2 =>
          have ab : b = 42 := by
            rw [after] at q1
            by_cases qa : a = 42
            · rw [if_pos qa, after] at q1
              by_cases qb : b = 42
              · exact qb
              · rw [if_neg qb] at q1; cases q1
            · rw [if_neg qa] at q1; cases q1
          rw [ab, marked, if_neg (by rintro ⟨h, _⟩; exact absurd h (by decide))] at m; cases m
    rw [if_neg q1, if_neg q1]
    by_cases q2 : oldRange l ≠ none
    · rw [if_pos q2, if_pos (.inl q2)]; exact .inl ⟨rfl, rfl⟩
    rw [if_neg q2]
    by_cases q3 : unifiedLine bk l ≠ none ∨ normalLine bk l ≠ none
    · rw [if_pos q3, if_pos (.inr q3)]; exact .inl ⟨rfl, rfl⟩
    rw [if_neg q3, if_neg (by rintro (r | r); exact q2 r; exact q3 r)]
    by_cases q4 : l.head? = some 64 ∨ l.head? = some 60 ∨ l.head? = some 62
    · rw [if_pos q4, if_pos q4]; exact .inl ⟨rfl, rfl⟩
    rw [if_neg q4, if_neg q4]
    rcases ih z.j P' r2 (by omega) (by omega) with h | ⟨Q, h1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · exact .inr ⟨Q, h1, h2, h3, h4, by omega, h6⟩
theorem cPiece_agrees {back two two' : Bool} {a n a' n' : Nat} {old new : List (UInt8 × Line)} {c : CPiece} (h : cPiece back a n two old a' n' two' new = some c) : Agree c.own c.other := by
  have sym : ∀ a b, Agree a b → Agree b a := fun a b h u v => (h v u).symm
  unfold cPiece at h
  simp only at h
  rcases Decidable.em (Agree old new) with ag | ag
  case inr => rw [if_pos (.inr (.inr (.inl ag)))] at h; cases h
  have both : Agree (if back = true then new else old) (if back = true then old else new) := by
    cases back
    · exact ag
    · exact sym _ _ ag
  generalize (if back = true then new else old) = own at *
  generalize (if back = true then old else new) = other at *
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact both)
/-- **what `patch` requires of a piece**: if both blocks are written, they agree -/
theorem piece_agrees {back : Bool} {L rest : List Line} {p : CPiece} (h : readPiece back L = some (p, rest)) : Agree p.own p.other := by
  unfold readPiece at h
  repeat' split at h
  all_goals try (cases h; done)
  obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  exact cPiece_agrees h1

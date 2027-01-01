-- uses: DiffTable Steps
/-! ## Writing it
`Here f i j s`: `i` and `j` lines have been passed, the way `s` is still to go, and its marks are in `f` -/
structure Here (A B : List Line) (f : Buf) (i j : Nat) (s : List Step) : Prop where
  marks : ∃ pa pb, f = pa ++ (marksA s ++ (pb ++ marksB s)) ∧ pa.length = i ∧ pb.length = j
  gone : old s = A.drop i
  come : new s = B.drop j
  leA : i ≤ A.length
  leB : j ≤ B.length
theorem drop_app {X u v : List Line} {i : Nat} (h : u ++ v = X.drop i) (hi : i ≤ X.length) : v = X.drop (i + u.length) ∧ i + u.length ≤ X.length ∧ u = (X.drop i).take u.length := by
  have := congrArg List.length h; simp at this
  exact ⟨by rw [← List.drop_drop, ← h]; simp, by omega, by rw [← h]; simp⟩
theorem Here.app {A B f} (p : List Step) : ∀ {i j r}, Here A B f i j (p ++ r) → Here A B f (i + (old p).length) (j + (new p).length) r := by
  induction p with
  | nil => intro i j r h; exact h
  | cons c p ih =>
    intro i j r h
    obtain ⟨⟨pa, pb, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
    cases c with
    | keep l m =>
      have a1 := drop_app (u := [l]) h4 h6; have a2 := drop_app (u := [m]) h5 h7
      have := ih (i := i + 1) (j := j + 1) (r := r) ⟨⟨pa ++ [0], pb ++ [0], by rw [h1]; simp [marksA, marksB], by simp [h2], by simp [h3]⟩, a1.1, a2.1, a1.2.1, a2.2.1⟩
      rw [show i + (old (.keep l m :: p)).length = i + 1 + (old p).length by simp [old]; omega, show j + (new (.keep l m :: p)).length = j + 1 + (new p).length by simp [new]; omega]; exact this
    | swap d a =>
      have a1 := drop_app (u := d) h4 h6; have a2 := drop_app (u := a) h5 h7
      have := ih (i := i + d.length) (j := j + a.length) (r := r) ⟨⟨pa ++ List.replicate d.length 1, pb ++ List.replicate a.length 1, by rw [h1]; simp [marksA, marksB], by simp [h2], by simp [h3]⟩, a1.1, a2.1, a1.2.1, a2.2.1⟩
      rw [show i + (old (.swap d a :: p)).length = i + d.length + (old p).length by simp [old]; omega, show j + (new (.swap d a :: p)).length = j + a.length + (new p).length by simp [new]; omega]; exact this
/-- the marks that are read at this place -/
theorem Here.getA {A B f i j s} (h : Here A B f i j s) (t : Nat) (ht : t < (old s).length) : f.getD (i + t) 0 = (marksA s).getD t 0 := by
  obtain ⟨pa, pb, h1, h2, h3⟩ := h.marks
  rw [h1, getD_right _ _ _ (by omega), show i + t - pa.length = t by omega, getD_left _ _ _ (by rw [marksA_len]; exact ht)]
theorem Here.lens {A B f i j s} (h : Here A B f i j s) : i + (old s).length = A.length ∧ j + (new s).length = B.length := by
  have h1 := congrArg List.length h.gone; have h2 := congrArg List.length h.come; have := h.leA; have := h.leB; simp at h1 h2; omega
theorem Here.getB {A B f i j s} (h : Here A B f i j s) (t : Nat) : f.getD (A.length + j + t) 0 = (marksB s).getD t 0 := by
  obtain ⟨pa, pb, h1, h2, h3⟩ := h.marks
  have := h.lens; have la := marksA_len s
  rw [h1, getD_right _ _ _ (by omega), getD_right _ _ _ (by omega), getD_right _ _ _ (by omega)]; congr 1; omega
/-- behind a change there is a line that stays, or the end -/
def apart : List Step → Prop
  | [] => True
  | .keep _ _ :: s => apart s
  | .swap _ _ :: s => (s = [] ∨ ∃ l m t, s = .keep l m :: t) ∧ apart s
theorem tidy.apart {s} (h : tidy s) : apart s := by induction s with | nil => trivial | cons c s ih => cases c with | keep l m => exact ih h | swap d a => exact ⟨h.2.1, ih h.2.2⟩
theorem apart.right {p r} (h : apart (p ++ r)) : apart r := by induction p with | nil => exact h | cons c p ih => cases c with | keep l m => exact ih h | swap d a => exact ih h.2
theorem apart.left {p r} (h : apart (p ++ r)) : apart p := by
  induction p with
  | nil => trivial
  | cons c p ih => cases c with
    | keep l m => exact ih h
    | swap d a =>
      refine ⟨?_, ih h.2⟩
      cases p with
      | nil => exact .inl rfl
      | cons c p => rcases h.1 with q | ⟨l, m, t, q⟩; cases q; simp at q; exact .inr ⟨l, m, p, by rw [q.1]⟩
theorem tidy.right {p r} (h : tidy (p ++ r)) : tidy r := by induction p with | nil => exact h | cons c p ih => cases c with | keep l m => exact ih h | swap d a => exact ih h.2.2
def run (s : List Step) : List Step := s.takeWhile Step.stays
def later (s : List Step) : List Step := s.dropWhile Step.stays
theorem run_keep (l m s) : run (.keep l m :: s) = .keep l m :: run s := rfl
theorem run_swap (d a s) : run (.swap d a :: s) = [] := rfl
theorem later_keep (l m s) : later (.keep l m :: s) = later s := rfl
theorem later_swap (d a s) : later (.swap d a :: s) = .swap d a :: s := rfl
theorem run_later (s) : run s ++ later s = s := List.takeWhile_append_dropWhile
theorem run_len (s) : (old (run s)).length = (run s).length ∧ (new (run s)).length = (run s).length := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons c s ih => cases c with
    | keep l m => rw [run_keep]; simp [old, new]; exact ih
    | swap d a => exact ⟨rfl, rfl⟩
/-- what is behind the lines that stay: nothing, or a change -/
theorem later_is (s) (h : tidy s) : later s = [] ∨ ∃ d a t, later s = .swap d a :: t ∧ (d ≠ [] ∨ a ≠ []) ∧ (t = [] ∨ ∃ l m t', t = .keep l m :: t') ∧ tidy t := by
  induction s with
  | nil => exact .inl rfl
  | cons c s ih => cases c with
    | keep l m => rw [later_keep]; exact ih h
    | swap d a => exact .inr ⟨d, a, s, rfl, h.1, h.2.1, h.2.2⟩
theorem Here.later {A B f i j s} (h : Here A B f i j s) : Here A B f (i + (run s).length) (j + (run s).length) (later s) := by
  have : Here A B f i j (run s ++ _root_.later s) := by rw [run_later]; exact h
  have := this.app; rwa [(run_len s).1, (run_len s).2] at this
theorem kept_eq {A B f} (hf : A.length + B.length < 2 ^ 33) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (s : List Step) : ∀ (n : Nat) (i j : UInt64), Here A B f i.toNat j.toNat s → tidy s → s.length < n → (kept n f a b i j).toNat = i.toNat + (run s).length := by
  induction s with
  | nil =>
    intro n i j h _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have := h.lens; simp [old] at this
    rw [kept, if_neg (by simp [lt64, ha, this])]; rfl
  | cons c s ih =>
    intro n i j h ht hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hl := h.lens
    have g1 := h.getA 0; have g2 := h.getB 0
    have ra : bget f i = f.getD (i.toNat + 0) 0 := rfl
    have aj : (a + j).toNat = A.length + j.toNat := by rw [add_nat _ _ (by omega), ha]
    have rb : bget f (a + j) = f.getD (A.length + j.toNat + 0) 0 := by show f.getD (a + j).toNat 0 = _; rw [aj]; rfl
    cases c with
    | keep l m =>
      simp only [old, new, List.length_cons] at hl
      have e1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have e2 : (j + 1).toNat = j.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      rw [kept, ra, rb, g1 (by simp [old]), g2, if_pos (by simp [marksA, marksB, lt64, ha, hb]; omega)]
      have := ih n (i + 1) (j + 1) (by rw [e1, e2]; exact h.app (p := [.keep l m])) ht (by simpa using hn)
      rw [this, e1, run_keep, List.length_cons]; omega
    | swap d c =>
      rw [kept, if_neg, run_swap]; rfl
      intro q
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
      rcases ht.1 with r | r
      · obtain ⟨u, d, rfl⟩ := List.exists_cons_of_ne_nil r
        have := q.1.2; rw [ra, g1 (by simp [old])] at this; simp [marksA, List.replicate_succ] at this
      · obtain ⟨u, d, rfl⟩ := List.exists_cons_of_ne_nil r
        have := q.2; rw [rb, g2] at this; simp [marksB, List.replicate_succ] at this
theorem past_eq {f : Buf} (m : Nat) : ∀ (n : Nat) (i e : UInt64), (∀ t, t < m → f.getD (i.toNat + t) 0 = 1) → i.toNat + m ≤ e.toNat → (i.toNat + m = e.toNat ∨ f.getD (i.toNat + m) 0 = 0) → e.toNat < 2 ^ 60 → m < n → (past n f i e).toNat = i.toNat + m := by
  induction m with
  | zero =>
    intro n i e _ h1 h2 _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [past, if_neg]; rfl
    intro q; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt64] at q
    rcases h2 with h2 | h2
    · omega
    · have := q.2; rw [show bget f i = f.getD (i.toNat + 0) 0 from rfl, h2] at this; cases this
  | succ m ih =>
    intro n i e h h1 h2 he hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have e1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [past, if_pos (by rw [show bget f i = f.getD (i.toNat + 0) 0 from rfl, h 0 (by omega)]; simp [lt64]; omega)]
    rw [ih n (i + 1) e (fun t ht => by rw [e1, show i.toNat + 1 + t = i.toNat + (t + 1) by omega]; exact h _ (by omega)) (by omega) (by rw [e1, show i.toNat + 1 + m = i.toNat + (m + 1) by omega]; exact h2) he (by omega), e1]; omega
theorem rep_get (n t : Nat) (s : List UInt64) : t < n → (List.replicate n 1 ++ s).getD t 0 = 1 := fun h => by rw [getD_left _ _ _ (by simpa using h)]; simp [List.getD_eq_getElem?_getD, h]
/-- behind both parts of a change -/
theorem Here.change {A B f i j d c s} (h : Here A B f i j (.swap d c :: s)) (hs : s = [] ∨ ∃ l m t, s = .keep l m :: t) (hf : A.length + B.length < 2 ^ 33) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) {i' j' : UInt64} (hi : i'.toNat = i) (hj : j'.toNat = j) (n : Nat) (hn : 2 ^ 33 < n) :
    (past n f i' a).toNat = i + d.length ∧ (past n f (a + j') (a + b) - a).toNat = j + c.length := by
  have hl := h.lens; simp only [old, new, List.length_append] at hl
  have ab : (a + b).toNat = A.length + B.length := by rw [add_nat _ _ (by omega), ha, hb]
  have aj : (a + j').toNat = A.length + j := by rw [add_nat _ _ (by omega), ha, hj]
  constructor
  · rw [past_eq d.length n i' a, hi]
    · intro t ht; rw [hi, h.getA t (by simp [old]; omega)]; exact rep_get _ _ _ ht
    · omega
    · rw [hi, ha]
      rcases hs with rfl | ⟨l, m, t, rfl⟩
      · simp [old] at hl; exact .inl hl.1
      · right; rw [h.getA d.length (by simp [old]), marksA, getD_right _ _ _ (by simp)]; simp [marksA]
    · omega
    · omega
  · have := past_eq (f := f) c.length n (a + j') (a + b) (fun t ht => by rw [aj, h.getB t]; exact rep_get _ _ _ ht) (by omega) (by
      rw [aj, ab]
      rcases hs with rfl | ⟨l, m, t, rfl⟩
      · simp [new] at hl; exact .inl (by omega)
      · right; rw [h.getB c.length, marksB, getD_right _ _ _ (by simp)]; simp [marksB]) (by omega) (by omega)
    rw [sub_nat _ _ (by omega), this, aj, ha]; omega
/-! ### Lines -/
theorem oneLine_eq {x p k L} (h : Starts x p k L) (t : Nat) (ht : t < L.length) (c s u : UInt64) (hu : u.toNat = k + t) (hk : k + t < 2 ^ 40) (o : List UInt8) :
    oneLine x p c s u o = o ++ shown ([c.toUInt8] ++ if s == 1 then [32] else []) L[t] := by
  obtain ⟨g1, g2⟩ := h t ht
  have e1 : (u + 1).toNat = k + t + 1 := by rw [add_nat _ _ (by simp; omega), hu]; rfl
  have r1 : bget p u = p.getD (k + t) 0 := by rw [← hu]; rfl
  have r2 : bget p (u + 1) = p.getD (k + t + 1) 0 := by rw [← e1]; rfl
  simp only [oneLine, r1, r2, copy_all g1]
  have lastB : (rd x (p.getD (k + t + 1) 0 - 1) == 10) = decide (L[t].getLast? = some 10) := by
    obtain ⟨u, b, hb⟩ : ∃ u b, L[t] = u ++ [b] := ⟨_, _, (List.dropLast_concat_getLast g2).symm⟩
    rw [hb] at g1 ⊢
    rw [g1.snoc.2.1, List.getLast?_concat, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, eqn _ _ (by decide)]; exact Iff.rfl
  rw [lastB, shown]
  by_cases q : L[t].getLast? = some 10
  · rw [if_pos (by simpa using q), if_pos q]; split <;> simp [put]
  · rw [if_neg (by simpa using q), if_neg q, say_eq, say_eq, say_eq, say_eq]
    have : noNewline = unpack 8 0x206f4e205c0a ++ (unpack 8 0x20656e696c77656e ++ (unpack 8 0x6f20646e65207461 ++ unpack 8 0x0a656c69662066)) := by decide
    rw [this]; split <;> simp [put]
theorem someLines_eq {x p k L} (h : Starts x p k L) (c s : UInt64) (hk : k + L.length < 2 ^ 40) (m : Nat) : ∀ (n t : Nat) (u e : UInt64) (o : List UInt8), u.toNat = k + t → e.toNat = k + t + m → t + m ≤ L.length → m < n →
    someLines n x p c s u e o = o ++ ((L.drop t).take m).flatMap (shown ([c.toUInt8] ++ if s == 1 then [32] else [])) := by
  induction m with
  | zero =>
    intro n t u e o hu he _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [someLines, if_neg (by rw [lt64]; omega)]; simp
  | succ m ih =>
    intro n t u e o hu he ht hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [someLines, if_pos (by rw [lt64]; omega), oneLine_eq h t (by omega) c s u hu (by omega), ih n (t + 1) (u + 1) e _ (by rw [add_nat _ _ (by simp; omega), hu]; rfl) (by omega) (by omega) (by omega)]
    rw [List.drop_eq_getElem_cons (show t < L.length by omega), List.take_succ_cons]; simp
theorem range_eq (x : List UInt8) {i e : UInt64} {I n : Nat} (hi : i.toNat = I) (he : e.toNat = I + n) (h : I + n < 2 ^ 60) (o : List UInt8) : range x i e o = o ++ lineRange I n := by
  have i1 : (i + 1).toNat = I + 1 := by rw [add_nat _ _ (by simp; omega), hi]; rfl
  rw [range, lineRange]
  by_cases q : n ≤ 1
  · rw [if_pos (by rw [UInt64.le_iff_toNat_le]; omega), if_pos q, dec20, he]
  · rw [if_neg (by rw [UInt64.le_iff_toNat_le]; omega), if_neg q, dec20, dec20, he, i1]; simp [put]
theorem range2_eq (x : List UInt8) {i e : UInt64} {I n : Nat} (hi : i.toNat = I) (he : e.toNat = I + n) (h : I + n < 2 ^ 60) (o : List UInt8) : range2 x i e o = o ++ unifiedRange I n := by
  have i1 : (i + 1).toNat = I + 1 := by rw [add_nat _ _ (by simp; omega), hi]; rfl
  have c1 : (e == i + 1) = decide (n = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; omega
  have c2 : (e == i) = decide (n = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; omega
  rw [range2, unifiedRange, c1, c2]
  by_cases q : n = 1
  · rw [if_pos (by simpa using q), if_pos q, dec20, he, q]
  · rw [if_neg (by simpa using q), if_neg q, dec20, dec20, sub_nat _ _ (by omega), he, hi, show I + n - I = n by omega]
    by_cases z : n = 0
    · simp [z, hi, put]
    · simp [z, i1, put]
/-! ## The two forms -/
theorem normalForm_run (s : List Step) : ∀ i j, normalForm i j s = normalForm (i + (run s).length) (j + (run s).length) (later s) := by
  induction s with
  | nil => intro i j; rfl
  | cons c s ih => intro i j; cases c with
    | swap d a => rw [run_swap, later_swap]; rfl
    | keep l m => rw [normalForm, ih, run_keep, later_keep, List.length_cons]; congr 1 <;> omega
theorem later_len (s) : (run s).length + (later s).length = s.length := by rw [← List.length_append, run_later]
theorem Here.done {A B f i j} (h : Here A B f i j []) : i = A.length ∧ j = B.length := h.lens
/-- the end is where nothing is to go -/
theorem Here.atEnd {A B f i j s} (h : Here A B f i j s) (ht : s = [] ∨ ∃ d a t, s = .swap d a :: t ∧ (d ≠ [] ∨ a ≠ [])) : s = [] ↔ i = A.length ∧ j = B.length := by
  refine ⟨fun q => by subst q; exact h.done, fun q => ?_⟩
  rcases ht with r | ⟨d, a, t, rfl, r⟩
  · exact r
  · have := h.lens; simp only [old, new, List.length_append] at this
    rcases r with r | r <;> have := List.length_pos_iff.2 r <;> omega
theorem frontA : ([(60 : UInt64).toUInt8] ++ if (1 : UInt64) == 1 then [32] else []) = text "< " := by decide
theorem frontB : ([(62 : UInt64).toUInt8] ++ if (1 : UInt64) == 1 then [32] else []) = text "> " := by decide
theorem normal_eq {x p A B f} (hb' : Lines x p A B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (n : Nat) : ∀ (i j : UInt64) (s : List Step) (o : List UInt8), Here A B f i.toNat j.toNat s → tidy s → s.length < n → s.length < 2 ^ 34 →
    normal n x p f a b i j o = o ++ normalForm i.toNat j.toNat s := by
  have hf := hb'.few
  induction n with
  | zero => intro i j s o _ _ h; omega
  | succ n ih =>
    intro i j s o h ht hn hs
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [normal, ← hN, normalForm_run]
    generalize hi1 : kept N f a b i j = i1
    generalize hj1 : j + (i1 - i) = j1
    generalize hi2 : past N f i1 a = i2
    generalize hj2 : past N f (a + j1) (a + b) - a = j2
    have k := kept_eq hf ha hb s N i j h ht (by omega)
    have hl := h.later
    have ll := later_len s
    have li := later_is s ht
    have le := hl.lens
    have e1 : i1.toNat = i.toNat + (run s).length := by rw [← hi1]; exact k
    rw [hi1] at k
    have e2 : j1.toNat = j.toNat + (run s).length := by
      rw [← hj1, add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega)]; omega
    have aj : (a + j1).toNat = A.length + j1.toNat := by rw [add_nat _ _ (by omega), ha]
    have ab : (a + b).toNat = A.length + B.length := by rw [add_nat _ _ (by omega), ha, hb]
    rw [← e1, ← e2] at hl ⊢
    generalize later s = r at *
    have hi : (i1 == i2) = decide (i1.toNat = i2.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
    have hj : (j1 == j2) = decide (j1.toNat = j2.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
    rcases li with rfl | ⟨d, c, t, rfl, h1, h2, h3⟩
    · have q := hl.done
      have f1 : i2.toNat = i1.toNat := by rw [← hi2]; exact past_eq (f := f) 0 N i1 a (fun t h => by omega) (by omega) (.inl (by omega)) (by omega) (by omega)
      have f2 : j2.toNat = j1.toNat := by
        have := past_eq (f := f) 0 N (a + j1) (a + b) (fun t h => by omega) (by omega) (.inl (by omega)) (by omega) (by omega)
        rw [← hj2, sub_nat _ _ (by omega), this, aj, ha]; omega
      rw [hi, hj, f1, f2]; simp [normalForm]
    · obtain ⟨f1, f2⟩ := hl.change h2 hf ha hb rfl rfl N (by omega)
      rw [hi2] at f1; rw [hj2] at f2
      simp only [old, new, List.length_append] at le
      have lp : 0 < d.length ∨ 0 < c.length := h1.imp List.length_pos_iff.2 List.length_pos_iff.2
      have d0 : d = [] ↔ d.length = 0 := List.length_eq_zero_iff.symm
      have c0 : c = [] ↔ c.length = 0 := List.length_eq_zero_iff.symm
      have dA : (A.drop i1.toNat).take d.length = d := (drop_app hl.gone hl.leA).2.2.symm
      have dB : (B.drop j1.toNat).take c.length = c := (drop_app hl.come hl.leB).2.2.symm
      have a1 : (a + 1 + j1).toNat = A.length + 1 + j1.toNat := by rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl
      have a2 : (a + 1 + j2).toNat = A.length + 1 + j2.toNat := by rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl
      rw [if_neg (by rw [hi, hj]; simp; omega)]
      extract_lets o1 o2 o3 o4 o5
      have r5 : someLines N x p 62 1 (a + 1 + j1) (a + 1 + j2) o5 = o5 ++ c.flatMap (shown (text "> ")) := by
        rw [someLines_eq hb'.two 62 1 (by omega) c.length N j1.toNat _ _ o5 a1 (by omega) (by omega) (by omega), dB, frontB]
      have r4 : o4 = o3 ++ d.flatMap (shown (text "< ")) := by
        show someLines N x p 60 1 i1 i2 o3 = _
        rw [someLines_eq hb'.one 60 1 (by omega) d.length N i1.toNat _ _ o3 (by omega) (by omega) (by omega) (by omega), dA, frontA]
      have r1 : o1 = o ++ lineRange i1.toNat d.length := range_eq x rfl f1 (by omega) o
      have r3 : range x j1 j2 o2 = o2 ++ lineRange j1.toNat c.length := range_eq x rfl f2 (by omega) o2
      have say3 : ∀ o, say 8 x 0x0a2d2d2d o = o ++ text "---\n" := fun o => by rw [say_eq]; congr 1
      have hh := hl.app (p := [.swap d c]) (r := t)
      simp only [old, new, List.append_nil] at hh
      rw [ih i2 j2 t _ (by rw [f1, f2]; exact hh) h3 (by simp at ll; omega) (by simp at ll; omega), r5, normalForm, f1, f2]
      show (if i1 == i2 || j1 == j2 then o4 else say 8 x 0x0a2d2d2d o4) ++ _ ++ _ = _
      rw [say3, r4]
      show (if i1 == i2 || j1 == j2 then put (range x j1 j2 o2) 10 ++ _ else put (range x j1 j2 o2) 10 ++ _ ++ _) ++ _ ++ _ = _
      rw [r3]
      have r2 : o2 = o ++ lineRange i1.toNat d.length ++ [if d = [] then 97 else if c = [] then 100 else 99] := by
        show put o1 _ = _
        rw [r1, hi, hj, f1, f2]; simp only [put, d0, c0, decide_eq_true_eq]
        by_cases q1 : d.length = 0
        · simp [q1]
        · by_cases q2 : c.length = 0 <;> simp [q1, q2]
      rw [r2, hi, hj, f1, f2]
      by_cases q1 : d.length = 0
      · simp [q1, d0, put]
      · by_cases q2 : c.length = 0 <;> simp [q1, q2, d0, c0, put]
/-! ### The forms for `ed` -/
theorem seg_len {x : List UInt8} {s e : UInt64} {l : List UInt8} (h : Seg x s e l) : s.toNat + l.length = e.toNat := h.2.2.1
theorem lone_eq {x p k L} (h : Starts x p k L) (t : Nat) (ht : t < L.length) (u : UInt64) (hu : u.toNat = k + t) (hk : k + t < 2 ^ 40) :
    (lone x p u == 1) = decide (L[t] = [46] ∨ L[t] = [46, 10]) := by
  obtain ⟨g1, g2⟩ := h t ht
  have e1 : (u + 1).toNat = k + t + 1 := by rw [add_nat _ _ (by simp; omega), hu]; rfl
  have r1 : bget p u = p.getD (k + t) 0 := by rw [← hu]; rfl
  have r2 : bget p (u + 1) = p.getD (k + t + 1) 0 := by rw [← e1]; rfl
  simp only [lone, r1, r2]
  generalize p.getD (k + t) 0 = s at g1 ⊢
  generalize p.getD (k + t + 1) 0 = e at g1 ⊢
  have len := seg_len g1
  have hx := g1.1
  have le := g1.2.2.2
  have s1 : (s + 1).toNat = s.toNat + 1 := by
    have := List.length_pos_iff.2 g2; rw [add_nat _ _ (by simp; omega)]; rfl
  have eq : ∀ a : UInt64, (e == a) = decide (e.toNat = a.toNat) := fun a => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
  obtain ⟨c, r, hl⟩ : ∃ c r, L[t] = c :: r := by
    cases q : L[t] with
    | nil => exact absurd q g2
    | cons c r => exact ⟨c, r, rfl⟩
  rw [hl] at g1 len ⊢
  obtain ⟨_, h1, h2, _⟩ := g1.cons
  have ten : ∀ (a : UInt8) (k : UInt64) (d : UInt8), d.toUInt64 = k → (a.toUInt64 == k) = decide (a = d) := fun a k d q => by rw [← q, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, u8c]
  rw [h1, ten c 46 46 rfl]
  cases r with
  | nil =>
    have : e.toNat = (s + 1).toNat := by simp at len; omega
    simp only [eq, this, decide_true, Bool.true_or, Bool.and_true, List.cons.injEq, and_true, reduceCtorEq, and_false, or_false]
    by_cases q : c = 46 <;> simp [q]
  | cons d r =>
    obtain ⟨_, h3, _⟩ := h2.cons
    have s2 : (s + 2).toNat = s.toNat + 2 := by
      have e2 : s + 2 = s + 1 + 1 := by rw [UInt64.add_assoc]; rfl
      simp at len; rw [e2, add_nat _ _ (by rw [s1]; simp; omega), s1]; rfl
    have n1 : ¬ e.toNat = (s + 1).toNat := by simp at len; omega
    rw [h3, ten d 10 10 rfl, eq, eq, decide_eq_false n1, Bool.false_or]
    have n2 : (e.toNat = (s + 2).toNat) = (r = []) := by
      simp at len; rw [s2]; exact propext ⟨fun q => List.eq_nil_of_length_eq_zero (by omega), fun q => by subst q; simp at len; omega⟩
    simp only [n2]
    by_cases q : c = 46 <;> by_cases q2 : d = 10 <;> cases r <;> simp [q, q2]
theorem bare_eq {x p k L} (h : Starts x p k L) (t : Nat) (ht : t < L.length) (u : UInt64) (hu : u.toNat = k + t) (hk : k + t < 2 ^ 40) (o : List UInt8) :
    bare x p u o = o ++ whole L[t] := by
  obtain ⟨g1, g2⟩ := h t ht
  have e1 : (u + 1).toNat = k + t + 1 := by rw [add_nat _ _ (by simp; omega), hu]; rfl
  have r1 : bget p u = p.getD (k + t) 0 := by rw [← hu]; rfl
  have r2 : bget p (u + 1) = p.getD (k + t + 1) 0 := by rw [← e1]; rfl
  simp only [bare, r1, r2, copy_all g1]
  have lastB : (rd x (p.getD (k + t + 1) 0 - 1) == 10) = decide (L[t].getLast? = some 10) := by
    obtain ⟨u, b, hb⟩ : ∃ u b, L[t] = u ++ [b] := ⟨_, _, (List.dropLast_concat_getLast g2).symm⟩
    rw [hb] at g1 ⊢
    rw [g1.snoc.2.1, List.getLast?_concat, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, eqn _ _ (by decide)]; exact Iff.rfl
  rw [lastB, whole]
  by_cases q : L[t].getLast? = some 10
  · rw [if_pos (by simpa using q), if_pos q]
  · rw [if_neg (by simpa using q), if_neg q]; simp [put]
theorem bares_eq {x p k L} (h : Starts x p k L) (hk : k + L.length < 2 ^ 40) (m : Nat) : ∀ (n t : Nat) (u e : UInt64) (o : List UInt8), u.toNat = k + t → e.toNat = k + t + m → t + m ≤ L.length → m < n →
    bares n x p u e o = o ++ ((L.drop t).take m).flatMap whole := by
  induction m with
  | zero =>
    intro n t u e o hu he _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [bares, if_neg (by rw [lt64]; omega)]; simp
  | succ m ih =>
    intro n t u e o hu he ht hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [bares, if_pos (by rw [lt64]; omega), bare_eq h t (by omega) u hu (by omega), ih n (t + 1) (u + 1) e _ (by rw [add_nat _ _ (by simp; omega), hu]; rfl) (by omega) (by omega) (by omega)]
    rw [List.drop_eq_getElem_cons (show t < L.length by omega), List.take_succ_cons]; simp
theorem edLines_eq {x p k L} (h : Starts x p k L) (hk : k + L.length < 2 ^ 40) (m : Nat) : ∀ (n t : Nat) (u e : UInt64) (o : List UInt8), u.toNat = k + t → e.toNat = k + t + m → t + m ≤ L.length → m < n →
    edLines n x p u e o = o ++ edText ((L.drop t).take m) := by
  induction m with
  | zero =>
    intro n t u e o hu he _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [edLines, if_neg (by rw [lt64]; omega), List.take_zero, edText]; simp [put, show text ".\n" = [46, 10] by decide]
  | succ m ih =>
    intro n t u e o hu he ht hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have u1 : (u + 1).toNat = k + (t + 1) := by rw [add_nat _ _ (by simp; omega), hu]; rfl
    have more : (u + 1 < e) = (0 < m) := by rw [lt64, u1, he]; exact propext (by omega)
    have dots : ∀ o, say 8 x 0x0a2f2f (say 8 x 0x2e2f730a2e0a2e2e o) = o ++ text "..\n.\ns/.//\n" := fun o => by
      rw [say_eq, say_eq, List.append_assoc]; congr 1
    have ay : ∀ o, say 8 x 0x0a61 o = o ++ text "a\n" := fun o => by rw [say_eq]; congr 1
    rw [edLines, if_pos (by rw [lt64]; omega), lone_eq h t (by omega) u hu (by omega), List.drop_eq_getElem_cons (show t < L.length by omega), List.take_succ_cons, edText]
    simp only [decide_eq_true_eq]
    by_cases q : L[t] = [46] ∨ L[t] = [46, 10]
    · rw [if_pos q, if_pos q]
      simp only [more, dots, ay]
      have em : ((L.drop (t + 1)).take m = []) = (m = 0) := by
        rw [List.take_eq_nil_iff, List.drop_eq_nil_iff]; exact propext ⟨fun h => h.elim id (fun h => by omega), .inl⟩
      simp only [em]
      by_cases z : m = 0
      · subst z; simp
      · rw [if_pos (by omega), if_neg z, ih n (t + 1) (u + 1) e _ u1 (by omega) (by omega) (by omega)]; simp
    · rw [if_neg q, if_neg q, bare_eq h t (by omega) u hu (by omega), ih n (t + 1) (u + 1) e _ u1 (by omega) (by omega) (by omega), List.append_assoc]
theorem letter_eq {i1 i2 j1 j2 : UInt64} {d c : List Line} (f1 : i2.toNat = i1.toNat + d.length) (f2 : j2.toNat = j1.toNat + c.length) : (letter i1 i2 j1 j2).toUInt8 = letterOf d c := by
  have hi : (i1 == i2) = decide (d = []) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← List.length_eq_zero_iff]; omega
  have hj : (j1 == j2) = decide (c = []) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← List.length_eq_zero_iff]; omega
  simp only [letter, letterOf, hi, hj, decide_eq_true_eq]
  split; rfl; split <;> rfl
theorem edForm_run (s : List Step) : ∀ i, edForm i s = edForm (i + (run s).length) (later s) ∧ forwardForm i s = forwardForm (i + (run s).length) (later s) := by
  induction s with
  | nil => intro i; exact ⟨rfl, rfl⟩
  | cons c s ih => intro i; cases c with
    | swap d a => exact ⟨rfl, rfl⟩
    | keep l m =>
      rw [run_keep, later_keep, List.length_cons, edForm, forwardForm, show i + ((run s).length + 1) = i + 1 + (run s).length by omega]; exact ih (i + 1)
theorem spaced_eq (x : List UInt8) {i e : UInt64} {I n : Nat} (hi : i.toNat = I) (he : e.toNat = I + n) (h : I + n < 2 ^ 60) (o : List UInt8) : spaced x i e o = o ++ spacedRange I n := by
  have i1 : (i + 1).toNat = I + 1 := by rw [add_nat _ _ (by simp; omega), hi]; rfl
  rw [spaced, spacedRange]
  by_cases q : n ≤ 1
  · rw [if_pos (by rw [UInt64.le_iff_toNat_le]; omega), if_pos q, dec20, he]
  · rw [if_neg (by rw [UInt64.le_iff_toNat_le]; omega), if_neg q, dec20, dec20, he, i1]; simp [put]
/-- what both loops know about the next change: where it is, and what is behind it -/
theorem nextChange {A B : List Line} {f : Buf} (hf : A.length + B.length < 2 ^ 33) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (i j : UInt64) (s : List Step) (h : Here A B f i.toNat j.toNat s) (ht : tidy s) (hs : s.length < 2 ^ 34)
    (i1 j1 i2 j2 : UInt64) (hi1 : i1 = kept 1099511627776 f a b i j) (hj1 : j1 = j + (i1 - i)) (hi2 : i2 = past 1099511627776 f i1 a) (hj2 : j2 = past 1099511627776 f (a + j1) (a + b) - a) :
    i1.toNat = i.toNat + (run s).length ∧
    ((later s = [] ∧ (i1 == i2 && j1 == j2) = true) ∨ ∃ d c t, later s = .swap d c :: t ∧ (i1 == i2 && j1 == j2) = false ∧ i2.toNat = i1.toNat + d.length ∧ j2.toNat = j1.toNat + c.length ∧ Here A B f i2.toNat j2.toNat t ∧ tidy t ∧ t.length < s.length ∧
      (A.drop i1.toNat).take d.length = d ∧ (B.drop j1.toNat).take c.length = c ∧ i1.toNat + d.length ≤ A.length ∧ j1.toNat + c.length ≤ B.length ∧ (a + 1 + j1).toNat = A.length + 1 + j1.toNat ∧ (a + 1 + j2).toNat = A.length + 1 + j2.toNat) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
  rw [← hN] at hi1 hi2 hj2
  have k := kept_eq hf ha hb s N i j h ht (by omega)
  have hl := h.later
  have ll := later_len s
  have li := later_is s ht
  have le := hl.lens
  have e1 : i1.toNat = i.toNat + (run s).length := by rw [hi1]; exact k
  rw [← hi1] at k
  have e2 : j1.toNat = j.toNat + (run s).length := by
    rw [hj1, add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega)]; omega
  have aj : (a + j1).toNat = A.length + j1.toNat := by rw [add_nat _ _ (by omega), ha]
  have ab : (a + b).toNat = A.length + B.length := by rw [add_nat _ _ (by omega), ha, hb]
  refine ⟨e1, ?_⟩
  rw [← e1, ← e2] at hl
  generalize later s = r at *
  have hi : (i1 == i2) = decide (i1.toNat = i2.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
  have hj : (j1 == j2) = decide (j1.toNat = j2.toNat) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
  rcases li with rfl | ⟨d, c, t, rfl, h1, h2, h3⟩
  · refine .inl ⟨rfl, ?_⟩
    have q := hl.done
    have f1 : i2.toNat = i1.toNat := by rw [hi2]; exact past_eq (f := f) 0 N i1 a (fun t h => by omega) (by omega) (.inl (by omega)) (by omega) (by omega)
    have f2 : j2.toNat = j1.toNat := by
      have := past_eq (f := f) 0 N (a + j1) (a + b) (fun t h => by omega) (by omega) (.inl (by omega)) (by omega) (by omega)
      rw [hj2, sub_nat _ _ (by omega), this, aj, ha]; omega
    rw [hi, hj, f1, f2]; simp
  · obtain ⟨f1, f2⟩ := hl.change h2 hf ha hb rfl rfl N (by omega)
    rw [← hi2] at f1; rw [← hj2] at f2
    simp only [old, new, List.length_append] at le
    have lp : 0 < d.length ∨ 0 < c.length := h1.imp List.length_pos_iff.2 List.length_pos_iff.2
    have hh := hl.app (p := [.swap d c]) (r := t)
    simp only [old, new, List.append_nil] at hh
    refine .inr ⟨d, c, t, rfl, by rw [hi, hj]; simp; omega, f1, f2, by rw [f1, f2]; exact hh, h3, by simp at ll; omega, (drop_app hl.gone hl.leA).2.2.symm, (drop_app hl.come hl.leB).2.2.symm, by omega, by omega, ?_, ?_⟩
    · rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl
    · rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl
theorem edScript_eq {x p A B f} (hb' : Lines x p A B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (n : Nat) : ∀ (i j : UInt64) (s : List Step) (o : List UInt8), Here A B f i.toNat j.toNat s → tidy s → s.length < n → s.length < 2 ^ 34 →
    edScript n x p f a b i j o = o ++ edForm i.toNat s := by
  have hf := hb'.few
  induction n with
  | zero => intro i j s o _ _ h; omega
  | succ n ih =>
    intro i j s o h ht hn hs
    rw [edScript, (edForm_run s _).1]
    have H := nextChange hf ha hb i j s h ht hs _ _ _ _ rfl rfl rfl rfl
    generalize kept 1099511627776 f a b i j = i1 at H ⊢
    generalize j + (i1 - i) = j1 at H ⊢
    generalize past 1099511627776 f i1 a = i2 at H ⊢
    generalize past 1099511627776 f (a + j1) (a + b) - a = j2 at H ⊢
    obtain ⟨e1, H⟩ := H
    rcases H with ⟨h1, h2⟩ | ⟨d, c, t, h1, h2, f1, f2, h3, h4, h5, dA, dB, la, lb, a1, a2⟩
    · simp [h1, h2, edForm]
    · rw [if_neg (by rw [h2]; decide), h1, edForm, ← e1]
      extract_lets o1 o2
      have r1 : o1 = o ++ edForm (i1.toNat + d.length) t := by
        show edScript n x p f a b i2 j2 o = _
        rw [ih i2 j2 t o h3 h4 (by omega) (by omega), f1]
      have r2 : o2 = o1 ++ lineRange i1.toNat d.length ++ [letterOf d c] ++ [10] := by
        show put (put (range x i1 i2 o1) (letter i1 i2 j1 j2)) 10 = _
        rw [range_eq x (n := d.length) rfl f1 (by omega)]; simp only [put, letter_eq f1 f2]; rfl
      have hj : (j1 == j2) = decide (c = []) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← List.length_eq_zero_iff]; omega
      simp only [hj, decide_eq_true_eq]
      by_cases q : c = []
      · rw [if_pos q, if_pos q, r2, r1]; simp
      · rw [if_neg q, if_neg q, edLines_eq hb'.two (by omega) c.length _ j1.toNat _ _ o2 a1 (by omega) (by omega) (by omega), dB, r2, r1]; simp
theorem forward_eq {x p A B f} (hb' : Lines x p A B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (n : Nat) : ∀ (i j : UInt64) (s : List Step) (o : List UInt8), Here A B f i.toNat j.toNat s → tidy s → s.length < n → s.length < 2 ^ 34 →
    forward n x p f a b i j o = o ++ forwardForm i.toNat s := by
  have hf := hb'.few
  induction n with
  | zero => intro i j s o _ _ h; omega
  | succ n ih =>
    intro i j s o h ht hn hs
    rw [forward, (edForm_run s _).2]
    have H := nextChange hf ha hb i j s h ht hs _ _ _ _ rfl rfl rfl rfl
    generalize kept 1099511627776 f a b i j = i1 at H ⊢
    generalize j + (i1 - i) = j1 at H ⊢
    generalize past 1099511627776 f i1 a = i2 at H ⊢
    generalize past 1099511627776 f (a + j1) (a + b) - a = j2 at H ⊢
    obtain ⟨e1, H⟩ := H
    rcases H with ⟨h1, h2⟩ | ⟨d, c, t, h1, h2, f1, f2, h3, h4, h5, dA, dB, la, lb, a1, a2⟩
    · simp [h1, h2, forwardForm]
    · rw [if_neg (by rw [h2]; decide), h1, forwardForm, ← e1]
      extract_lets o1 o2
      have r1 : o1 = o ++ [letterOf d c] ++ spacedRange i1.toNat d.length ++ [10] := by
        show put (spaced x i1 i2 (put o (letter i1 i2 j1 j2))) 10 = _
        rw [spaced_eq x (n := d.length) rfl f1 (by omega)]; simp only [put, letter_eq f1 f2]; rfl
      have hj : (j1 == j2) = decide (c = []) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← List.length_eq_zero_iff]; omega
      have r2 : o2 = o1 ++ (if c = [] then [] else c.flatMap whole ++ text ".\n") := by
        show (if (j1 == j2) = true then o1 else put (put (bares 1099511627776 x p (a + 1 + j1) (a + 1 + j2) o1) 46) 10) = _
        simp only [hj, decide_eq_true_eq]
        by_cases q : c = []
        · rw [if_pos q, if_pos q, List.append_nil]
        · rw [if_neg q, if_neg q, bares_eq hb'.two (by omega) c.length _ j1.toNat _ _ o1 a1 (by omega) (by omega) (by omega), dB]
          simp [put, show text ".\n" = [46, 10] by decide]
      rw [ih i2 j2 t o2 h3 h4 (by omega) (by omega), f1, r2, r1]; simp
/-! ### The unified form -/
theorem pieceOf_eq (c : Nat) (d a t) : pieceOf c (.swap d a :: t) = if (later t).isEmpty = true ∨ 2 * c < (run t).length then (.swap d a :: t.take (min c (run t).length), t.drop (min c (run t).length)) else
    (.swap d a :: run t ++ (pieceOf c (later t)).1, (pieceOf c (later t)).2) := by rw [pieceOf]; rfl
theorem unifiedForm_eq (c n i j : Nat) (s) : unifiedForm c (n + 1) i j s = if (later s).isEmpty then [] else
    text "@@ -" ++ unifiedRange (i + ((run s).length - c)) (old ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length ++ text " +" ++ unifiedRange (j + ((run s).length - c)) (new ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length ++ text " @@\n" ++
      ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1).flatMap Step.written ++
      unifiedForm c n (i + ((run s).length - c) + (old ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length) (j + ((run s).length - c) + (new ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length) (pieceOf c (later s)).2 := rfl
theorem run_stays (s : List Step) : ∀ c ∈ run s, c.stays = true := by
  induction s with
  | nil => intro c h; cases h
  | cons c s ih => cases c with
    | swap d a => intro c h; cases h
    | keep l m => intro c h; rw [run_keep] at h; rcases List.mem_cons.1 h with rfl | h; rfl; exact ih c h
theorem take_run (s : List Step) (k : Nat) (h : k ≤ (run s).length) : s.take k = (run s).take k := by
  conv => lhs; rw [← run_later s, List.take_append_of_le_length h]
theorem pieceEnd_eq {A B f} (hf : A.length + B.length < 2 ^ 33) {a b c : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (hc : c.toNat ≤ 2 ^ 40) (n : Nat) : ∀ (i j : UInt64) (d g : List Line) (t : List Step), Here A B f i.toNat j.toNat (.swap d g :: t) → tidy (.swap d g :: t) → t.length < n → t.length < 2 ^ 34 →
    (pieceEnd n f a b c i j).i.toNat = i.toNat + (old (pieceOf c.toNat (.swap d g :: t)).1).length ∧ (pieceEnd n f a b c i j).j.toNat = j.toNat + (new (pieceOf c.toNat (.swap d g :: t)).1).length := by
  induction n with
  | zero => intro i j d g t _ _ h; omega
  | succ n ih =>
    intro i j d g t h ht hn hs
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [pieceEnd, ← hN]
    generalize hi2 : past N f i a = i2
    generalize hj2 : past N f (a + j) (a + b) - a = j2
    generalize hi3 : kept N f a b i2 j2 = i3
    generalize hk : i3 - i2 = k
    obtain ⟨f1, f2⟩ := h.change ht.2.1 hf ha hb rfl rfl N (by omega)
    rw [hi2] at f1; rw [hj2] at f2
    have hh := h.app (p := [.swap d g]) (r := t)
    simp only [old, new, List.append_nil] at hh
    rw [← f1, ← f2] at hh
    have k1 : i3.toNat = i2.toNat + (run t).length := by rw [← hi3]; exact kept_eq hf ha hb t N i2 j2 hh ht.2.2 (by omega)
    have hl := hh.later
    have ll := later_len t
    have li := later_is t ht.2.2
    have le := hl.lens
    have k2 : k.toNat = (run t).length := by rw [← hk, sub_nat _ _ (by omega)]; omega
    have k3 : (j2 + k).toNat = j2.toNat + (run t).length := by rw [add_nat _ _ (by omega), k2]
    have k4 : (least c k).toNat = min c.toNat (run t).length := by rw [least_nat, k2]
    have c2 : (2 * c).toNat = 2 * c.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have en : (later t).isEmpty = decide (i3 = a ∧ j2 + k = b) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj, k1, k3, ha, hb]
      exact hl.atEnd (li.imp id fun ⟨d, a, t, h1, h2, _⟩ => ⟨d, a, t, h1, h2⟩)
    have cond : (i3 == a && j2 + k == b || decide (2 * c < k)) = decide ((later t).isEmpty = true ∨ 2 * c.toNat < (run t).length) := by
      rw [en, Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, lt64, c2, k2]
    rw [cond, pieceOf_eq]
    simp only [decide_eq_true_eq]
    by_cases q : (later t).isEmpty = true ∨ 2 * c.toNat < (run t).length
    · simp only [if_pos q]
      have w := stays_len (t.take (min c.toNat (run t).length)) (by
        rw [take_run _ _ (by omega)]; exact fun c hc => run_stays t c (List.mem_of_mem_take hc))
      have wl : (t.take (min c.toNat (run t).length)).length = min c.toNat (run t).length := by rw [List.length_take]; omega
      rw [old, new, List.length_append, List.length_append, w.1, w.2, wl, add_nat _ _ (by omega), add_nat _ _ (by omega), k4]; omega
    · simp only [if_neg q]
      rcases li with r | ⟨d', g', t', r, h1, h2, h3⟩
      · exact absurd (.inl (by rw [r]; rfl)) q
      · rw [← k1, ← k3, r] at hl
        have := ih i3 (j2 + k) d' g' t' hl ⟨h1, h2, h3⟩ (by rw [r] at ll; simp at ll; omega) (by rw [r] at ll; simp at ll; omega)
        simp only [← r] at this
        have rl := run_len t
        rw [this.1, this.2]; simp only [List.cons_append, old, new, old_app, new_app, List.length_append, rl.1, rl.2]; omega
theorem Here.goneOne {A B f i j l d c s} (h : Here A B f i j (.swap (l :: d) c :: s)) : Here A B f (i + 1) j (.swap d c :: s) := by
  obtain ⟨⟨pa, pb, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have a1 := drop_app (u := [l]) (v := old (.swap d c :: s)) h4 h6
  exact ⟨⟨pa ++ [1], pb, by rw [h1]; simp [marksA, marksB, List.replicate_succ], by simp [h2], h3⟩, a1.1, h5, a1.2.1, h7⟩
theorem Here.comeOne {A B f i j l d c s} (h : Here A B f i j (.swap d (l :: c) :: s)) : Here A B f i (j + 1) (.swap d c :: s) := by
  obtain ⟨⟨pa, pb, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have a1 := drop_app (u := [l]) (v := new (.swap d c :: s)) h5 h7
  exact ⟨⟨pa, pb ++ [1], by rw [h1]; simp [marksA, marksB, List.replicate_succ], h2, by simp [h3]⟩, h4, a1.1, h6, a1.2.1⟩
theorem firstOf {X : List Line} {i l t} (h : l :: t = X.drop i) : ∃ h : i < X.length, X[i] = l := by
  have hn : i < X.length := Classical.byContradiction fun q => by rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons hn] at h; cases h; exact ⟨hn, rfl⟩
theorem piece_eq {x p A B f} (hb' : Lines x p A B) {a e g : UInt64} (ha : a.toNat = A.length) (r : List Step) (q : List Step) : ∀ (n : Nat) (i j : UInt64) (o : List UInt8), Here A B f i.toNat j.toNat (q ++ r) → apart q → e.toNat = i.toNat + (old q).length → g.toNat = j.toNat + (new q).length → (old q).length + (new q).length < n →
    piece n x p f a i j e g o = o ++ q.flatMap Step.written := by
  have hf := hb'.few
  have f0 : ∀ i j s, Here A B f i j s → i + (old s).length < 2 ^ 33 ∧ j + (new s).length < 2 ^ 33 := fun i j s h => by have := h.lens; omega
  have rA : ∀ i : UInt64, bget f i = f.getD (i.toNat + 0) 0 := fun _ => rfl
  have rB : ∀ (j : UInt64), j.toNat < 2 ^ 34 → bget f (a + j) = f.getD (A.length + j.toNat + 0) 0 := fun j h => by show f.getD (a + j).toNat 0 = _; rw [add_nat _ _ (by omega), ha]; rfl
  have s1 : ∀ i : UInt64, i.toNat < 2 ^ 34 → (i + 1).toNat = i.toNat + 1 := fun i h => by rw [add_nat _ _ (by simp; omega)]; rfl
  have lineA : ∀ (i : UInt64) (l t) (c : UInt64) (o), l :: t = A.drop i.toNat → oneLine x p c 0 i o = o ++ shown [c.toUInt8] l := by
    intro i l t c o h; obtain ⟨h1, h2⟩ := firstOf h
    rw [oneLine_eq hb'.one i.toNat h1 c 0 i (by omega) (by omega), h2]; rfl
  have lineB : ∀ (j : UInt64) (l t) (c : UInt64) (o), l :: t = B.drop j.toNat → oneLine x p c 0 (a + 1 + j) o = o ++ shown [c.toUInt8] l := by
    intro i l t c o h; obtain ⟨h1, h2⟩ := firstOf h
    rw [oneLine_eq hb'.two i.toNat h1 c 0 _ (by rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl) (by omega), h2]; rfl
  induction q with
  | nil =>
    intro n i j o h _ he hg hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [old, new, List.length_nil, Nat.add_zero] at he hg
    have e1 : ¬ i < e := by rw [lt64]; omega
    have e2 : ¬ j < g := by rw [lt64]; omega
    rw [piece, if_neg (by simp [e1]), if_neg (by simp [e2]), if_neg e1]; simp
  | cons k q ih =>
    cases k with
    | keep l m =>
      intro n i j o h hq he hg hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have b := f0 _ _ _ h
      simp only [List.cons_append, old, new, List.length_cons] at he hg hn b
      have g1 := h.getA 0 (by simp [old]); have g2 := h.getB 0
      rw [piece, rA, rB _ (by omega), g1, g2, if_neg (by simp [marksA]), if_neg (by simp [marksB]), if_pos (by rw [lt64]; omega), lineA i l _ 32 o h.gone,
        ih n (i + 1) (j + 1) _ (by rw [s1 _ (by omega), s1 _ (by omega)]; exact h.app (p := [.keep l m])) hq (by rw [s1 _ (by omega)]; omega) (by rw [s1 _ (by omega)]; omega) (by omega)]
      simp [Step.written]
    | swap d c =>
      have adds : ∀ (c : List Line) (n : Nat) (i j : UInt64) (o : List UInt8), Here A B f i.toNat j.toNat (.swap [] c :: (q ++ r)) → apart (.swap [] c :: q) → e.toNat = i.toNat + (old q).length → g.toNat = j.toNat + c.length + (new q).length → (old q).length + c.length + (new q).length < n →
          piece n x p f a i j e g o = o ++ c.flatMap (shown [43]) ++ q.flatMap Step.written := by
        intro c; induction c with
        | nil => intro n i j o h hq he hg hn; rw [ih n i j o (h.app (p := [.swap [] []])) hq.2 he (by simpa using hg) (by simpa using hn)]; simp
        | cons l c ih' =>
          intro n i j o h hq he hg hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          have b := f0 _ _ _ h
          simp only [old, new, List.length_append, List.length_cons, List.nil_append] at he hg hn b
          have g2 := h.getB 0
          have no : ¬ (decide (i < e) && bget f i == 1) = true := by
            rcases hq.1 with rfl | ⟨l', m', t', rfl⟩
            · simp [old] at he; simp [lt64, he]
            · rw [rA, h.getA 0 (by simp [old])]; simp [marksA]
          rw [piece, if_neg no, rB _ (by omega), g2, if_pos (by simp [marksB, List.replicate_succ, lt64]; omega), lineB j l _ 43 o h.come,
            ih' n i (j + 1) _ (by rw [s1 _ (by omega)]; exact h.comeOne) hq he (by rw [s1 _ (by omega)]; omega) (by omega)]
          simp
      have dels : ∀ (d : List Line) (n : Nat) (i j : UInt64) (o : List UInt8), Here A B f i.toNat j.toNat (.swap d c :: (q ++ r)) → apart (.swap d c :: q) → e.toNat = i.toNat + d.length + (old q).length → g.toNat = j.toNat + c.length + (new q).length → d.length + (old q).length + c.length + (new q).length < n →
          piece n x p f a i j e g o = o ++ d.flatMap (shown [45]) ++ c.flatMap (shown [43]) ++ q.flatMap Step.written := by
        intro d; induction d with
        | nil => intro n i j o h hq he hg hn; rw [adds c n i j o h hq (by simpa using he) hg (by simpa using hn)]; simp
        | cons l d ih' =>
          intro n i j o h hq he hg hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          have b := f0 _ _ _ h
          simp only [old, new, List.length_append, List.length_cons] at he hg hn b
          rw [piece, rA, h.getA 0 (by simp [old]), if_pos (by simp [marksA, List.replicate_succ, lt64]; omega), lineA i l _ 45 o h.gone,
            ih' n (i + 1) j _ (by rw [s1 _ (by omega)]; exact h.goneOne) hq (by rw [s1 _ (by omega)]; omega) hg (by omega)]
          simp
      intro n i j o h hq he hg hn
      simp only [old, new, List.length_append] at he hg hn
      rw [dels d n i j o h hq (by omega) (by omega) (by omega)]; simp [Step.written]
theorem unified_eq {x p A B f} (hb' : Lines x p A B) {a b c : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (hc : c.toNat ≤ 2 ^ 40) (n : Nat) : ∀ (n' : Nat) (i j : UInt64) (s : List Step) (o : List UInt8), Here A B f i.toNat j.toNat s → tidy s → s.length < n → s.length < n' → s.length < 2 ^ 34 →
    unified n x p f a b c i j o = o ++ unifiedForm c.toNat n' i.toNat j.toNat s := by
  have hf := hb'.few
  induction n with
  | zero => intro n' i j s o _ _ h; omega
  | succ n ih =>
    intro n' i j s o h ht hn hn' hs
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n' ≠ 0 by omega)
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [unified, ← hN, unifiedForm_eq]
    generalize hi1 : kept N f a b i j = i1
    generalize hj1 : j + (i1 - i) = j1
    generalize sk : (run s).length - c.toNat = skip
    generalize hpp : (run s).drop skip ++ (pieceOf c.toNat (later s)).1 = pp
    extract_lets k q e g o1 o2
    have k1 : i1.toNat = i.toNat + (run s).length := by rw [← hi1]; exact kept_eq hf ha hb s N i j h ht (by omega)
    have hl := h.later
    have ll := later_len s
    have li := later_is s ht
    have le := hl.lens
    have e2 : j1.toNat = j.toNat + (run s).length := by
      rw [← hj1, add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega)]; omega
    have en : (later s).isEmpty = (i1 == a && j1 == b) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff]; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, k1, e2, ha, hb]
      exact hl.atEnd (li.imp id fun ⟨d, a, t, h1, h2, _⟩ => ⟨d, a, t, h1, h2⟩)
    rw [en]
    by_cases z : (i1 == a && j1 == b) = true
    · rw [if_pos z, if_pos z]; simp
    rw [if_neg z, if_neg z]
    rcases li with r | ⟨d', g', t', r, h1, h2, h3⟩
    · rw [← en] at z; exact absurd (show (later s).isEmpty = true by rw [r]; rfl) z
    have K : k.toNat = min c.toNat (run s).length := by show (least c (i1 - i)).toNat = _; rw [least_nat, sub_nat _ _ (by omega)]; congr 1; omega
    have hl' : Here A B f i1.toNat j1.toNat (.swap d' g' :: t') := by rw [k1, e2, ← r]; exact hl
    have tl : (later s).length = t'.length + 1 := by rw [r]; rfl
    have pe := pieceEnd_eq hf ha hb hc N i1 j1 d' g' t' hl' ⟨h1, h2, h3⟩ (by omega) (by omega)
    simp only [← r] at pe
    change e.toNat = _ ∧ g.toNat = _ at pe
    have pa := pieceOf_app c.toNat (later s)
    -- the way from the first line shown on
    have hs1 : s = (run s).take skip ++ (pp ++ (pieceOf c.toNat (later s)).2) := by
      rw [← hpp, List.append_assoc, pa, ← List.append_assoc, List.take_append_drop, run_later]
    have tk := stays_len ((run s).take skip) fun c hc => run_stays s c (List.mem_of_mem_take hc)
    have dk := stays_len ((run s).drop skip) fun c hc => run_stays s c (List.mem_of_mem_drop hc)
    have hp : Here A B f (i.toNat + skip) (j.toNat + skip) (pp ++ (pieceOf c.toNat (later s)).2) := by
      have h' := h; rw [hs1] at h'
      have := h'.app
      rwa [tk.1, tk.2, List.length_take, Nat.min_eq_left (by omega)] at this
    have ap : apart pp := by have := ht.apart; rw [hs1] at this; exact this.right.left
    have tr : tidy (pieceOf c.toNat (later s)).2 := by have := ht; rw [hs1] at this; exact this.right.right
    have op : (old pp).length = (run s).length - skip + (old (pieceOf c.toNat (later s)).1).length := by
      rw [← hpp, old_app, List.length_append, dk.1, List.length_drop]
    have np : (new pp).length = (run s).length - skip + (new (pieceOf c.toNat (later s)).1).length := by
      rw [← hpp, new_app, List.length_append, dk.2, List.length_drop]
    have shorter : (pieceOf c.toNat (later s)).2.length < (later s).length := by
      have : (pieceOf c.toNat (later s)).1 ≠ [] := by rw [r, pieceOf]; simp only; split <;> simp
      have := List.length_pos_iff.2 this
      have := congrArg List.length pa; rw [List.length_append] at this; omega
    have hr := hp.app
    have hrl := hr.lens
    have ik : (i1 - k).toNat = i.toNat + skip := by rw [sub_nat _ _ (by omega)]; omega
    have jk : (j1 - k).toNat = j.toNat + skip := by rw [sub_nat _ _ (by omega)]; omega
    have ee : e.toNat = i.toNat + skip + (old pp).length := by omega
    have gg : g.toNat = j.toNat + skip + (new pp).length := by omega
    have say1 : ∀ o, say 8 x 0x2d204040 o = o ++ text "@@ -" := fun o => by rw [say_eq]; congr 1
    have say2 : ∀ o, say 8 x 0x2b20 o = o ++ text " +" := fun o => by rw [say_eq]; congr 1
    have say3 : ∀ o, say 8 x 0x0a404020 o = o ++ text " @@\n" := fun o => by rw [say_eq]; congr 1
    rw [piece_eq hb' ha _ pp N (i1 - k) (j1 - k) _ (by rw [ik, jk]; exact hp) ap (by omega) (by omega) (by omega),
      ih n' e g (pieceOf c.toNat (later s)).2 _ (by rw [ee, gg]; exact hr) tr (by omega) (by omega) (by omega), ee, gg, say3]
    have r2 : o2 = o1 ++ text " +" ++ unifiedRange (j.toNat + skip) (new pp).length := by
      show range2 x (j1 - k) g (say 8 x 0x2b20 o1) = _
      rw [range2_eq x jk gg (by omega), say2]
    have r1 : o1 = o ++ text "@@ -" ++ unifiedRange (i.toNat + skip) (old pp).length := by
      show range2 x (i1 - k) e (say 8 x 0x2d204040 o) = _
      rw [range2_eq x ik ee (by omega), say1]
    rw [r2, r1]; simp only [List.append_assoc]
/-! ### The context form -/
theorem marksA_app (p r : List Step) : marksA (p ++ r) = marksA p ++ marksA r := by induction p with | nil => rfl | cons c p ih => cases c <;> simp [marksA, ih]
theorem marksB_app (p r : List Step) : marksB (p ++ r) = marksB p ++ marksB r := by induction p with | nil => rfl | cons c p ih => cases c <;> simp [marksB, ih]
theorem takes_marks (s : List Step) : (marksA s).contains 1 = s.any Step.takes := by
  induction s with
  | nil => rfl
  | cons c s ih => cases c with
    | keep l m => simpa [marksA, Step.takes] using ih
    | swap d a => cases d with
      | nil => simpa [marksA, Step.takes] using ih
      | cons l d => simp [marksA, Step.takes, List.replicate_succ]
theorem puts_marks (s : List Step) : (marksB s).contains 1 = s.any Step.puts := by
  induction s with
  | nil => rfl
  | cons c s ih => cases c with
    | keep l m => simpa [marksB, Step.puts] using ih
    | swap d a => cases a with
      | nil => simpa [marksB, Step.puts] using ih
      | cons l a => simp [marksB, Step.puts, List.replicate_succ]
theorem hit_eq {f : Buf} (L : List UInt64) : ∀ (n : Nat) (i e : UInt64), (∀ t, t < L.length → f.getD (i.toNat + t) 0 = L.getD t 0) → e.toNat = i.toNat + L.length → L.length < n → hit n f i e = if L.contains 1 then 1 else 0 := by
  induction L with
  | nil =>
    intro n i e _ he hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hit, if_neg (by rw [lt64]; simp at he; omega)]; rfl
  | cons v L ih =>
    intro n i e h he hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [List.length_cons] at he hn
    have lt := e.toNat_lt
    have e1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    have h0 : bget f i = v := by
      have := h 0 (by simp); simpa [bget] using this
    rw [hit, if_pos (by rw [lt64]; omega), h0]
    by_cases q : v = 1
    · subst q; simp
    · rw [if_neg (by simpa using q), ih n (i + 1) e (fun t ht => by
        rw [e1, show i.toNat + 1 + t = i.toNat + (t + 1) by omega, h (t + 1) (by simpa using ht)]; rfl) (by omega) (by omega)]
      simp [List.contains_cons, Ne.symm q]
theorem sides_eq {x p A B f} (hb' : Lines x p A B) {a b e g : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (second : UInt64) (r : List Step) (q : List Step) : ∀ (n : Nat) (i j : UInt64) (o : List UInt8), Here A B f i.toNat j.toNat (q ++ r) → tidy (q ++ r) → e.toNat = i.toNat + (old q).length → g.toNat = j.toNat + (new q).length → q.length < n →
    sides n x p f a b second i j e g o = o ++ q.flatMap (if second == 1 then Step.right else Step.left) := by
  have hf := hb'.few
  induction q with
  | nil =>
    intro n i j o _ _ he hg hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [old, new, List.length_nil, Nat.add_zero] at he hg
    have e1 : ¬ i < e := by rw [lt64]; omega
    have e2 : ¬ j < g := by rw [lt64]; omega
    rw [sides, if_neg (by simp [e1, e2])]; simp
  | cons k q ih =>
    intro n i j o h ht he hg hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have le := h.lens
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [sides, ← hN]
    have aj : ∀ j' : UInt64, j'.toNat ≤ B.length → (a + 1 + j').toNat = A.length + 1 + j'.toNat := fun j' hj => by
      rw [add_nat _ _ (by rw [add_nat _ _ (by simp; omega)]; simp; omega), add_nat _ _ (by simp; omega), ha]; rfl
    have same : ∀ (u v : UInt64), (u == v) = decide (u.toNat = v.toNat) := fun u v => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
    cases k with
    | keep l m =>
      simp only [List.cons_append, old, new, List.length_cons] at he hg le
      have s1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have s2 : (j + 1).toNat = j.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      have aj0 : (a + j).toNat = A.length + j.toNat := by rw [add_nat _ _ (by omega), ha]
      have ab : (a + b).toNat = A.length + B.length := by rw [add_nat _ _ (by omega), ha, hb]
      have g1 := h.getA 0 (by simp [old]); have g2 := h.getB 0
      have p1 : (past N f i a).toNat = i.toNat := past_eq (f := f) 0 N i a (fun t h => by omega) (by omega) (.inr (by rw [g1]; simp [marksA])) (by omega) (by omega)
      have p2 : (past N f (a + j) (a + b) - a).toNat = j.toNat := by
        have := past_eq (f := f) 0 N (a + j) (a + b) (fun t h => by omega) (by omega) (.inr (by rw [aj0, g2]; simp [marksB])) (by omega) (by omega)
        rw [sub_nat _ _ (by omega), this, aj0, ha]; omega
      rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, lt64]; omega)]
      simp only [same, p1, p2]
      simp only [decide_true, Bool.and_self, if_true]
      have hh := h.app (p := [.keep l m])
      simp only [old, new, List.length_cons, List.length_nil] at hh
      have line : oneLine x p 32 1 (if (second == 1) = true then a + 1 + j else i) o = o ++ shown (text "  ") (if (second == 1) = true then m else l) := by
        have f0 : ([(32 : UInt64).toUInt8] ++ if (1 : UInt64) == 1 then [32] else []) = text "  " := by decide
        cases s : (second == 1)
        · obtain ⟨h1, h2⟩ := firstOf h.gone
          simp only [Bool.false_eq_true, if_false]
          rw [oneLine_eq hb'.one i.toNat h1 32 1 i (by omega) (by omega), h2, f0]
        · obtain ⟨h1, h2⟩ := firstOf h.come
          simp only [if_true]
          rw [oneLine_eq hb'.two j.toNat h1 32 1 _ (aj j (by omega)) (by omega), h2, f0]
      refine (congrArg (sides n x p f a b second (i + 1) (j + 1) e g) line).trans ?_
      refine (ih n (i + 1) (j + 1) _ (by rw [s1, s2]; exact hh) ht (by rw [s1]; omega) (by rw [s2]; omega) (by simpa using hn)).trans ?_
      simp only [same]; split <;> simp [Step.left, Step.right]
    | swap d c =>
      simp only [List.cons_append] at h ht
      obtain ⟨f1, f2⟩ := h.change ht.2.1 hf ha hb rfl rfl N (by omega)
      have hh := h.app (p := [.swap d c]) (r := q ++ r)
      simp only [old, new, List.append_nil] at hh
      simp only [List.cons_append, old, new, List.length_append] at he hg le
      have lp : 0 < d.length ∨ 0 < c.length := ht.1.imp List.length_pos_iff.2 List.length_pos_iff.2
      rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, lt64]; omega)]
      generalize past N f i a = i2 at f1 ⊢
      generalize past N f (a + j) (a + b) - a = j2 at f2 ⊢
      rw [if_neg (by rw [same, same]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      have d0 : (i2 == i) = decide (d = []) := by rw [same, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← List.length_eq_zero_iff]; omega
      have c0 : (j2 == j) = decide (c = []) := by rw [same, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← List.length_eq_zero_iff]; omega
      extract_lets o1
      have dA : (A.drop i.toNat).take d.length = d := (drop_app (u := d) h.gone h.leA).2.2.symm
      have dB : (B.drop j.toNat).take c.length = c := (drop_app (u := c) h.come h.leB).2.2.symm
      have r1 : o1 = o ++ (if second == 1 then Step.right else Step.left) (.swap d c) := by
        show (if (second == 1) = true then _ else _) = _
        cases s : (second == 1)
        case true =>
          simp only [if_true]
          rw [d0, someLines_eq hb'.two _ 1 (by omega) c.length N j.toNat _ _ o (aj j (by omega)) (by rw [aj j2 (by omega)]; omega) (by omega) (by omega), dB, Step.right]
          congr 2; funext y; congr 1
          by_cases q : d = []
          · rw [if_pos q, show decide (d = []) = true by simpa using q, if_pos rfl]; decide
          · rw [if_neg q, show decide (d = []) = false by simpa using q, if_neg (by decide)]; decide
        case false =>
          simp only [Bool.false_eq_true, if_false]
          rw [c0, someLines_eq hb'.one _ 1 (by omega) d.length N i.toNat _ _ o (by omega) (by omega) (by omega) (by omega), dA, Step.left]
          congr 2; funext y; congr 1
          by_cases q : c = []
          · rw [if_pos q, show decide (c = []) = true by simpa using q, if_pos rfl]; decide
          · rw [if_neg q, show decide (c = []) = false by simpa using q, if_neg (by decide)]; decide
      rw [ih n i2 j2 o1 (by rw [f1, f2]; exact hh) ht.2.2 (by omega) (by omega) (by simpa using hn), r1]
      simp
theorem contextForm_eq (c n i j : Nat) (s) : contextForm c (n + 1) i j s = if (later s).isEmpty then [] else
    text "***************\n*** " ++ lineRange (i + ((run s).length - c)) (old ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length ++ text " ****\n" ++
      (if ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1).any Step.takes then ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1).flatMap Step.left else []) ++
      text "--- " ++ lineRange (j + ((run s).length - c)) (new ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length ++ text " ----\n" ++
      (if ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1).any Step.puts then ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1).flatMap Step.right else []) ++
      contextForm c n (i + ((run s).length - c) + (old ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length) (j + ((run s).length - c) + (new ((run s).drop ((run s).length - c) ++ (pieceOf c (later s)).1)).length) (pieceOf c (later s)).2 := rfl
theorem context_eq {x p A B f} (hb' : Lines x p A B) {a b c : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (hc : c.toNat ≤ 2 ^ 40) (n : Nat) : ∀ (n' : Nat) (i j : UInt64) (s : List Step) (o : List UInt8), Here A B f i.toNat j.toNat s → tidy s → s.length < n → s.length < n' → s.length < 2 ^ 34 →
    context n x p f a b c i j o = o ++ contextForm c.toNat n' i.toNat j.toNat s := by
  have hf := hb'.few
  induction n with
  | zero => intro n' i j s o _ _ h; omega
  | succ n ih =>
    intro n' i j s o h ht hn hn' hs
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n' ≠ 0 by omega)
    obtain ⟨N, hN⟩ : ∃ N, N = 1099511627776 := ⟨_, rfl⟩
    rw [context, ← hN, contextForm_eq]
    generalize hi1 : kept N f a b i j = i1
    generalize hj1 : j + (i1 - i) = j1
    generalize sk : (run s).length - c.toNat = skip
    generalize hpp : (run s).drop skip ++ (pieceOf c.toNat (later s)).1 = pp
    extract_lets k q e g o1 o2 o3 o4 o5
    have k1 : i1.toNat = i.toNat + (run s).length := by rw [← hi1]; exact kept_eq hf ha hb s N i j h ht (by omega)
    have hl := h.later
    have ll := later_len s
    have li := later_is s ht
    have le := hl.lens
    have e2 : j1.toNat = j.toNat + (run s).length := by
      rw [← hj1, add_nat _ _ (by rw [sub_nat _ _ (by omega)]; omega), sub_nat _ _ (by omega)]; omega
    have en : (later s).isEmpty = (i1 == a && j1 == b) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff]; simp only [Bool.and_eq_true, beq_iff_eq]
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, k1, e2, ha, hb]
      exact hl.atEnd (li.imp id fun ⟨d, a, t, h1, h2, _⟩ => ⟨d, a, t, h1, h2⟩)
    rw [en]
    by_cases z : (i1 == a && j1 == b) = true
    · rw [if_pos z, if_pos z]; simp
    rw [if_neg z, if_neg z]
    rcases li with r | ⟨d', g', t', r, h1, h2, h3⟩
    · rw [← en] at z; exact absurd (show (later s).isEmpty = true by rw [r]; rfl) z
    have K : k.toNat = min c.toNat (run s).length := by show (least c (i1 - i)).toNat = _; rw [least_nat, sub_nat _ _ (by omega)]; congr 1; omega
    have hl' : Here A B f i1.toNat j1.toNat (.swap d' g' :: t') := by rw [k1, e2, ← r]; exact hl
    have tl : (later s).length = t'.length + 1 := by rw [r]; rfl
    have pe := pieceEnd_eq hf ha hb hc N i1 j1 d' g' t' hl' ⟨h1, h2, h3⟩ (by omega) (by omega)
    simp only [← r] at pe
    change e.toNat = _ ∧ g.toNat = _ at pe
    have pa := pieceOf_app c.toNat (later s)
    -- the way from the first line shown on
    have hs1 : s = (run s).take skip ++ (pp ++ (pieceOf c.toNat (later s)).2) := by
      rw [← hpp, List.append_assoc, pa, ← List.append_assoc, List.take_append_drop, run_later]
    have tk := stays_len ((run s).take skip) fun c hc => run_stays s c (List.mem_of_mem_take hc)
    have dk := stays_len ((run s).drop skip) fun c hc => run_stays s c (List.mem_of_mem_drop hc)
    have hp : Here A B f (i.toNat + skip) (j.toNat + skip) (pp ++ (pieceOf c.toNat (later s)).2) := by
      have h' := h; rw [hs1] at h'
      have := h'.app
      rwa [tk.1, tk.2, List.length_take, Nat.min_eq_left (by omega)] at this
    have ap : apart pp := by have := ht.apart; rw [hs1] at this; exact this.right.left
    have tr : tidy (pieceOf c.toNat (later s)).2 := by have := ht; rw [hs1] at this; exact this.right.right
    have op : (old pp).length = (run s).length - skip + (old (pieceOf c.toNat (later s)).1).length := by
      rw [← hpp, old_app, List.length_append, dk.1, List.length_drop]
    have np : (new pp).length = (run s).length - skip + (new (pieceOf c.toNat (later s)).1).length := by
      rw [← hpp, new_app, List.length_append, dk.2, List.length_drop]
    have shorter : (pieceOf c.toNat (later s)).2.length < (later s).length := by
      have : (pieceOf c.toNat (later s)).1 ≠ [] := by rw [r, pieceOf]; simp only; split <;> simp
      have := List.length_pos_iff.2 this
      have := congrArg List.length pa; rw [List.length_append] at this; omega
    have hr := hp.app
    have hrl := hr.lens
    have ik : (i1 - k).toNat = i.toNat + skip := by rw [sub_nat _ _ (by omega)]; omega
    have jk : (j1 - k).toNat = j.toNat + skip := by rw [sub_nat _ _ (by omega)]; omega
    have ee : e.toNat = i.toNat + skip + (old pp).length := by omega
    have gg : g.toNat = j.toNat + skip + (new pp).length := by omega
    have say1 : ∀ o, say 8 x 0x2d204040 o = o ++ text "@@ -" := fun o => by rw [say_eq]; congr 1
    have say2 : ∀ o, say 8 x 0x2b20 o = o ++ text " +" := fun o => by rw [say_eq]; congr 1
    have say3 : ∀ o, say 8 x 0x0a404020 o = o ++ text " @@\n" := fun o => by rw [say_eq]; congr 1
    have many : ∀ w : List Step, tidy w → w.length ≤ 2 * ((old w).length + (new w).length) + 1 := by
      intro w
      induction w with
      | nil => intro _; exact Nat.zero_le _
      | cons k w ih =>
        intro t
        cases k with
        | keep l m => have := ih t; simp only [old, new, List.length_cons]; omega
        | swap d g => have := ih t.2.2; have lp : 0 < d.length ∨ 0 < g.length := t.1.imp List.length_pos_iff.2 List.length_pos_iff.2
                      simp only [old, new, List.length_cons, List.length_append]; omega
    have tp : tidy (pp ++ (pieceOf c.toNat (later s)).2) := by
      have t := ht; rw [hs1] at t; exact t.right
    have few : pp.length < N := by
      have tl2 : s.length = ((run s).take skip).length + pp.length + (pieceOf c.toNat (later s)).2.length := by
        have := congrArg List.length hs1; simp only [List.length_append] at this ⊢; omega
      omega
    have bounds := hp.lens
    rw [old_app, new_app, List.length_append, List.length_append] at bounds
    have si : ∀ (second : UInt64) (o' : List UInt8), sides N x p f a b second (i1 - k) (j1 - k) e g o' = o' ++ pp.flatMap (if second == 1 then Step.right else Step.left) := fun second o' =>
      sides_eq hb' ha hb second _ pp N (i1 - k) (j1 - k) o' (by rw [ik, jk]; exact hp) tp (by omega) (by omega) few
    have h1' : hit N f (i1 - k) e = if pp.any Step.takes then 1 else 0 := by
      rw [← takes_marks]
      refine hit_eq (marksA pp) N (i1 - k) e (fun t ht => ?_) (by rw [marksA_len]; omega) (by rw [marksA_len]; omega)
      rw [marksA_len] at ht
      rw [ik, hp.getA t (by rw [old_app, List.length_append]; omega), marksA_app, getD_left _ _ _ (by rw [marksA_len]; exact ht)]
    have aj : (a + (j1 - k)).toNat = A.length + (j.toNat + skip) := by rw [add_nat _ _ (by omega), ha, jk]
    have ag : (a + g).toNat = A.length + g.toNat := by rw [add_nat _ _ (by omega), ha]
    have h2' : hit N f (a + (j1 - k)) (a + g) = if pp.any Step.puts then 1 else 0 := by
      have len : (marksB pp).length = (new pp).length := by
        have : ∀ w : List Step, (marksB w).length = (new w).length := by
          intro w; induction w with | nil => rfl | cons k w ih => cases k <;> simp [marksB, new, ih] <;> omega
        exact this _
      rw [← puts_marks]
      refine hit_eq (marksB pp) N _ _ (fun t ht => ?_) (by rw [len, aj, ag]; omega) (by omega)
      rw [aj, hp.getB t, marksB_app, getD_left _ _ _ ht]
    have one : ∀ (q : Bool) (u v : List UInt8), (if ((if q = true then (1 : UInt64) else 0) == 1) = true then u else v) = if q = true then u else v := fun q u v => by cases q <;> rfl
    have say1 : ∀ o, say 8 x 0x202a2a2a (say 8 x 0x0a2a2a2a2a2a2a2a (say 8 x 0x2a2a2a2a2a2a2a2a o)) = o ++ text "***************\n*** " := fun o => by
      rw [say_eq, say_eq, say_eq, List.append_assoc, List.append_assoc]; congr 1
    have say2 : ∀ o, say 8 x 0x0a2a2a2a2a20 o = o ++ text " ****\n" := fun o => by rw [say_eq]; congr 1
    have say3 : ∀ o, say 8 x 0x202d2d2d o = o ++ text "--- " := fun o => by rw [say_eq]; congr 1
    have say4 : ∀ o, say 8 x 0x0a2d2d2d2d20 o = o ++ text " ----\n" := fun o => by rw [say_eq]; congr 1
    rw [ih n' e g (pieceOf c.toNat (later s)).2 _ (by rw [ee, gg]; exact hr) tr (by omega) (by omega) (by omega), ee, gg]
    have r1 : o1 = o ++ text "***************\n*** " := say1 o
    have r2 : o2 = o1 ++ lineRange (i.toNat + skip) (old pp).length ++ text " ****\n" := by
      show say 8 x 0x0a2a2a2a2a20 (range x (i1 - k) e o1) = _
      rw [range_eq x ik ee (by omega), say2]
    have r3 : o3 = o2 ++ (if pp.any Step.takes then pp.flatMap Step.left else []) := by
      show (if (hit N f (i1 - k) e == 1) = true then sides N x p f a b 0 (i1 - k) (j1 - k) e g o2 else o2) = _
      rw [h1', one, si]
      cases pp.any Step.takes <;> simp
    have r4 : o4 = o3 ++ text "--- " ++ lineRange (j.toNat + skip) (new pp).length ++ text " ----\n" := by
      show say 8 x 0x0a2d2d2d2d20 (range x (j1 - k) g (say 8 x 0x202d2d2d o3)) = _
      rw [range_eq x jk gg (by omega), say3, say4]
    have r5 : o5 = o4 ++ (if pp.any Step.puts then pp.flatMap Step.right else []) := by
      show (if (hit N f (a + (j1 - k)) (a + g) == 1) = true then sides N x p f a b 1 (i1 - k) (j1 - k) e g o4 else o4) = _
      rw [h2', one, si]
      cases pp.any Step.puts <;> simp
    rw [r5, r4, r3, r2, r1]; simp only [List.append_assoc]

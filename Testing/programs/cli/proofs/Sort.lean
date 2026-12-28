-- uses: Text Order Slice
/-! The proof of lib/Sort.lean. -/
/-- the order of the dictionary, or the other way round -/
def lineOrder (r : Bool) (a b : List UInt8) : Bool := if r then b ≤ a else a ≤ b
/-- the line that starts at i -/
def lineAt (x : List UInt8) (i : UInt64) : List UInt8 := (x.drop i.toNat).takeWhile (· != 10)
/-- i is a place in the text -/
def Within (x : List UInt8) (i : UInt64) : Prop := x.length < 2 ^ 32 ∧ i.toNat < x.length ∧ 0 < i.toNat
theorem order_trans (r : Bool) (a b c : List UInt8) : lineOrder r a b → lineOrder r b c → lineOrder r a c := by
  cases r <;> simp only [lineOrder, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq]
  · exact List.le_trans
  · exact fun h h' => List.le_trans h' h
theorem order_total (r : Bool) (a b : List UInt8) : (lineOrder r a b || lineOrder r b a) = true := by
  cases r <;> simp only [lineOrder, Bool.false_eq_true, if_false, if_true, Bool.or_eq_true, decide_eq_true_eq] <;> exact List.le_total _ _
theorem order_anti (r : Bool) (a b : List UInt8) : lineOrder r a b → lineOrder r b a → a = b := by
  cases r <;> simp only [lineOrder, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq]
  · exact List.le_antisymm
  · exact fun h h' => List.le_antisymm h' h
theorem line_first (l a b : List UInt8) (ha : 10 ∉ a) (h : (l = a ∧ b = []) ∨ l = a ++ 10 :: b) : l.takeWhile (· != 10) = a := by
  have : ∀ c, (a ++ c).takeWhile (· != 10) = a ++ c.takeWhile (· != 10) := fun c => List.takeWhile_append_of_pos (by intro d hd; simp; intro q; subst q; exact ha hd)
  rcases h with ⟨rfl, _⟩ | rfl
  · have := this []; simpa using this
  · rw [this]; simp
theorem toEnd {x i} (h : Within x i) : Seg x i (len x) (x.drop i.toNat) := by
  have := len_nat x (by have := h.1; omega); have h2 := h.2.1
  exact ⟨h.1, by rw [this]; simp, by rw [this]; simp; omega, by omega⟩
theorem lineAt_seg {x i} (h : Within x i) : Seg x i (lineEnd (len' x) x i (len x)) (lineAt x i) := by
  have h1 := toEnd h
  obtain ⟨a, b, _, h2, _, h4, _, h6⟩ := line_step h1 (by have := h.2.1; intro q; have := List.drop_eq_nil_iff.1 q; omega)
  rw [lineAt, line_first _ a b h2 h6]; exact h4
theorem lineLe_eq (r : Bool) {x i j} (h : Within x i) (h' : Within x j) : (lineLe x (if r then 1 else 0) (len x) i j == 1) = lineOrder r (lineAt x i) (lineAt x j) := by
  simp only [lineLe, order_seg (lineAt_seg h) (lineAt_seg h')]
  generalize lineAt x i = a; generalize lineAt x j = b
  by_cases q1 : a = b
  · subst q1; cases r <;> simp [lineOrder, List.le_refl]
  · by_cases q2 : a < b
    · have : ¬ b ≤ a := fun q => absurd q2 (List.not_lt.2 q)
      cases r <;> simp [lineOrder, q1, q2, List.le_of_lt q2]
    · have h1 : b ≤ a := List.not_lt.1 q2
      have h2 : ¬ a ≤ b := fun q => q1 (List.le_antisymm q h1)
      cases r <;> simp [lineOrder, q1, q2, h1] <;> simpa using h2
theorem merge_eq (r : Bool) (x : List UInt8) (n : Nat) : ∀ (p pe q qe : UInt64) (b : Buf) (P Q : List UInt64), Slice b p pe P → Slice b q qe Q → (∀ i ∈ P, Within x i) → (∀ i ∈ Q, Within x i) →
    P.length + Q.length ≤ n → b.length + P.length + Q.length < 2 ^ 60 →
    ∃ M, merge n x (if r then 1 else 0) (len x) p pe q qe b = b ++ M ∧ (∀ i ∈ M, Within x i) ∧ M.map (lineAt x) = (P.map (lineAt x)).merge (Q.map (lineAt x)) (lineOrder r) := by
  induction n with
  | zero =>
    intro p pe q qe b P Q _ _ _ _ hn _
    have h1 : P = [] := List.eq_nil_of_length_eq_zero (by omega); have h2 : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; exact ⟨[], by simp [merge], by simp, by simp [List.merge]⟩
  | succ n ih =>
    intro p pe q qe b P Q hP hQ wP wQ hn hb
    rw [merge]
    have grow : ∀ v : UInt64, b.length + 1 < 2 ^ 60 → (b ++ [v]).length < 2 ^ 60 := fun v h => by simpa using h
    cases P with
    | nil =>
      cases Q with
      | nil => exact ⟨[], by simp [hP.nil.1, hQ.nil.1], by simp, by simp [List.merge]⟩
      | cons j Q =>
        obtain ⟨g1, g2, g3⟩ := hQ.cons
        simp only [List.length_cons, List.length_nil] at hn hb
        obtain ⟨M, m1, m2, m3⟩ := ih p pe (q + 1) qe (b ++ [j]) [] Q (hP.push _ (grow j (by omega))) (g3.push _ (grow j (by omega))) (by simp) (fun i hi => wQ i (by simp [hi])) (by simp; omega) (by simp; omega)
        refine ⟨j :: M, ?_, ?_, ?_⟩
        · rw [if_neg (by simp [hP.nil.1]), if_pos g1, bpush, g2, m1]; simp
        · intro i hi; rcases List.mem_cons.1 hi with rfl | hi
          · exact wQ _ (by simp)
          · exact m2 i hi
        · simp [m3, List.merge]
    | cons i P =>
      obtain ⟨f1, f2, f3⟩ := hP.cons
      simp only [List.length_cons] at hn hb
      cases Q with
      | nil =>
        simp only [List.length_nil] at hn hb
        obtain ⟨M, m1, m2, m3⟩ := ih (p + 1) pe q qe (b ++ [i]) P [] (f3.push _ (grow i (by omega))) (hQ.push _ (grow i (by omega))) (fun j hj => wP j (by simp [hj])) (by simp) (by simp; omega) (by simp; omega)
        refine ⟨i :: M, ?_, ?_, ?_⟩
        · rw [if_pos (by simp [f1, hQ.nil.1]), bpush, f2, m1]; simp
        · intro j hj; rcases List.mem_cons.1 hj with rfl | hj
          · exact wP _ (by simp)
          · exact m2 j hj
        · cases P <;> simp [m3, List.merge]
      | cons j Q =>
        obtain ⟨g1, g2, g3⟩ := hQ.cons
        simp only [List.length_cons] at hn hb
        have hle := lineLe_eq r (wP i (by simp)) (wQ j (by simp))
        by_cases h : lineOrder r (lineAt x i) (lineAt x j)
        · obtain ⟨M, m1, m2, m3⟩ := ih (p + 1) pe q qe (b ++ [i]) P (j :: Q) (f3.push _ (grow i (by omega))) (hQ.push _ (grow i (by omega))) (fun k hk => wP k (by simp [hk])) wQ (by simp; omega) (by simp; omega)
          refine ⟨i :: M, ?_, ?_, ?_⟩
          · rw [if_pos (by rw [f2, g2, hle, h]; simp [f1]), bpush, f2, m1]; simp
          · intro k hk; rcases List.mem_cons.1 hk with rfl | hk
            · exact wP _ (by simp)
            · exact m2 k hk
          · simp only [List.map_cons, m3]; rw [List.merge, if_pos h]
        · obtain ⟨M, m1, m2, m3⟩ := ih p pe (q + 1) qe (b ++ [j]) (i :: P) Q (hP.push _ (grow j (by omega))) (g3.push _ (grow j (by omega))) wP (fun k hk => wQ k (by simp [hk])) (by simp; omega) (by simp; omega)
          refine ⟨j :: M, ?_, ?_, ?_⟩
          · rw [if_neg (by rw [f2, g2, hle]; simp [g1, h]), if_pos g1, bpush, g2, m1]; simp
          · intro k hk; rcases List.mem_cons.1 hk with rfl | hk
            · exact wQ _ (by simp)
            · exact m2 k hk
          · simp only [List.map_cons, m3]; rw [List.merge, if_neg h]
/-- the lines `S` are sorted, and they are the lines `l` -/
def SortedAs (r : Bool) (S l : List (List UInt8)) : Prop := S.Perm l ∧ S.Pairwise fun a b => lineOrder r a b
theorem SortedAs.eq {r S l} (h : SortedAs r S l) : S = l.mergeSort (lineOrder r) :=
  List.Perm.eq_of_pairwise (le := fun a b => lineOrder r a b = true) (fun a b _ _ => order_anti r a b) h.2 (List.pairwise_mergeSort (order_trans r) (order_total r) l) (h.1.trans (List.mergeSort_perm l _).symm)
theorem sorted_eq (r : Bool) (x : List UInt8) (n : Nat) : ∀ (i k e : UInt64) (b : Buf) (L : List UInt64), Slice b i e L → k.toNat = L.length → (∀ i ∈ L, Within x i) → L.length * 2 ≤ 2 ^ n → L.length ≤ len' x → b.length + L.length * n < 2 ^ 60 →
    ∃ C S, sorted n x (if r then 1 else 0) (len x) i k b = b ++ C ++ S ∧ S.length = L.length ∧ C.length + S.length ≤ L.length * n ∧ (∀ i ∈ S, Within x i) ∧ SortedAs r (S.map (lineAt x)) (L.map (lineAt x)) := by
  induction n with
  | zero => intro i k e b L _ _ _ hn _ _; have : L = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at hn; omega); subst this; exact ⟨[], [], by simp [sorted], rfl, by simp, by simp, .refl _, by simp⟩
  | succ n ih =>
    intro i k e b L hL hk wL hn hx hb
    rw [Nat.mul_succ] at hb
    rw [sorted]
    by_cases h2 : k < 2
    · rw [if_pos h2]; rw [lt64] at h2; simp at h2
      match L, hL, hk with
      | [], _, hk => have : k = 0 := UInt64.toNat_inj.1 hk; exact ⟨[], [], by simp [this], rfl, by simp, by simp, .refl _, by simp⟩
      | [a], hL, hk => have : ¬ k = 0 := fun q => by subst q; simp at hk
                       exact ⟨[], [a], by simp [this, bpush, hL.cons.2.1], rfl, by simp, wL, .refl _, by simp⟩
      | _ :: _ :: _, _, hk => simp at hk; omega
    · rw [if_neg h2]; rw [lt64] at h2; simp at h2
      have hh : (k / 2).toNat = L.length / 2 := by rw [UInt64.toNat_div, hk]; rfl
      have hkh : (k - k / 2).toNat = L.length - L.length / 2 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
      have hll := hL.len
      have hih : (i + k / 2).toNat = i.toNat + L.length / 2 := by rw [UInt64.toNat_add, hh]; omega
      have ht : (L.take (L.length / 2)).length = L.length / 2 := by simp; omega
      have hd : (L.drop (L.length / 2)).length = L.length - L.length / 2 := by simp
      have hL' : Slice b i e (L.take (L.length / 2) ++ L.drop (L.length / 2)) := by rw [List.take_append_drop]; exact hL
      obtain ⟨p1, p2⟩ := hL'.append (k := i + k / 2) (by rw [hih, ht])
      have hm1 : L.length / 2 * n ≤ L.length * n := Nat.mul_le_mul_right n (Nat.div_le_self _ _)
      have hm2 : L.length / 2 * n + (L.length - L.length / 2) * n = L.length * n := by rw [← Nat.add_mul]; congr 1; omega
      have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      obtain ⟨z, hz⟩ : ∃ z, 2 ^ n = 2 * z := by
        cases n with
        | zero => simp at hn; omega
        | succ n => exact ⟨2 ^ n, by rw [Nat.pow_succ]; omega⟩
      obtain ⟨C1, S1, a1, a2, a3, a4, a5⟩ := ih i (k / 2) _ b _ p1 (by rw [hh, ht]) (fun i hi => wL i (List.mem_of_mem_take hi)) (by rw [ht]; omega) (by rw [ht]; omega) (by rw [ht]; omega)
      rw [ht] at a2 a3
      have hb1 : (b ++ C1 ++ S1).length < 2 ^ 60 := by simp; omega
      have p2' : Slice (b ++ C1 ++ S1) (i + k / 2) e (L.drop (L.length / 2)) := by rw [List.append_assoc]; exact p2.push _ (by simp; omega)
      obtain ⟨C2, S2, c1, c2, c3, c4, c5⟩ := ih (i + k / 2) (k - k / 2) _ (b ++ C1 ++ S1) _ p2' (by rw [hkh, hd]) (fun i hi => wL i (List.mem_of_mem_drop hi)) (by rw [hd]; omega) (by rw [hd]; omega) (by rw [hd]; simp; omega)
      rw [hd] at c2 c3
      have hb2 : (b ++ C1 ++ S1 ++ C2 ++ S2).length < 2 ^ 60 := by simp; omega
      simp only [a1, c1]
      have s1 := Slice.last (b := b ++ C1) (l := S1) (k := k / 2) hb1 (by omega)
      have s1' : Slice (b ++ C1 ++ S1 ++ C2 ++ S2) (bsize (b ++ C1 ++ S1) - k / 2) (bsize (b ++ C1 ++ S1)) S1 := by
        have := s1.push (C2 ++ S2) (by simpa [List.append_assoc] using hb2); simpa [List.append_assoc] using this
      have e1 : bsize (b ++ C1 ++ S1) - k / 2 + k / 2 = bsize (b ++ C1 ++ S1) := by simp
      have s2 := Slice.last (b := b ++ C1 ++ S1 ++ C2) (l := S2) (k := k - k / 2) hb2 (by omega)
      obtain ⟨M, m1, m2, m3⟩ := merge_eq r x (len' x) _ _ _ _ _ S1 S2 s1' s2 a4 c4 (by omega) (by simp; omega)
      refine ⟨C1 ++ S1 ++ C2 ++ S2, M, ?_, ?_, ?_, m2, ?_, ?_⟩
      · rw [e1, m1]; simp [List.append_assoc]
      · have := congrArg List.length m3; rw [List.length_merge] at this; simp at this; omega
      · have := congrArg List.length m3; rw [List.length_merge] at this; simp at this; rw [Nat.mul_succ]; simp; omega
      · rw [m3]
        refine (List.merge_perm_append _).trans ?_
        conv => rhs; rw [← List.take_append_drop (L.length / 2) L, List.map_append]
        exact a5.1.append c5.1
      · rw [m3]; exact List.pairwise_merge (order_trans r) (order_total r) _ _ a5.2 c5.2
theorem starts_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (b : Buf), 0 < i.toNat → Seg x i (len x) l → l.length ≤ n → ∃ L, starts n x i (len x) b = b ++ L ∧ (∀ i ∈ L, Within x i) ∧ L.map (lineAt x) = lines l := by
  induction l using byLines with
  | nil => intro n x i b _ h _; exact ⟨[], by cases n <;> simp [starts, h.nil], by simp, by simp [lines_nil]⟩
  | more l hl ih =>
    intro n x i b hi h hn
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, t, h1, ha, h3, h4, h5, h6⟩ := line_step h hl
      have hle := h.le; have h5l := h5.le; have hp := h.pos hl; rw [lt64] at hp
      have hw : Within x i := ⟨h.1, by omega, hi⟩
      have hle4 := h4.le
      obtain ⟨L, l1, l2, l3⟩ := ih t h3 n x _ (bpush b i) (by omega) h5 (by omega)
      refine ⟨i :: L, ?_, ?_, ?_⟩
      · rw [starts, if_pos (h.pos hl), l1, bpush]; simp
      · intro j hj; rcases List.mem_cons.1 hj with rfl | hj
        · exact hw
        · exact l2 j hj
      · rw [List.map_cons, l3, h1, lineAt, (toEnd hw).unique h, line_first l a t ha h6]

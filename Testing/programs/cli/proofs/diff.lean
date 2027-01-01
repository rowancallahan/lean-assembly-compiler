-- uses: DiffWrite
/-! ## All together -/
theorem tidy_len {s} (h : tidy s) : s.length ≤ (old s).length + (new s).length := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons c s ih => cases c with
    | keep l m => have := ih h; simp [old, new]; omega
    | swap d a =>
      have := ih h.2.2; simp only [old, new, List.length_append, List.length_cons]
      rcases h.1 with r | r <;> have := List.length_pos_iff.2 r <;> omega
theorem both_eq {p0 p1 : List UInt64} {t A B} (h1 : Starts t p0 0 A) (l1 : p0.length = A.length + 1) (h2 : Starts t p1 0 B) (l2 : p1.length = B.length + 1) (hf : A.length + B.length < 2 ^ 33) : Lines t (p0 ++ p1) A B := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, hf⟩
  · rw [getD_left _ _ _ (by omega), getD_left _ _ _ (by omega)]; exact h1 k hk
  · rw [getD_right _ _ _ (by omega), getD_right _ _ _ (by omega), show A.length + 1 + k - p0.length = 0 + k by omega, show A.length + 1 + k + 1 - p0.length = 0 + k + 1 by omega]; exact h2 k hk
/-- a line that stays more in front of the buffer leaves the lines where they are -/
theorem Lines.more {x p A B} (h : Lines x p A B) (v : UInt64) (l1 : p.length = A.length + 1 + (B.length + 1)) : Lines x (p ++ [v]) A B := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, h.few⟩
  · rw [getD_left _ _ _ (by omega), getD_left _ _ _ (by omega)]; exact h.one k hk
  · rw [getD_left _ _ _ (by omega), getD_left _ _ _ (by omega)]; exact h.two k hk
/-- a way over what is compared, made a way over the lines -/
theorem lift (K : Line → Line) (s : List Step) : ∀ (A B : List Line), old s = A.map K → new s = B.map K → Level id s → ∃ t, old t = A ∧ new t = B ∧ marksA t = marksA s ∧ marksB t = marksB s ∧ changes t = changes s ∧ Level K t ∧
    (tidy s → tidy t) ∧ (s = [] → t = []) ∧ (∀ l m u, s = .keep l m :: u → ∃ a b v, t = .keep a b :: v) := by
  induction s with
  | nil =>
    intro A B h1 h2 _
    have a : A = [] := by cases A with | nil => rfl | cons => simp [old] at h1
    have b : B = [] := by cases B with | nil => rfl | cons => simp [new] at h2
    exact ⟨[], by simp [a, old], by simp [b, new], rfl, rfl, rfl, trivial, fun h => h, fun _ => rfl, fun _ _ _ h => by cases h⟩
  | cons c s ih =>
    intro A B h1 h2 hl
    cases c with
    | keep l m =>
      cases A with
      | nil => simp [old] at h1
      | cons a A => cases B with
        | nil => simp [new] at h2
        | cons b B =>
          simp only [old, new, List.map_cons, List.cons.injEq] at h1 h2
          obtain ⟨t, t1, t2, t3, t4, t5, t6, t7, _, _⟩ := ih A B h1.2 h2.2 hl.2
          have lm : K a = K b := by rw [← h1.1, ← h2.1]; exact hl.1
          exact ⟨.keep a b :: t, by simp [old, t1], by simp [new, t2], by simp [marksA, t3], by simp [marksB, t4], by simp [changes, t5], ⟨lm, t6⟩, t7, (by intro h; cases h), fun _ _ _ _ => ⟨a, b, t, rfl⟩⟩
    | swap d c =>
      have cut : ∀ (u v : List Line) (X : List Line), u ++ v = X.map K → u = (X.take u.length).map K ∧ v = (X.drop u.length).map K ∧ (X.take u.length).length = u.length := by
        intro u v X h
        have := congrArg List.length h; simp at this
        refine ⟨by rw [List.map_take, ← h]; simp, by rw [List.map_drop, ← h]; simp, by simp; omega⟩
      obtain ⟨d1, o1, dl⟩ := cut d (old s) A h1
      obtain ⟨c1, n1, cl⟩ := cut c (new s) B h2
      obtain ⟨t, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := ih _ _ o1 n1 hl
      refine ⟨.swap (A.take d.length) (B.take c.length) :: t, by rw [old, t1, List.take_append_drop], by rw [new, t2, List.take_append_drop], by rw [marksA, marksA, dl, t3], by rw [marksB, marksB, cl, t4], by rw [changes, changes, dl, cl, t5], t6, ?_, (by intro h; cases h), fun _ _ _ h => by cases h⟩
      intro h
      have e0 : ∀ (u v : List Line), u.length = v.length → u ≠ [] → v ≠ [] := fun u v h q r => q (List.eq_nil_of_length_eq_zero (by rw [h, r]; rfl))
      refine ⟨h.1.imp (e0 _ _ dl.symm) (e0 _ _ cl.symm), ?_, t7 h.2.2⟩
      rcases h.2.1 with r | ⟨l, m, u, r⟩
      · exact .inl (t8 r)
      · exact .inr (t9 l m u r)
/-- what is compared of a way -/
def seen (K : Line → Line) : List Step → List Step
  | [] => []
  | .keep l m :: s => .keep (K l) (K m) :: seen K s
  | .swap d a :: s => .swap (d.map K) (a.map K) :: seen K s
theorem seen_is (K : Line → Line) (s : List Step) : old (seen K s) = (old s).map K ∧ new (seen K s) = (new s).map K ∧ changes (seen K s) = changes s ∧ (Level K s → Level id (seen K s)) := by
  induction s with
  | nil => exact ⟨rfl, rfl, rfl, fun h => h⟩
  | cons c s ih => cases c with
    | keep l m => exact ⟨by simp [seen, old, ih.1], by simp [seen, new, ih.2.1], by simp [seen, changes, ih.2.2.1], fun h => ⟨h.1, ih.2.2.2 h.2⟩⟩
    | swap d a => exact ⟨by simp [seen, old, ih.1], by simp [seen, new, ih.2.1], by simp [seen, changes, ih.2.2.1], ih.2.2.2⟩
/-- row 0: only equal lines -/
theorem cell_zero {A B : List Line} {s : Nat} (h : Slid A B 0 0 s) : CellIs A B 0 0 (s + 1) := by
  have h3 := h.inB
  refine ⟨fun i j hi hj hij => ?_, .inr ⟨s, by omega, by have := h.inA; omega, by omega⟩⟩
  have : j = i := by omega
  subst this
  constructor
  · intro hn; refine Classical.byContradiction fun q => ?_
    have := Near.diag (A := A) (B := B) (d := 0) (j - (s + 1)) (i := s + 1) (j := s + 1) (by rw [show s + 1 + (j - (s + 1)) = j by omega]; exact hn)
    obtain ⟨e, e1, e2⟩ := this
    have e0 : e = 0 := by omega
    subst e0
    cases e2 with
    | keep a b _ r => refine h.stop a (by omega) ?_; simp only [show 0 + (s - 0) = s by omega]; exact r
  · intro q; have := h.near ⟨0, Nat.le_refl _, .zero⟩ j (by omega); simpa using this
theorem slid_all {A B : List Line} {s : Nat} (h : Slid A B 0 0 s) : (s = A.length ∧ s = B.length) ↔ A = B := by
  constructor
  · intro ⟨h1, h2⟩
    refine List.ext_getElem (by omega) fun k a b => ?_
    obtain ⟨_, _, r⟩ := h.same k (by omega); simpa using r
  · intro q; subst q
    have := h.inA
    refine Classical.byContradiction fun r => h.stop (by omega) (by omega) (by simp)
theorem zig {A B : List Line} {j : Nat} : ∀ i, i ≤ A.length → j ≤ B.length → Reach A B i j (i + j) := by
  have : ∀ j, j ≤ B.length → Reach A B 0 j j := by
    intro j; induction j with | zero => intro _; exact .zero | succ j ih => intro h; exact .ins (ih (by omega)) (by omega)
  intro i; induction i with | zero => intro _ h; simpa using this j h | succ i ih => intro h h'; rw [show i + 1 + j = i + j + 1 by omega]; exact .del (ih (by omega) h') (by omega)
/-- **the marks are those of a shortest way** -/
theorem way_eq {x p A B} (h : Both x p A B) (hAB : A ≠ B) {a b : UInt64} (ha : a.toNat = A.length) (hb : b.toNat = B.length) (N : Nat) (hN : 2 ^ 36 < N) {r : Rows} (hr : r = rows N x p a b 0 1 0 (bpush bnew (slide N x p a b 0 0 + 1))) {o : UInt64} (ho : o = r.d * (r.d + 1) / 2)
    {q : Far} (hq : q = furthest 65536 r.t o r.d 0 0 0) :
    ∃ s, back N r.t a (o - r.d) r.d (if r.ok == 1 then a else q.g - 1) (if r.ok == 1 then b else (if r.ok == 1 then a else q.g - 1) + r.d - 2 * q.k) (ones N (a + b) bnew) = marksA s ++ marksB s ∧ old s = A ∧ new s = B ∧ tidy s ∧ Level id s ∧
      ∀ s', old s' = A → new s' = B → Level id s' → changes s ≤ changes s' ∨ 2000 < changes s' := by
  have hf := h.few
  have sl := slide_eq h ha hb N 0 0 (by simp; omega) (by simp) (by simp)
  simp only [UInt64.toNat_zero] at sl
  have c0 := cell_zero sl
  have no := slid_all sl
  have e1 : (slide N x p a b 0 0 + 1).toNat = (slide N x p a b 0 0).toNat + 1 := by rw [add_nat _ _ (by have := sl.inA; simp; omega)]; rfl
  have t0 : Table A B (bpush bnew (slide N x p a b 0 0 + 1)) 1 := by
    refine ⟨rfl, fun d k h1 h2 => ?_⟩
    have d0 : d = 0 := by cases d with | zero => rfl | succ d => rw [tri] at h2; omega
    subst d0
    have k0 : k = 0 := by omega
    subst k0
    show CellIs A B 0 0 (slide N x p a b 0 0 + 1).toNat
    rw [e1]; exact c0
  have n0 : ¬ Near A B 0 A.length B.length := by
    intro hn
    have : A.length = B.length := by obtain ⟨e, e1, e2⟩ := hn; obtain ⟨m, m1, m2⟩ := e2.parity; omega
    have h1 := (c0.mean _ _ (Nat.le_refl _) (Nat.le_refl _) (by omega)).1 hn
    have := sl.inA
    exact hAB (no.1 ⟨by omega, by omega⟩)
  have R := rows_eq h ha hb N 0 1 0 _ 1 0 rfl rfl (by omega) (by omega) rfl t0 n0 (fun m hm => by omega) (by omega)
  rw [← hr] at R
  obtain ⟨d0, d1, n, T, tn, R⟩ := R
  have tb := tri_big d1
  have o1 : o.toNat = tri r.d.toNat := by
    have := tri_two r.d.toNat
    have m : r.d.toNat * (r.d.toNat + 1) ≤ 4002000 := by omega
    have d2 : (r.d + 1).toNat = r.d.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [ho, UInt64.toNat_div, UInt64.toNat_mul, d2, Nat.mod_eq_of_lt (by omega)]; simp; omega
  have o2 : (o - r.d).toNat = tri (r.d.toNat - 1) := by
    obtain ⟨E, hE⟩ := Nat.exists_eq_succ_of_ne_zero (show r.d.toNat ≠ 0 by omega)
    rw [hE] at o1; rw [Nat.succ_eq_add_one, tri] at o1
    rw [sub_nat _ _ (by omega), hE, show E.succ - 1 = E by omega]; omega
  have o3 : ones N (a + b) bnew = List.replicate (A.length + B.length) 1 := by
    rw [ones_eq N _ _ (by rw [add_nat _ _ (by omega)]; omega), add_nat _ _ (by omega), ha, hb]; rfl
  have least : ∀ s, old s = A → new s = B → Level id s → Reach A B A.length B.length (changes s) := fun s h1 h2 h3 => by
    have := Reach.zero.along s (A := A) (B := B) (by simpa using h1) (by simpa using h2) h3; simpa using this
  rcases R with ⟨ok, h1, h2⟩ | ⟨ok, h1, rfl, h2⟩
  · simp only [ok, beq_self_eq_true, if_true]
    obtain ⟨K, K1, K2⟩ : ∃ K, K ≤ r.d.toNat ∧ A.length + r.d.toNat = B.length + 2 * K := by
      obtain ⟨e, e1, e2⟩ := h1; obtain ⟨m, m1, m2⟩ := e2.parity
      by_cases q : e = r.d.toNat
      · exact ⟨m, by omega, by omega⟩
      · exact absurd ⟨e, by omega, e2⟩ h2
    obtain ⟨s, s1, s2, s3, s4, s6, s5⟩ := back_eq T hf ha N (o - r.d) r.d a b _ K [] rfl d1 tn (fun _ => o2) (by omega) K1 (by rw [ha, hb]; exact h1) (by rw [ha]; simp [old]) (by rw [hb]; simp [new]) trivial trivial (by omega)
    refine ⟨s, by rw [o3, ← s1]; simp [Marks, marksA, marksB, ha, hb], s2, s3, s4, s6, fun s' h3 h4 h5 => .inl ?_⟩
    have := least s' h3 h4 h5
    refine Classical.byContradiction fun q => h2 ⟨_, ?_, this⟩
    simp [changes] at s5; omega
  · have k0 : (r.ok == 1) = false := by rw [ok]; rfl
    simp only [k0, Bool.false_eq_true, if_false]
    have big : 2000 < A.length + B.length := Classical.byContradiction fun q => h2 ⟨_, by omega, zig _ (Nat.le_refl _) (Nat.le_refl _)⟩
    have F := furthest_eq (t := r.t) (o := o) (d := r.d) (by omega) 65536 0 0 0 (by simp; omega) (by simp) (.inl ⟨rfl, fun m h => by simp at h⟩)
    simp only [← hq] at F
    have cells := fun k (hk : k ≤ 2000) => T.right 2000 k hk (by omega)
    rw [h1] at F o1
    simp only [o1] at F
    rcases F with ⟨_, F⟩ | ⟨F1, F2, F3⟩
    · exfalso
      obtain ⟨i, j, i1, j1, ij⟩ : ∃ i j, i ≤ A.length ∧ j ≤ B.length ∧ i + j = 2000 := ⟨min 2000 A.length, 2000 - min 2000 A.length, by omega, by omega, by omega⟩
      have := ((cells i (by omega)).mean i j i1 j1 (by omega)).1 ⟨_, Nat.le_of_eq ij, zig i i1 j1⟩
      rw [F i (by omega)] at this; simp at this
    · have c := cells q.k.toNat F2
      rw [← F3] at c
      have g0 : q.g.toNat ≠ 0 := fun h => F1 (UInt64.toNat_inj.1 h)
      rcases c.place with r0 | ⟨j, j1, j2, j3⟩
      · exact absurd r0 g0
      have i1 : (q.g - 1).toNat = q.g.toNat - 1 := by rw [sub_nat _ _ (by simp; omega)]; rfl
      have k2 : (2 * q.k).toNat = 2 * q.k.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have jj : (q.g - 1 + r.d - 2 * q.k).toNat = j := by rw [sub_nat _ _ (by rw [add_nat _ _ (by omega), k2]; omega), add_nat _ _ (by omega), k2, i1, h1]; omega
      have near := (c.mean (q.g.toNat - 1) j j2 j1 j3).2 (by omega)
      have rest : ¬ (q.g.toNat - 1 = A.length ∧ j = B.length) := fun ⟨u1, u2⟩ => h2 (by rw [← u1, ← u2]; exact near)
      obtain ⟨s, s1, s2, s3, s4, s6, s5⟩ := back_eq T hf ha N (o - r.d) r.d (q.g - 1) (q.g - 1 + r.d - 2 * q.k) 2000 q.k.toNat [.swap (A.drop (q.g.toNat - 1)) (B.drop j)] h1 (Nat.le_refl _) (by omega) (fun _ => by rw [o2, h1]) (by rw [i1, jj]; exact j3) F2 (by rw [i1, jj]; exact near)
        (by rw [i1]; simp [old]) (by rw [jj]; simp [new]) ⟨by
          by_cases u : q.g.toNat - 1 = A.length
          · right; intro v; have := congrArg List.length v; simp at this; omega
          · left; intro v; have := congrArg List.length v; simp at this; omega, .inl rfl, trivial⟩ trivial (by rw [i1, jj]; omega)
      refine ⟨s, by
        rw [o3, ← s1]; congr 1
        simp only [Marks, marksA, marksB, List.append_nil, List.length_drop, i1, jj, ← List.append_assoc, List.replicate_append_replicate]
        congr 1; omega, s2, s3, s4, s6, fun s' h3 h4 h5 => .inr ?_⟩
      have := least s' h3 h4 h5
      exact Classical.byContradiction fun q => h2 ⟨_, by omega, this⟩
theorem either (C : Prop) [Decidable C] (X : List UInt8) (h : X = [] ++ [2]) : (if C then put [] 2 else X) = [] ++ [2] := by
  split; rfl; exact h
theorem say_text (n : Nat) (x : List UInt8) (s : UInt64) (o t : List UInt8) (h : unpack n s = t) : say n x s o = o ++ t := by rw [say_eq, h]
/-- **`diff` does what `Does` says, and its last byte is the exit status.** For all arguments without a 0 byte, at most 255, and all files -/
theorem diff_correct (args : List (List UInt8)) (f g : List UInt8) (h : Fine args [f, g] []) : ∃ out status, m (block args [f, g] []) = out ++ [status] ∧ Does args f g out status := by
  have op := fun q => opt_eq (f := 0x6263666575716461) (w := 0x4355) (F := [97, 100, 113, 117, 101, 102, 99, 98]) (W := [85, 67]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  have hx := h.size
  have hw := (block_at h).1.le
  generalize block args [f, g] [] = x at *
  have opU := op 85; have opQ := op 113; have opu := op 117; have ope := op 101; have opf := op 102; have opC := op 67; have opc := op 99; have opb := op 98
  simp only [show UInt8.toUInt64 85 = 85 from rfl, show UInt8.toUInt64 113 = 113 from rfl, show UInt8.toUInt64 117 = 117 from rfl, show UInt8.toUInt64 101 = 101 from rfl, show UInt8.toUInt64 102 = 102 from rfl, show UInt8.toUInt64 67 = 67 from rfl, show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 98 = 98 from rfl] at opU opQ opu ope opf opC opc opb
  delta m
  have pos : (argsEnd x + 4).toNat = (argsEnd x).toNat + 4 := add_nat _ _ (by simp; omega)
  extract_lets S y ed fw r z uni con c d2 r1 r2 e p0 a pp b pf gg q' d ok o h' i j f' o1 o2 o3 o4
  change Right x S _ _ _ y _ at opU
  change Right x S _ _ _ _ _ at opQ
  change Right x S _ _ _ _ _ at opu
  change Right x S _ _ _ z _ at opC
  simp only [Does, asked]
  generalize optOf x 0x6263666575716461 0x4355 113 = yq at *
  match ho : options [97, 100, 113, 117, 101, 102, 99, 98] [85, 67] [] args with
  | none => rw [ho] at opU; have h0 : r = 0 := opU; exact ⟨[], 2, by rw [if_pos (by simp [h0])]; rfl, rfl, rfl⟩
  | some (l, []) => rw [ho] at opU; exact ⟨[], 2, by rw [if_pos (by have : r = S := (ops_end opU.2.1).2 rfl; simp [this])]; rfl, rfl, rfl⟩
  | some (l, [p]) =>
    rw [ho] at opU; obtain ⟨k0, k1, k2, _⟩ := opU
    change r ≠ 0 at k0; change Seg x r S _ at k1
    have n1 : ¬ r = S := by rw [ops_end k1]; simp
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    change Seg x r r1 p at g1; change Seg x (r1 + 1) S _ at g3
    exact ⟨[], 2, by rw [if_neg (by simp [k0, n1])]; exact either _ _ (by rw [if_pos (by simp [g3.nil_eq])]; rfl), rfl, rfl⟩
  | some (l, p :: q :: z :: ws) =>
    rw [ho] at opU; obtain ⟨k0, k1, k2, _⟩ := opU
    change r ≠ 0 at k0; change Seg x r S _ at k1
    have n1 : ¬ r = S := by rw [ops_end k1]; simp
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    change Seg x r r1 p at g1; change Seg x (r1 + 1) S _ at g3
    obtain ⟨u1, u2, u3, u4⟩ := arg_step g3 (k2 q (by simp))
    change Seg x (r1 + 1) r2 q at u1; change Seg x (r2 + 1) S _ at u3
    refine ⟨[], 2, ?_, rfl, rfl⟩
    rw [if_neg (by simp [k0, n1])]
    refine either _ _ ?_
    by_cases w : (r1 + 1 == S || decide (1099511627776 < c) || decide (1099511627776 < d2)) = true
    · rw [if_pos w]; rfl
    · rw [if_neg w, if_pos (by simp; rw [ops_end u3]; simp)]; rfl
  | some (l, [p, q]) =>
    rw [ho] at opU opQ opu ope opf opC opc opb
    have vU := opU.given; have vQ := opQ.given; have vu := opu.given
    have nU := numOpt_eq 85 3 (by decide) opU
    obtain ⟨k0, k1, k2, _⟩ := opU
    change r ≠ 0 at k0; change Seg x r S _ at k1
    have n1 : ¬ r = S := by rw [ops_end k1]; simp
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    change Seg x r r1 p at g1; change Seg x (r1 + 1) S _ at g3
    obtain ⟨u1, u2, u3, u4⟩ := arg_step g3 (k2 q (by simp))
    change Seg x (r1 + 1) r2 q at u1; change Seg x (r2 + 1) S _ at u3
    rw [if_neg (by simp [k0, n1])]
    have flag : ∀ (c : UInt64) (q : UInt8), ((optOf x 0x6263666575716461 0x4355 c).val = 0 ↔ valueOf q l = none) → optOn x c = (if has q l then 1 else 0) := fun c q h => by
      unfold optOn has
      by_cases z : (optOf x 0x6263666575716461 0x4355 c).val = 0
      · rw [if_pos (by simpa using z), h.1 z]; rfl
      · rw [if_neg (by simpa using z)]
        cases v : valueOf q l with
        | none => exact absurd (h.2 v) z
        | some _ => rfl
    have hed : ed = (if has 101 l then 1 else 0) := flag 101 101 (by rw [ope.given])
    have hfw : fw = (if has 102 l then 1 else 0) := flag 102 102 (by rw [opf.given])
    have h117 : optOn x 117 = (if has 117 l then 1 else 0) := flag 117 117 (by rw [vu])
    have vC := opC.given; have vc := opc.given
    have nC := numOpt_eq 67 3 (by decide) opC
    have given : ∀ (v : UInt64) (q : UInt8), (v = 0 ↔ valueOf q l = none) → (v != 0) = has q l := fun v q h => by
      have z : (v == 0) = !has q l := by
        unfold has
        cases w : valueOf q l with
        | none => rw [beq_iff_eq.2 (h.2 w)]; rfl
        | some _ => rw [beq_eq_false_iff_ne.2 (fun z => by rw [h.1 z] at w; cases w)]; rfl
      rw [bne, z, Bool.not_not]
    have hy : (y.val != 0) = has 85 l := given _ 85 vU
    have hz : (z.val != 0) = has 67 l := given _ 67 vC
    have h99 : optOn x 99 = (if has 99 l then 1 else 0) := flag 99 99 (by rw [vc])
    have huni : uni = (if has 85 l || has 117 l then 1 else 0) := by
      show (if (y.val != 0) = true then 1 else optOn x 117) = _
      rw [hy, h117]; cases has 85 l <;> rfl
    have hcon : con = (if has 67 l || has 99 l then 1 else 0) := by
      show (if (z.val != 0) = true then 1 else optOn x 99) = _
      rw [hz, h99]; cases has 67 l <;> rfl
    have confl : (ed + fw == 2 || ed + fw == 1 && (uni == 1 || con == 1) || uni == 1 && con == 1) =
        (has 101 l && has 102 l || (has 101 l || has 102 l) && ((has 85 l || has 117 l) || (has 67 l || has 99 l)) || (has 85 l || has 117 l) && (has 67 l || has 99 l)) := by
      rw [hed, hfw, huni, hcon]
      generalize (has 85 l || has 117 l) = uu
      generalize (has 67 l || has 99 l) = cc
      cases has 101 l <;> cases has 102 l <;> cases uu <;> cases cc <;> rfl
    generalize bd : (has 101 l && has 102 l || (has 101 l || has 102 l) && ((has 85 l || has 117 l) || (has 67 l || has 99 l)) || (has 85 l || has 117 l) && (has 67 l || has 99 l)) = bad at confl
    by_cases isBad : bad = true
    · have yes : (ed + fw == 2 || ed + fw == 1 && (uni == 1 || con == 1) || uni == 1 && con == 1) = true := by rw [confl]; exact isBad
      refine ⟨[], 2, by rw [if_pos yes]; rfl, ?_⟩
      dsimp only
      rw [bd]
      generalize numberOr 3 (valueOf 85 l) = n1
      generalize numberOr 3 (valueOf 67 l) = n2
      cases n1 <;> cases n2 <;> (try simp only [if_pos isBad]) <;> first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩
    have no : ¬ (ed + fw == 2 || ed + fw == 1 && (uni == 1 || con == 1) || uni == 1 && con == 1) = true := by rw [confl]; exact isBad
    rw [if_neg no]
    have nc : c.toNat = (numberOr 3 (valueOf 85 l)).getD 2199023255552 := nU
    have nk : d2.toNat = (numberOr 3 (valueOf 67 l)).getD 2199023255552 := nC
    have w1 : (r1 + 1 == S) = false := by rw [beq_eq_false_iff_ne]; exact fun z => by have := (ops_end g3).1 z; simp at this
    rw [w1, Bool.false_or]
    cases hn : numberOr 3 (valueOf 85 l) with
    | none => rw [hn] at nc; simp at nc; exact ⟨[], 2, by rw [if_pos (by simp [lt64]; omega)]; rfl, by simp [hn]⟩
    | some C =>
    cases hk : numberOr 3 (valueOf 67 l) with
    | none => rw [hk] at nk; simp at nk; exact ⟨[], 2, by rw [if_pos (by simp [lt64]; omega)]; rfl, by simp [hn, hk]⟩
    | some K =>
      rw [hn] at nc; simp at nc
      have hC : C ≤ 1099511627776 := by
        cases hv : valueOf 85 l with
        | none => rw [hv] at hn; simp [numberOr] at hn; omega
        | some a => rw [hv] at hn; exact number_le hn
      rw [hk] at nk; simp at nk
      have hK : K ≤ 1099511627776 := by
        cases hv : valueOf 67 l with
        | none => rw [hv] at hk; simp [numberOr] at hk; omega
        | some a => rw [hv] at hk; exact number_le hk
      rw [if_neg (by simp [lt64]; omega), if_neg (by simp [u3.nil_eq])]
      simp only [hn, hk, bd, if_neg isBad]
      -- the lines
      have fit := two_fit p1 p2
      have hx' : len' x < 2 ^ 33 := by unfold len'; omega
      obtain ⟨t1, s1, s2, _, s4⟩ := starts_eq f (len' x) (argsEnd x + 4) bnew p1 (by have := p1.le; unfold len'; omega)
      obtain ⟨t2, z1, z2, _, z4⟩ := starts_eq g (len' x) (e + 4) p0 p2 (by
        have := p1.le; have := p2.le
        have : (argsEnd x + 4 + size x (argsEnd x) + 4).toNat = (argsEnd x + 4 + size x (argsEnd x)).toNat + 4 := add_nat _ _ (by rw [show (4 : UInt64).toNat = 4 from rfl]; omega)
        unfold len'; omega)
      change p0 = _ at s1; change pp = _ at z1
      have l1 := cuts_count f; have l2 := cuts_count g
      have s0 : p0 = t1 := by rw [s1]; rfl
      rw [s0] at z1
      have ha : a.toNat = (cuts f).length := by
        show (bsize p0 - 1).toNat = _
        have := size_at p0 (by rw [s0, s2]; omega)
        rw [sub_nat _ _ (by rw [this, s0, s2]; simp), this, s0, s2]; simp
      have hb : b.toNat = (cuts g).length := by
        show (bsize pp - a - 2).toNat = _
        have := size_at pp (by rw [z1, List.length_append, s2, z2]; omega)
        have hh : (bsize pp - a).toNat = (cuts g).length + 2 := by rw [sub_nat _ _ (by rw [this, z1, List.length_append]; omega), this, z1, List.length_append]; omega
        rw [sub_nat _ _ (by rw [hh]; simp), hh]; simp
      have L0 : Lines x pp (cuts f) (cuts g) := by rw [z1]; exact both_eq s4 s2 z4 z2 (by omega)
      have plen : pp.length = (cuts f).length + 1 + ((cuts g).length + 1) := by rw [z1, List.length_append, s2, z2]
      have h98 : optOn x 98 = (if has 98 l then 1 else 0) := flag 98 98 (by rw [opb.given])
      have Lf : Lines x pf (cuts f) (cuts g) := L0.more (optOn x 98) plen
      have fl : folds pf = has 98 l := by
        have : pf.getD (pf.length - 1) 0 = optOn x 98 := by
          show (pp ++ [optOn x 98]).getD ((pp ++ [optOn x 98]).length - 1) 0 = _
          rw [getD_right _ _ _ (by simp), show (pp ++ [optOn x 98]).length - 1 - pp.length = 0 by simp]; rfl
        rw [folds, this, h98]; cases has 98 l <;> rfl
      have pfl : pf.length = pp.length + 1 := by show (pp ++ [optOn x 98]).length = _; simp
      have B : Both x pf ((cuts f).map (key (has 98 l))) ((cuts g).map (key (has 98 l))) :=
        ⟨_, _, Lf, by omega, by rw [pfl, plen]; omega, by rw [fl], by rw [fl]⟩
      generalize hK : key (has 98 l) = K at B ⊢
      have ha' : a.toNat = ((cuts f).map K).length := by rw [List.length_map]; exact ha
      have hb' : b.toNat = ((cuts g).map K).length := by rw [List.length_map]; exact hb
      have sl := slide_eq B ha' hb' 1099511627776 0 0 (by simp; omega) (by simp) (by simp)
      change Slid _ _ _ _ gg.toNat at sl
      have eqs := slid_all sl
      by_cases hfg : (cuts f).map K = (cuts g).map K
      · refine ⟨[], 0, ?_, by simp [hfg]⟩
        have := eqs.2 hfg
        rw [if_pos (by simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, ha', hb']; exact this)]; rfl
      rw [if_neg (by
        simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, ha', hb']
        intro r; exact hfg (eqs.1 r))]
      obtain ⟨s0, m1, o0, n0, t0, lv0, short⟩ := way_eq B hfg ha' hb' 1099511627776 (by decide) (r := q') rfl (o := o) rfl (q := h') rfl
      change f' = _ at m1
      obtain ⟨s, q1, q2, q3, q4, q5, q6, q7, _, _⟩ := lift K s0 (cuts f) (cuts g) o0 n0 lv0
      have W : Way (has 98 l) f g s := by
        refine ⟨q1, q2, by rw [hK]; exact q6, q7 t0, fun s' h1 h2 h3 => ?_⟩
        rw [hK] at h3
        have v := seen_is K s'
        have := short (seen K s') (by rw [v.1, h1]) (by rw [v.2.1, h2]) (v.2.2.2 h3)
        rwa [v.2.2.1, ← q5] at this
      rw [← q3, ← q4] at m1
      simp only [if_neg hfg]
      by_cases hq : has 113 l = true
      · refine ⟨_, 1, ?_, rfl, s, W, rfl⟩
        have : yq.val ≠ 0 := fun r => by rw [vQ] at r; simp [has, r] at hq
        rw [if_pos (by simpa using this), copy_all g1, copy_all u1, say_text 8 x _ _ (text "differ") (by decide), say_text 8 x _ _ (text " and ") (by decide), say_text 8 x _ _ (text "Files ") (by decide)]
        simp only [hq, if_true, Form.shows, put_eq]
        simp [show text " differ\n" = 32 :: text "differ" ++ [10] by decide]
      · have : yq.val = 0 := by rw [vQ]; simpa [has] using hq
        rw [if_neg (by simpa using this)]
        have tl := tidy_len W.clean
        rw [W.from', W.to'] at tl
        have H : Here (cuts f) (cuts g) f' (0 : UInt64).toNat (0 : UInt64).toNat s := ⟨⟨[], [], by rw [m1]; rfl, rfl, rfl⟩, by simpa using W.from', by simpa using W.to', by simp, by simp⟩
        have e1 : (ed == 1) = has 101 l := by rw [hed]; cases has 101 l <;> rfl
        have e2 : (fw == 1) = has 102 l := by rw [hfw]; cases has 102 l <;> rfl
        by_cases he : has 101 l = true
        · refine ⟨_, 1, ?_, rfl, s, W, rfl⟩
          rw [if_pos (by rw [e1]; exact he)]
          have U := edScript_eq Lf ha hb 1099511627776 0 0 s [] H W.clean (by omega) (by omega)
          rw [U]; simp only [if_neg hq, if_pos he, Form.shows, put_eq]; rfl
        rw [if_neg (by rw [e1]; exact he)]
        by_cases hf2 : has 102 l = true
        · refine ⟨_, 1, ?_, rfl, s, W, rfl⟩
          rw [if_pos (by rw [e2]; exact hf2)]
          have U := forward_eq Lf ha hb 1099511627776 0 0 s [] H W.clean (by omega) (by omega)
          rw [U]; simp only [if_neg hq, if_neg he, if_pos hf2, Form.shows, put_eq]; rfl
        rw [if_neg (by rw [e2]; exact hf2)]
        have e3 : (con == 1) = (has 67 l || has 99 l) := by rw [hcon]; cases (has 67 l || has 99 l) <;> rfl
        have e4 : (uni == 0) = !(has 85 l || has 117 l) := by rw [huni]; cases (has 85 l || has 117 l) <;> rfl
        by_cases hco : (has 67 l || has 99 l) = true
        · refine ⟨_, 1, ?_, rfl, s, W, rfl⟩
          rw [if_pos (by rw [e3]; exact hco)]
          have U := context_eq Lf ha hb (c := d2) (by omega) 1099511627776 (s.length + 1) 0 0 s o2 H W.clean (by omega) (by omega) (by omega)
          rw [U, nk]
          have r2' : o2 = text "*** " ++ p ++ text "\n--- " ++ q ++ [10] := by
            show put (copy (len' x) x (r1 + 1) r2 (say 8 x 0x202d2d2d (put (copy (len' x) x y.ops r1 (say 8 x 0x202a2a2a [])) 10))) 10 = _
            rw [copy_all g1, copy_all u1, say_text 8 x _ _ (text "--- ") (by decide), say_text 8 x _ _ (text "*** ") (by decide), show text "\n--- " = 10 :: text "--- " by decide]; simp [put]
          rw [r2']; simp only [if_neg hq, if_neg he, if_neg hf2, if_pos hco, Form.shows, put_eq]; rfl
        rw [if_neg (by rw [e3]; exact hco)]
        by_cases hu : has 85 l || has 117 l
        · refine ⟨_, 1, ?_, rfl, s, W, rfl⟩
          rw [if_neg (by rw [e4, hu]; decide)]
          have U := unified_eq Lf ha hb (c := c) (by omega) 1099511627776 (s.length + 1) 0 0 s o4 H W.clean (by omega) (by omega) (by omega)
          rw [U, nc]
          have r2' : o4 = text "--- " ++ p ++ text "\n+++ " ++ q ++ [10] := by
            show put (copy (len' x) x (r1 + 1) r2 (say 8 x 0x202b2b2b (put (copy (len' x) x y.ops r1 (say 8 x 0x202d2d2d [])) 10))) 10 = _
            rw [copy_all g1, copy_all u1, say_text 8 x _ _ (text "+++ ") (by decide), say_text 8 x _ _ (text "--- ") (by decide), show text "\n+++ " = 10 :: text "+++ " by decide]; simp [put]
          rw [r2']; simp only [if_neg hq, if_neg he, if_neg hf2, if_neg hco, if_pos hu, Form.shows, put_eq]; rfl
        · refine ⟨_, 1, ?_, rfl, s, W, rfl⟩
          rw [if_pos (by rw [e4, Bool.eq_false_iff.2 hu]; rfl)]
          have U := normal_eq Lf ha hb 1099511627776 0 0 s [] H W.clean (by omega) (by omega)
          rw [U]; simp only [if_neg hq, if_neg he, if_neg hf2, if_neg hco, if_neg hu, Form.shows, put_eq]; rfl

-- uses: MemPat
/-! ### Splitting -/
theorem Keep.symm {h h' : Buf} {a b : Nat} (k : Keep h h' a b) : Keep h' h a b := ⟨k.1.symm, fun i hi => (k.2 i hi).symm⟩
/-- The pieces `ps` stand from the cell t on; their texts are those of h0, between p and q -/
def Pieces (h0 h : Buf) (t : Nat) (p q : UInt64) (ps : List Bytes) : Prop :=
  ∀ (i : Nat) w, ps[i]? = some w → h.getD (t + 3 * i) 0 = 4 ∧ Str h0 (h.getD (t + 3 * i + 1) 0) (h.getD (t + 3 * i + 2) 0) w ∧ p.toNat ≤ (h.getD (t + 3 * i + 1) 0).toNat ∧ (h.getD (t + 3 * i + 2) 0).toNat ≤ q.toNat
def Split' (h0 h : Buf) (t m p q : UInt64) (ps : List Bytes) (j : Join) : Prop :=
  j.ok = 0 ∨ j.ok = 1 ∧ j.t.toNat = t.toNat + 3 * ps.length ∧ Keep h j.h t.toNat j.t.toNat ∧ j.t.toNat ≤ m.toNat ∧ Pieces h0 j.h t.toNat p q ps
theorem Split'.none {h0 h t m p q} (h1 : t.toNat ≤ m.toNat) : Split' h0 h t m p q [] ⟨h, t, 1⟩ := .inr ⟨rfl, rfl, Keep.refl _ _ _, h1, fun i w hw => by simp at hw⟩
theorem Split'.cons {h0 h t m p q a b w ps j} (hh : h.length < 2 ^ 32) (hm : m.toNat ≤ h.length) (rm : t.toNat + 3 < m.toNat) (s : Str h0 a b w) (ha : p.toNat ≤ a.toNat) (hb : b.toNat ≤ q.toNat) (r : Split' h0 (put3 h t 4 a b) (t + 3) m p q ps j) :
    Split' h0 h t m p q (w :: ps) j := by
  rcases r with r | ⟨r1, r2, r3, r4, r5⟩
  · exact .inl r
  · obtain ⟨_, _, t3⟩ := add3 (t := t) (by omega)
    obtain ⟨k0, c0, c1, c2⟩ := put3_eq h t 4 a b (by omega) (by omega)
    rw [t3] at r2 r3 r5
    refine .inr ⟨r1, by simp only [List.length_cons]; omega, k0.then r3 (by omega) (by omega), r4, fun i u hu => ?_⟩
    cases i with
    | zero =>
      cases hu
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [r3.cells (.inl (by omega)), r3.cells (.inl (by omega)), r3.cells (.inl (by omega)), c0, c1, c2]; exact ⟨rfl, s, ha, hb⟩
    | succ i => have := r5 i u (by simpa using hu); rwa [show t.toNat + 3 + 3 * i = t.toNat + 3 * (i + 1) by omega] at this
/-- the test for room -/
theorem room3 {m t : UInt64} (h : t.toNat ≤ m.toNat) : (!decide (3 < m - t)) = !decide (t.toNat + 3 < m.toNat) := by
  congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, lt64, sub_nat _ _ h]; simp only [UInt64.reduceToNat]; omega
theorem splitChar_eq (c : UInt8) (l : Bytes) : ∀ a, splitChar c a l = (a ++ l.takeWhile (fun d => decide (d ≠ c))) :: match l.dropWhile (fun d => decide (d ≠ c)) with | [] => [] | _ :: r => splitChar c [] r := by
  induction l with
  | nil => intro a; simp [splitChar]
  | cons d l ih =>
    intro a; rw [splitChar]
    by_cases e : d = c
    · subst e; simp
    · rw [if_neg e, ih]; simp [e]
theorem blanks_skip (l : Bytes) : splitBlanks l = splitBlanks (l.dropWhile isBlank') := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.dropWhile_cons]
    cases e : isBlank' d with
    | true => rw [if_pos rfl, ← ih]; show splitBlanks.go [] (d :: l) = splitBlanks.go [] l; rw [splitBlanks.go, if_pos e, if_pos rfl]
    | false => rw [if_neg (by decide)]
theorem blanks_word (l : Bytes) : ∀ a, a ≠ [] → splitBlanks.go a l = (a ++ l.takeWhile (fun d => !isBlank' d)) :: splitBlanks (l.dropWhile (fun d => !isBlank' d)) := by
  induction l with
  | nil => intro a h; rw [splitBlanks.go, if_neg h]; simp [splitBlanks, splitBlanks.go]
  | cons d l ih =>
    intro a h; rw [splitBlanks.go, List.takeWhile_cons, List.dropWhile_cons]
    cases e : isBlank' d with
    | true => rw [if_pos rfl, if_neg h]; simp only [Bool.not_true, Bool.false_eq_true, if_false, List.append_nil]; rw [show splitBlanks (d :: l) = splitBlanks l by rw [blanks_skip, blanks_skip l, List.dropWhile_cons, e]; rfl]; rfl
    | false => rw [if_neg (by decide), ih _ (by simp)]; simp
section
variable {h0 : Buf} {t0 : Nat} {m p q : UInt64} (hh : h0.length < 2 ^ 32) (hm : m.toNat ≤ h0.length)
include hh hm
theorem splitE_eq (w : Bytes) : ∀ (n : Nat) (i t : UInt64) (h : Buf), Keep h0 h t0 2000000 → Str h0 i q w → q.toNat ≤ t0 → p.toNat ≤ i.toNat → t0 ≤ t.toNat → t.toNat ≤ m.toNat → m.toNat ≤ 2000000 → w.length < n → Split' h0 h t m p q (w.map ([·])) (splitE n i q t m h) := by
  induction w with
  | nil =>
    intro n i t h k s _ _ _ tm _ hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [splitE, if_pos (by simpa using s.nil.2)]; exact Split'.none tm
  | cons c w ih =>
    intro n i t h k s hq hp ht tm m2 hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    have l3 := h3.le
    rw [splitE, if_neg (by simpa using h1), room3 tm]
    by_cases rm : t.toNat + 3 < m.toNat
    rotate_left
    · rw [if_pos (by simpa using rm)]; exact .inl rfl
    rw [if_neg (by simpa using rm)]
    obtain ⟨_, _, t3⟩ := add3 (t := t) (by omega)
    have k0 := (put3_eq h t 4 i (i + 1) (by rw [k.1]; omega) (by rw [k.1]; omega)).1
    exact Split'.cons (by rw [k.1]; exact hh) (by rw [k.1]; exact hm) rm (Str.one c (by omega) hh h2) hp (by omega) (ih n (i + 1) (t + 3) _ ((k.trans k0).wide _ _ (by omega) (by omega)) h3 hq (by omega) (by omega) (by omega) m2 (by simpa using hn))
theorem splitC_eq (c : UInt8) (len : Nat) : ∀ (w : Bytes), w.length ≤ len → ∀ (n : Nat) (i t : UInt64) (h : Buf), Keep h0 h t0 2000000 → Str h0 i q w → q.toNat ≤ t0 → p.toNat ≤ i.toNat → t0 ≤ t.toNat → t.toNat ≤ m.toNat → m.toNat ≤ 2000000 → w.length < n →
    Split' h0 h t m p q (splitChar c [] w) (splitC n c.toUInt64 i q t m h) := by
  induction len with
  | zero => ?_
  | succ len ih => ?_
  all_goals
    intro w hw n i t h k s hq hp ht tm m2 hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [splitC, room3 tm]
    by_cases rm : t.toNat + 3 < m.toNat
    rotate_left
    · rw [if_pos (by simpa using rm)]; exact .inl rfl
    rw [if_neg (by simpa using rm)]; dsimp only
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    rw [hN]
    have ls := s.le
    obtain ⟨r1, r2⟩ := passing (h := h) (e := q) (fun d => decide (d ≠ c)) (fun n i => charNext n h c.toUInt64 i q) (fun _ => by simp only [charNext]) (fun n i z => by simp only [charNext]; rw [if_neg (by simp [z])])
      (fun n i d z g => by simp only [charNext]; rw [g]; by_cases e : d = c <;> simp [e, z, bne, u64_eq]) w N i (k.str s (.inl hq)) (by omega)
    generalize charNext N h c.toUInt64 i q = j at r1 r2 ⊢
    have l1 := r1.le; have l2 := r2.le
    have r1' := k.symm.str r1 (.inl (by omega))
    rw [splitChar_eq, List.nil_append]
    obtain ⟨_, _, t3⟩ := add3 (t := t) (by omega)
    have k0 := (put3_eq h t 4 i j (by rw [k.1]; omega) (by rw [k.1]; omega)).1
    have hl := congrArg List.length (List.takeWhile_append_dropWhile (p := fun d => decide (d ≠ c)) (l := w))
    rw [List.length_append] at hl
    cases hd : w.dropWhile (fun d => decide (d ≠ c)) with
    | nil =>
      rw [hd] at r2
      rw [if_neg r2.nil.2]
      exact Split'.cons (by rw [k.1]; exact hh) (by rw [k.1]; exact hm) rm r1' hp (by omega) (Split'.none (by omega))
    | cons d r =>
      rw [hd] at r2 hl
      obtain ⟨g1, g2, g3, g4⟩ := r2.cons
      simp only [List.length_cons] at hl
      rw [if_pos g1]
      first
      | omega
      | exact Split'.cons (by rw [k.1]; exact hh) (by rw [k.1]; exact hm) rm r1' hp (by omega) (ih r (by omega) n (j + 1) (t + 3) _ ((k.trans k0).wide _ _ (by omega) (by omega)) (k.symm.str g3 (.inl hq)) hq (by omega) (by omega) (by omega) m2 (by omega))
theorem splitB_eq (len : Nat) : ∀ (w : Bytes), w.length ≤ len → ∀ (n : Nat) (i t : UInt64) (h : Buf), Keep h0 h t0 2000000 → Str h0 i q w → q.toNat ≤ t0 → p.toNat ≤ i.toNat → t0 ≤ t.toNat → t.toNat ≤ m.toNat → m.toNat ≤ 2000000 → w.length < n →
    Split' h0 h t m p q (splitBlanks w) (splitB n i q t m h) := by
  induction len with
  | zero => ?_
  | succ len ih => ?_
  all_goals
    intro w hw n i t h k s hq hp ht tm m2 hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    rw [splitB, hN]; dsimp only
    have ls := s.le
    obtain ⟨b1, b2⟩ := blkEnd_eq N (k.str s (.inl hq)) (by omega)
    generalize blkEnd N h i q = i1 at b1 b2 ⊢
    have l1 := b1.le; have l2 := b2.le
    have hl := congrArg List.length (List.takeWhile_append_dropWhile (p := isBlank') (l := w))
    rw [List.length_append] at hl
    rw [blanks_skip]
    have first' : ∀ d r, w.dropWhile isBlank' = d :: r → isBlank' d = false := by
      intro d r e; have := List.head?_dropWhile_not isBlank' w; rw [e] at this; simpa using this
    generalize w.dropWhile isBlank' = u at b2 l2 hl first' ⊢
    cases u with
    | nil => rw [if_pos (by simpa using b2.nil.2)]; exact Split'.none tm
    | cons d r =>
      have nb := first' d r rfl
      obtain ⟨g1, g2, g3, g4⟩ := b2.cons
      simp only [List.length_cons] at hl l2
      rw [if_neg (by simpa using g1), room3 tm]
      by_cases rm : t.toNat + 3 < m.toNat
      rotate_left
      · rw [if_pos (by simpa using rm)]; exact .inl rfl
      rw [if_neg (by simpa using rm)]
      have word : splitBlanks (d :: r) = (d :: r).takeWhile (fun d => !isBlank' d) :: splitBlanks ((d :: r).dropWhile (fun d => !isBlank' d)) := by
        show splitBlanks.go [] (d :: r) = _
        rw [splitBlanks.go, if_neg (by simp [nb]), List.nil_append, blanks_word r [d] (by simp), List.takeWhile_cons, List.dropWhile_cons, nb]; rfl
      rw [word]
      obtain ⟨r1, r2⟩ := passing (h := h) (e := q) (fun d => !isBlank' d) (fun n i => blkNext n h i q) (fun _ => by simp only [blkNext]) (fun n i z => by simp only [blkNext]; rw [if_neg (by simp [z])])
        (fun n i d z g => by
          simp only [blkNext]; rw [g]
          have e : (isBlk d.toUInt64 == 0) = !isBlank' d := by rw [← isBlk_eq]; unfold isBlk; split <;> rfl
          rw [e]; cases isBlank' d <;> simp [z]) (d :: r) N i1 b2 (by simp only [List.length_cons]; omega)
      generalize blkNext N h i1 q = j at r1 r2 ⊢
      have l1 := r1.le; have l3 := r2.le
      have r1' := k.symm.str r1 (.inl (by omega))
      obtain ⟨_, _, t3⟩ := add3 (t := t) (by omega)
      have k0 := (put3_eq h t 4 i1 j (by rw [k.1]; omega) (by rw [k.1]; omega)).1
      have less : ((d :: r).dropWhile (fun d => !isBlank' d)).length ≤ r.length := by
        rw [List.dropWhile_cons, nb]; simp only [Bool.not_false, if_true]; exact (List.dropWhile_sublist _).length_le
      first
      | omega
      | exact Split'.cons (by rw [k.1]; exact hh) (by rw [k.1]; exact hm) rm r1' (by omega) (by omega) (ih _ (by omega) n j (t + 3) _ ((k.trans k0).wide _ _ (by omega) (by omega)) (k.symm.str r2 (.inl hq)) hq (by omega) (by omega) (by omega) m2 (by omega))
end
theorem cut_eq {h : Buf} {i e : UInt64} {w : Bytes} (st : Str h i e w) (p q : UInt64) (a b : Nat) (hp : p.toNat = i.toNat + a) (hq : q.toNat = i.toNat + b) (h1 : a ≤ b) (h2 : b ≤ w.length) : Str h p q (cutText w a b) := st.piece p q a b hp hq h1 h2
/-- the pieces between the matches of a pattern -/
theorem splitP_eq {h0 : Buf} {t0 : Nat} {m p q z : UInt64} {n0 : Nat} {s w : Bytes} {P : Pat} (hh : h0.length < 2 ^ 32) (hm : m.toNat ≤ h0.length) (s0 : Str h0 p q w) (hq : q.toNat ≤ t0) (m2 : m.toNat ≤ 2000000) (n : Nat) :
    ∀ (N : Nat) (i j t : UInt64) (a b : Nat) (v h : Buf), w.length + 2 ≤ n + b → n ≤ N → i.toNat = p.toNat + a → j.toNat = p.toNat + b → a ≤ b → a ≤ w.length → b ≤ w.length + 1 → Keep h0 h t0 2000000 → t0 ≤ t.toNat → t.toNat ≤ m.toNat → Slot n0 v z s P → v.length < 2 ^ 22 →
      let y := splitP N z p i j q t m v h
      Split' h0 h t m p q (splitPat P w n a b) ⟨y.h, y.t, y.ok⟩ ∧ (y.ok = 1 → Same' n0 v y.b) := by
  have l0 := s0.le
  induction n with
  | zero => intro N i j t a b v h _; omega
  | succ n ih =>
    intro N i j t a b v h hn hN hi hj ab aw bw k ht tm S vl
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    rw [splitP, splitPat]; dsimp only
    rw [room3 tm]
    by_cases rm : t.toNat + 3 < m.toNat
    rotate_left
    · rw [if_pos (show (!decide (t.toNat + 3 < m.toNat)) = true by simpa using rm)]; exact ⟨.inl rfl, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
    rw [if_neg (show ¬ (!decide (t.toNat + 3 < m.toNat)) = true by simpa using rm)]
    obtain ⟨_, _, t3⟩ := add3 (t := t) (by omega)
    have last : Split' h0 h t m p q [w.drop a] ⟨put3 h t 4 i q, t + 3, 1⟩ := by
      have sl : Str h0 i q (w.drop a) := by have := cut_eq s0 i q a w.length hi (by omega) aw (Nat.le_refl _); exact this.of_eq (by rw [cutText]; first | (rw [List.take_of_length_le (by simp)]) | simp)
      exact Split'.cons (by rw [k.1]; exact hh) (by rw [k.1]; exact hm) rm sl (by omega) (Nat.le_refl _) (Split'.none (by omega))
    by_cases en : w.length < b
    · rw [if_pos en, if_pos (show q < j by rw [lt64]; omega)]; refine ⟨last, fun _ => ⟨?_, vl, fun _ _ => rfl⟩⟩
      obtain ⟨pre, lg, post, h1, _, _, f, h5⟩ := S; rw [h1]; exact h5 lg f rfl
    rw [if_neg en, if_neg (show ¬ q < j by rw [lt64]; omega)]
    have F := S.find vl (k.str s0 (.inl hq)) (by rw [k.1]; exact hh) b hj (by omega)
    generalize first h z p j q v = g at F ⊢
    obtain ⟨⟨F1, F2⟩, F3⟩ := F
    cases fm : firstMatch P w b with
    | none => rw [fm] at F3; have F3 : g.k = 0 := F3; rw [if_pos (show (g.k == 0) = true by simpa using F3)]; exact ⟨last, fun _ => F1⟩
    | some xy =>
      obtain ⟨x, y⟩ := xy
      rw [fm] at F3; obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F3
      rw [if_neg (show ¬ (g.k == 0) = true by simpa using f1)]
      have e : (q + 1 - g.k == g.t) = decide (x = y) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; omega
      rw [e]; dsimp only
      have y1 : (g.t + 1).toNat = g.t.toNat + 1 := (add3 (t := g.t) (by omega)).1
      by_cases xy : x = y
      · rw [if_pos xy, if_pos (show decide (x = y) = true by simpa using xy)]
        obtain ⟨r1, r2⟩ := ih N i (g.t + 1) t a (y + 1) g.b h (by omega) (by omega) hi (by omega) (by omega) aw (by omega) k ht tm F2 F1.small
        exact ⟨r1, fun z => F1.trans (r2 z)⟩
      · rw [if_neg xy, if_neg (show ¬ decide (x = y) = true by simpa using xy)]
        have k0 := (put3_eq h t 4 i (q + 1 - g.k) (by rw [k.1]; omega) (by rw [k.1]; omega)).1
        obtain ⟨r1, r2⟩ := ih N g.t g.t (t + 3) y y g.b _ (by omega) (by omega) f3 f3 (Nat.le_refl _) f6 (by omega) ((k.trans k0).wide _ _ (by omega) (by omega)) (by omega) (by omega) F2 F1.small
        exact ⟨Split'.cons (by rw [k.1]; exact hh) (by rw [k.1]; exact hm) rm (cut_eq s0 _ _ a x hi f2 (by omega) (by omega)) (by omega) (by omega) r1, fun z => F1.trans (r2 z)⟩
/-- the line and its fields are there -/
theorem toLine_eq {c s st k p q w ps h' u} {a : Val} (S : State c s st) (h0 : LineIs k w a.asLine) (s2 : Str s.h p q w) (l3 : Live s p q) (sq : Split' s.h s.h (s.at 0) (s.at 1) p q ps ⟨h', u, 1⟩) :
    Sim c (toLine s.v h' s.o (s.at 0) u k p q) (.ok ((), { st with line := a.asLine, fields := ps.map .field })) (fun s' _ _ _ _ => Grow s s') := by
  have L1 := S.laid
  have hq := l3.below L1; have tp := L1.top
  rcases sq with z | ⟨_, z2, z3, z4, z5⟩
  · exact absurd (show (1 : UInt64) = 0 from z) (by decide)
  dsimp only at z2 z3 z4 z5
  have cnt : ((u - s.at 0) / 3).toNat = ps.length := by rw [UInt64.toNat_div, sub_nat _ _ (by omega), z2]; simp only [UInt64.reduceToNat]; omega
  have pp : s.p = (s.at 0).toNat := rfl
  obtain ⟨S2, g2⟩ := S.fields' (t := u) (n := (u - s.at 0) / 3) (f := s.at 0) (fs := ps.map .field) (h' := h') (z3.wide _ _ (Nat.le_refl _) (by omega)) (Nat.le_refl _) (by simp; omega) z4 (by simpa using cnt) (fun i x hx => by
    rw [List.getElem?_map] at hx
    cases hp : ps[i]? with
    | none => rw [hp] at hx; cases hx
    | some u =>
      rw [hp] at hx; cases hx
      obtain ⟨c1, c2, c3, c4⟩ := z5 i u hp
      refine ⟨c1, c2, ?_⟩
      have := l3; unfold Live at this ⊢; omega)
  obtain ⟨S3, g3⟩ := S2.lineTo (p := p) (q := q) (w := w) h0 (z3.str s2 (.inl hq)) (l3.grow g2)
  exact Sim.ok rfl S3 (g2.trans g3)
theorem Split'.here {h : Buf} {t m p q ps} {y : Join} (sq : Split' h h t m p q ps y) (ok : y.ok ≠ 0) (hq : q.toNat ≤ t.toNat) : Split' y.h y.h t m p q ps ⟨y.h, y.t, 1⟩ := by
  rcases sq with z | ⟨_, z2, z3, z4, z5⟩
  · exact absurd z ok
  · refine .inr ⟨rfl, z2, Keep.refl _ _ _, z4, fun i w hw => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := z5 i w hw; exact ⟨c1, z3.str c2 (.inl (Nat.le_trans c4 hq)), c3, c4⟩
/-- how the specification splits; `pat`: the text f is a pattern in any case -/
def splitSep (pat : Bool) (f w : Bytes) : Except Reason (List Bytes) :=
  if pat = true ∨ 1 < f.length then match awkPattern f with | none => .error .pattern | some p => .ok (if w = [] then [] else splitPat p w (w.length + 2) 0 0) else splitBy f w
theorem splitSep_false (f w : Bytes) : splitSep false f w = splitBy f w := by
  rw [splitSep]; match f with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rw [if_pos (.inr (by simp))]; rfl
/-- the parts of a text; they stand in the free room -/
def PartsAt (s : Mem) (p q i u : UInt64) (ps : List Bytes) : Prop := i = s.at 0 ∧ Split' s.h s.h (s.at 0) (s.at 1) p q ps ⟨s.h, u, 1⟩
theorem partsR_eq {c s st p q w a b f} {pat : Bool} (S : State c s st) (s2 : Str s.h p q w) (l3 : Live s p q) (t1 : Str s.h a b f) (l2 : Live s a b) :
    Sim c (partsR s p q (if pat then 1 else 0) a b) (lift (splitSep pat f w) st) (fun s' _ i u ps => Grow s s' ∧ PartsAt s' p q i u ps) := by
  have L1 := S.laid
  have fl := t1.len; have fl' := t1.le
  have hq := l3.below L1
  have ls := s2.le; have hs := L1.hsize; have tp := L1.top; have hf := L1.half.2.1; have pl := L1.p_le
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have cond : ((if pat then (1 : UInt64) else 0) == 1 || decide (1 < b - a)) = decide (pat = true ∨ 1 < f.length) := by
    have : decide (1 < b - a) = decide (1 < f.length) := by rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, lt64, fl]; rfl
    rw [this]; cases pat <;> simp
  rw [partsR, cond, splitSep]
  by_cases long : pat = true ∨ 1 < f.length
  rotate_left
  · rw [if_neg (by simpa using long), if_neg long, bget_at' s 0 0 rfl, bget_at' s 1 1 rfl]
    have long : ¬ 1 < f.length := fun z => long (.inr z)
    have key : ∃ ps, splitBy f w = .ok ps ∧ Split' s.h s.h (s.at 0) (s.at 1) p q ps (splitR (if a == b then 1 else 0) (bget s.h a) p q (s.at 0) (s.at 1) s.h) := by
      rw [splitR, hN]
      match f, t1, fl, fl', long with
      | [], t1, _, _, _ =>
        rw [if_pos (by simpa using t1.nil.1)]
        exact ⟨_, rfl, splitE_eq L1.short (by rw [hs]; exact tp) w N p (s.at 0) s.h (Keep.refl _ _ _) s2 hq (Nat.le_refl _) (Nat.le_refl _) hf tp (by omega)⟩
      | [c], t1, _, _, _ =>
        obtain ⟨g1, g2, _, _⟩ := t1.cons
        have ne : (a == b) = false := by rw [beq_eq_false_iff_ne]; intro e; rw [e, lt64] at g1; omega
        rw [ne, if_neg (by decide), g2]
        have pq : (p == q) = decide (w = []) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
          constructor
          · intro e; rw [e] at ls; exact List.length_eq_zero_iff.1 (by omega)
          · intro e; subst e; exact s2.nil.1
        rw [pq]
        by_cases e : w = []
        · subst e; rw [if_pos (by simp)]; exact ⟨[], rfl, Split'.none hf⟩
        rw [if_neg (by simpa using e)]
        have sb : splitBy [c] w = .ok (if c = 32 then splitBlanks w else splitChar c [] w) := by show Except.ok (if w = [] then [] else _) = _; rw [if_neg e]
        refine ⟨_, sb, ?_⟩
        by_cases b : c = 32
        · subst b; rw [if_pos rfl, if_pos (by decide)]
          exact splitB_eq L1.short (by rw [hs]; exact tp) w.length w (Nat.le_refl _) N p (s.at 0) s.h (Keep.refl _ _ _) s2 hq (Nat.le_refl _) (Nat.le_refl _) hf tp (by omega)
        · rw [if_neg b, if_neg (by simp only [beq_iff_eq]; exact fun z => b ((u64_eq c 32).1 z))]
          exact splitC_eq L1.short (by rw [hs]; exact tp) c w.length w (Nat.le_refl _) N p (s.at 0) s.h (Keep.refl _ _ _) s2 hq (Nat.le_refl _) (Nat.le_refl _) hf tp (by omega)
      | _ :: _ :: _, _, _, _, h => simp at h
    obtain ⟨ps, e, sq⟩ := key
    rw [lift_ok e]; dsimp only
    generalize splitR (if a == b then 1 else 0) (bget s.h a) p q (s.at 0) (s.at 1) s.h = y at sq ⊢
    by_cases z : y.ok = 0
    · rw [z, if_pos (by decide)]; exact Sim.full _
    · rw [if_neg (by simpa using z)]
      rcases id sq with z' | ⟨_, z2, z3, z4, _⟩
      · exact absurd z' z
      obtain ⟨S2, g2⟩ := S.cache (v' := s.v) (h' := y.h) (z3.wide _ _ (Nat.le_refl _) (Nat.le_trans z4 tp)) S.same
      exact Sim.ok rfl S2 ⟨g2, rfl, sq.here z hq⟩
  -- a pattern
  rw [if_pos (by simpa using long), if_pos long]; dsimp only
  rcases patR_eq S t1 l2 with z | ⟨z1, z2⟩ | ⟨z1, P, z2, S2, g2, sl⟩
  · rw [z, if_pos (by decide)]; exact .inr (.inl z)
  · rw [z1, if_pos (by decide), z2]; exact .inr (.inr z1)
  rw [z1, if_neg (by decide), z2]; dsimp only
  generalize patR s a b = u at S2 g2 sl ⊢
  have L2 := S2.laid
  have s3 := g2.keep.str s2 (.inl (l3.below L1))
  have l4 := l3.grow g2
  have ls := s3.le; have hs := L2.hsize; have tp := L2.top; have hf := L2.half.2.1; have be := l4.below L2
  have pp : u.s.p = (u.s.at 0).toNat := rfl
  have pq : (p == q) = decide (w = []) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← List.length_eq_zero_iff]; omega
  rw [pq, bget_at' u.s 0 0 rfl, bget_at' u.s 1 1 rfl]
  by_cases w0 : w = []
  · rw [if_pos (by simpa using w0), if_pos w0]
    exact Sim.ok rfl S2 ⟨g2, rfl, Split'.none hf⟩
  rw [if_neg (by simpa using w0), if_neg w0, hN]
  obtain ⟨r1, r2⟩ := splitP_eq (h0 := u.s.h) (t0 := u.s.p) (m := u.s.at 1) L2.short (by omega) s3 be tp (w.length + 2) N p p (u.s.at 0) 0 0 u.s.v u.s.h (by omega) (by omega) rfl rfl (Nat.le_refl _) (by omega) (by omega) (Keep.refl _ _ _) (Nat.le_refl _) hf sl L2.few
  generalize splitP N u.a p p p q (u.s.at 0) (u.s.at 1) u.s.v u.s.h = y at r1 r2 ⊢
  by_cases ok : y.ok = 1
  rotate_left
  · rw [if_pos (by simpa using ok)]; exact Sim.full _
  rw [if_neg (by simpa using ok)]
  rcases id r1 with z' | ⟨_, z2, z3, z4, _⟩
  · exact absurd (ok.symm.trans z') (by decide)
  obtain ⟨S3, g3⟩ := S2.cache (h' := y.h) (z3.wide _ _ (Nat.le_refl _) (Nat.le_trans z4 tp)) (r2 ok)
  have a0 : (Mem.mk y.b y.h u.s.o).at 0 = u.s.at 0 := (r2 ok).cells 0 (by unfold Ctx.n; omega)
  have a1 : (Mem.mk y.b y.h u.s.o).at 1 = u.s.at 1 := (r2 ok).cells 1 (by unfold Ctx.n; omega)
  refine Sim.ok rfl S3 ⟨g2.trans g3, a0.symm, ?_⟩
  rw [a0, a1]
  exact Split'.here (y := ⟨y.h, y.t, y.ok⟩) r1 (fun z => absurd (ok.symm.trans z) (by decide)) be
/-- $0 is a new text -/
theorem lineR_eq {c s st k p q w} {a : Val} (S : State c s st) (h0 : LineIs k w a.asLine) (s1 : Str s.h p q w) (l1 : Live s p q) : Sim c (lineR s k p q) (setLine a st) (fun s' _ _ _ _ => Grow s s') := by
  have nm := ofs_name
  have L := S.laid
  have pf := textV_eq (k := 3) (x := "FS") S (by rw [L.names12 (by decide)]; exact nm.2.2.1) nm.2.2.2.1
  have aw : a.text = w := by rw [← h0.text]; cases a <;> rfl
  have sp : setLine a st = (textOf "FS" st).bind fun (f, st) => (lift (splitSep false f w) st).bind fun (l, st) => .ok ((), { st with line := a.asLine, fields := l.map .field }) := by subst aw; simp only [splitSep_false]; rfl
  rw [lineR, sp]; dsimp only
  refine Sim.step pf fun f st1 _ _ S1 ⟨g1, _, t1, l2⟩ => ?_
  have s2 := g1.keep.str s1 (.inl (l1.below L))
  have l3 := l1.grow g1
  refine Sim.step (partsR_eq (pat := false) S1 s2 l3 t1 l2) fun ps st2 _ _ S2 ⟨g2, e, sq⟩ => ?_
  rw [e]
  exact (toLine_eq S2 h0 (g2.keep.str s2 (.inl (l3.below S1.laid))) (l3.grow g2) sq).mono fun _ g => (g1.trans g2).trans g
theorem setF_eq {c s st a n k b d y} (S : State c s st) (hn : IsNum a n) (V : IsV s k b d y) : Sim c (setF s a k b d) (setField n y st) (fun s' _ _ _ _ => Grow s s') := by
  have sp : setField n y st = if n < 0 ∨ maxFields < n then .error .field else if n = 0 then setLine y st else rebuild ((resize st.fields (max st.fields.length n.natAbs)).set (n.natAbs - 1) y) st := by
    show (if n < 0 ∨ maxFields < n then stop .field else if n = 0 then setLine y else _ : M Unit) st = _
    split; rfl; split <;> rfl
  rw [sp, setF, field_test hn]
  by_cases q : n < 0 ∨ (maxFields : Int) < n
  · rw [if_pos q, if_pos (by simpa using q)]; exact Sim.wrong rfl rfl
  rw [if_neg q, if_neg (by simpa using q)]
  have an := hn.nat (by omega)
  have e : (maxFields : Int) = 65536 := rfl
  by_cases n0 : n = 0
  · subst n0
    rw [if_pos rfl, if_pos (by simpa using UInt64.toNat_inj.1 an)]; dsimp only
    have : setLine y st = (Except.ok (y.text, st) : Except Reason (Bytes × Awk)).bind fun (_, st) => setLine y st := rfl
    rw [this]
    refine Sim.step (asText_eq S V) fun w st1 e1 _ S1 ⟨g1, _, t1, l1⟩ => ?_
    cases e1
    have kind : LineIs (if k == 2 then 4 else k) y.text y.asLine := by
      cases y with
      | none => rw [V]; exact ⟨rfl, rfl⟩
      | num => rw [V.1]; exact ⟨rfl, rfl⟩
      | str => rw [V.1]; exact ⟨rfl, rfl⟩
      | field => rw [V.1]; exact ⟨rfl, rfl⟩
    exact (lineR_eq S1 kind t1 l1).mono fun _ g => g1.trans g
  · rw [if_neg n0, if_neg (by simp only [beq_iff_eq]; intro z; rw [z] at an; simp at an; omega), bget_at' s 2 2 rfl]; dsimp only
    have ct := S.count; have few := fields_few S
    have mx : (if s.at 2 < a then a else s.at 2).toNat = max st.fields.length n.natAbs := by
      by_cases q : s.at 2 < a
      · rw [if_pos q]; rw [lt64] at q; omega
      · rw [if_neg q]; rw [lt64] at q; omega
    generalize (if s.at 2 < a then a else s.at 2) = N at mx ⊢
    rcases resizeR_raw S N (by omega) with z | ⟨z, h', t, e2, k1, b1, b2, F⟩
    · rw [z, if_pos (by decide)]; exact .inr (.inl z)
    · rw [z, if_neg (by decide), e2, rebuild_fields]
      have pp : s.p = (s.at 0).toNat := rfl
      have tp := S.laid.top; have hs := S.laid.hsize
      have vl : 12 ≤ s.v.length := by have := S.laid.vsize; omega
      have b3 : bget (bset (bset (bset s.v 0 t) 2 N) 3 (s.at 0)) 3 = s.at 0 := bset_get _ _ _ (by rw [bset_len, bset_len]; simp only [UInt64.reduceToNat]; omega)
      dsimp only; rw [b3]
      have j0 : (s.at 0 + (a * 3 - 3)).toNat = (s.at 0).toNat + 3 * (n.natAbs - 1) := by
        have m : (a * 3).toNat = a.toNat * 3 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
        have m' : (a * 3 - 3).toNat = a.toNat * 3 - 3 := by rw [sub_nat _ _ (by rw [m]; simp only [UInt64.reduceToNat]; omega), m]; rfl
        rw [add_nat _ _ (by omega), m']; omega
      obtain ⟨k0, c0, c1, c2⟩ := put3_eq h' (s.at 0 + (a * 3 - 3)) k b d (by rw [j0, k1.1]; omega) (by rw [k1.1, hs]; decide)
      rw [j0] at k0 c0 c1 c2
      obtain ⟨S2, g2⟩ := S.fields' (n := N) (f := s.at 0) (fs := (resize st.fields (max st.fields.length n.natAbs)).set (n.natAbs - 1) y) ((k1.trans k0).wide _ _ (by omega) (by omega)) (Nat.le_refl _) (by rw [List.length_set, resize_len]; omega) b2 (by rw [List.length_set, resize_len]; exact mx) (fun i x hx => by
        rw [List.getElem?_set] at hx
        by_cases q : n.natAbs - 1 = i
        · subst q; rw [if_pos rfl, if_pos (by rw [resize_len]; omega)] at hx; cases hx
          rw [c0, c1, c2]; exact V
        · rw [if_neg q] at hx
          rw [k0.cells (by omega), k0.cells (by omega), k0.cells (by omega)]; exact F i x (by rw [mx]; exact hx))
      exact (rebuildR_eq S2).mono fun _ g3 => g2.trans g3

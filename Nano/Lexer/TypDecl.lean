/- Nano/Lexer/TypDecl: the head of a def: names (`t234`, `t235`), groups of parameters (`t236`), arrows (`t237`), patterns (`t238`). -/
import Nano.Lexer.TypBody
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem Rows.append {α} {R : α → UInt64 → UInt64 → Prop} {a b c l l'} (H : Rows R u a b l) (H' : Rows R u b c l') : Rows R u a c (l ++ l') := by
  induction H with
  | nil => exact H'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih H')
theorem size_nat (h : u.length < 2 ^ 63) : (bsize u).toNat = u.length := by simp [bsize]; omega
theorem size_two (h : u.length < 2 ^ 62) (x y : UInt64) : bsize (u ++ [x, y]) = bsize u + 2 := by
  apply UInt64.toNat_inj.1
  rw [size_nat (by simp; omega), toU (by rw [size_nat (by omega)]; simp; omega), size_nat (by omega)]; simp

/-! ### names -/
/-- the names `ns` stand from `i` to `j` -/
inductive NamesAt (t : Buf) : UInt64 → UInt64 → List W → Prop
  | nil {i} : NamesAt t i i []
  | cons {i j m r ns} : t0 t i ≠ 0 → i.toNat + 1 < (t0 t i).toNat → (i + 1).toNat = i.toNat + 1 → slice t i.toNat (t0 t i).toNat = 14 :: m →
      identTok (t.drop (i + 1).toNat) = some (m, r) → NamesAt t (t0 t i) j ns → NamesAt t i j ((14 :: m) :: ns)
theorem NamesAt.le {i j ns} (H : NamesAt t i j ns) : i.toNat + 2 * ns.length ≤ j.toNat := by
  induction H with
  | nil => simp
  | cons _ h _ _ _ _ ih => simp only [List.length_cons]; omega
theorem NamesAt.words {i j ns} (H : NamesAt t i j ns) (hj : j.toNat ≤ t.length) : ns.flatten = slice t i.toNat j.toNat := by
  induction H with
  | nil => simp [slice]
  | cons _ h1 _ h2 _ H ih => rw [List.flatten_cons, ← h2, ih hj]; exact (slice_split (by omega) (by have := H.le; omega)).symm
theorem t234_ok (ht : Txt t) : ∀ (n : Nat) (i : UInt64) (F : Nat), t.length - i.toNat < n → t.length - i.toNat < F → i.toNat ≤ t.length →
    ∃ ns, NamesAt t i (t234 n t i) ns ∧ (t234 n t i).toNat ≤ t.length ∧ names F (t.drop i.toNat) = (ns, t.drop (t234 n t i).toNat)
  | 0, _, _, h, _, _ => by omega
  | n + 1, i, 0, _, h, _ => by omega
  | n + 1, i, F + 1, h1, h2, hi => by
    simp only [t234, names, beq_iff_eq]
    by_cases h14 : bget t i = 14
    · simp only [h14, ite_true]
      rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
      · simp only [h0, ite_true, hn]; exact ⟨[], .nil, hi, rfl⟩
      · simp only [h0, ite_false, hn]
        obtain ⟨ns, a1, a2, a3⟩ := t234_ok ht n (t0 t i) F (by omega) (by omega) g2
        exact ⟨(14 :: m) :: ns, .cons h0 g1 g3 hsl hm a1, a2, by rw [a3]⟩
    · simp only [h14, ite_false, name_no h14]; exact ⟨[], .nil, hi, rfl⟩
/-- `t235`: they become rows -/
theorem t235_ok (ht : Txt t) {c : UInt64} {cn : Nat} (hc : TyR P cn c) {j : UInt64} : ∀ {i ns} (_ : NamesAt t i j ns) (n : Nat) (u : Buf), ns.length < n → u.length + 2 * ns.length < 2 ^ 62 →
    ∃ w, t235 n t i j c u = u ++ w ∧ w.length = 2 * ns.length ∧ Rows (BindR t P) (u ++ w) (bsize u) (bsize (u ++ w)) (ns.map (·, cn)) := by
  intro i ns H
  induction H with
  | nil =>
    intro n u hn hu; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨[], by simp [t235, UInt64.lt_iff_toNat_lt], rfl, by simpa using Rows.nil⟩
  | @cons i j m r ns h0 h1 h2 h3 h4 H ih =>
    intro n u hn hu; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn hu
    have le := H.le
    obtain ⟨w, a1, a2, a3⟩ := ih n (u ++ [i + 1, c]) (by omega) (by simp; omega)
    have lt : i < j := by rw [UInt64.lt_iff_toNat_lt]; omega
    refine ⟨[i + 1, c] ++ w, by simp only [t235, lt, ite_true]; rw [show t26 (t26 u (i + 1)) c = u ++ [i + 1, c] by simp [bpush], a1]; simp, by simp [a2]; omega, ?_⟩
    rw [← List.append_assoc]
    refine .cons (x := i + 1) (p := c) (((at_last (size_nat (by omega))).app _)) ⟨by omega, ⟨m, r, rfl, h4⟩, hc⟩ ?_
    rw [← size_two (by omega) (i + 1) c]; exact a3

/-! ### groups of parameters -/
/-- copying from any buffer -/
theorem t6_any : ∀ (n : Nat) (a b : UInt64) (o T : W), At u a.toNat T → b.toNat = a.toNat + T.length → T.length < n → u.length < 33554432 → t6 n u a b o = o ++ T
  | 0, _, _, _, _, _, _, h, _ => by omega
  | n + 1, a, b, o, [], _, h2, _, _ => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h2; omega
    simp [t6, this]
  | n + 1, a, b, o, x :: T, A, h2, h3, hu => by
    have lt : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h2; omega
    obtain ⟨e1, A', r0⟩ := at_tail A hu
    simp only [t6, lt, ite_true, r0]
    rw [t6_any n (a + 1) b (t26 o x) T A' (by simp at h2; omega) (by simpa using h3) hu]; simp [bpush]
theorem t233_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {i j c : UInt64} {cn : Nat} {w : W} (hc : TyR P cn c) (h1 : i.toNat ≤ j.toNat) (h2 : j.toNat ≤ t.length)
    (hw1 : cn < 4 → cn = 1 ∧ w = slice t i.toNat j.toNat) (hw2 : 4 ≤ cn → w = tyW ss cn) (o : W) : t233 t u i j c o = o ++ w := by
  simp only [t233, beq_iff_eq]
  by_cases h10 : c = 10
  · have : cn < 4 := by
      rcases Nat.lt_or_ge cn 4 with h | h
      · exact h
      · have := (hc.pos Wd).2.2; rw [h10] at this; simp at this; omega
    simp only [h10, ite_true, (hw1 this).2]; exact copy_ok ht h1 h2 o
  · have : 4 ≤ cn := by
      rcases Nat.lt_or_ge cn 4 with h | h
      · have c1 := (hw1 h).1; subst c1
        exact absurd ((hc.eq_iff Wd (.inl (.inl ⟨rfl, rfl⟩))).2 rfl) h10
      · exact h
    simp only [h10, ite_false, hw2 this]
    obtain ⟨_, _, _, _, _, a0, a1, a2, a3, S1, -, -, S2, -, -, S3, S4, S5, S6⟩ := hc.trow Wd
    have w8 := S1.rd (by omega) 6 (by simp); have w9 := S1.rd (by omega) 7 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w8 w9
    rw [w8, w9]; exact t6_any _ _ _ _ _ S2 S3 (by omega) hu
theorem t236_ok (ht : Txt t) : ∀ (n : Nat) (h i : UInt64) (u : Buf) (o : W) (F : Nat), World t ss P u → Scope t ss P ds u h [] → h.toNat < 33554432 → t.length - i.toNat < n → t.length - i.toNat < F →
    i.toNat ≤ t.length → u.length + t.length ≤ 33554431 + i.toNat →
    (t236 n t h i u o).1 = 0 ∨ ∃ bs w w', binders ss F (t.drop i.toNat) = some (bs, w, t.drop (t236 n t h i u o).1.toNat) ∧ (t236 n t h i u o).2.2 = o ++ w ∧ (t236 n t h i u o).2.1 = u ++ w' ∧
      Rows (BindR t P) (u ++ w') (bsize u) (bsize (u ++ w')) bs ∧ i.toNat ≤ (t236 n t h i u o).1.toNat ∧ (t236 n t h i u o).1.toNat ≤ t.length ∧
      w'.length + i.toNat ≤ (t236 n t h i u o).1.toNat
  | 0, _, _, _, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, h, i, u, o, 0, _, _, _, _, h2, _, _ => by omega
  | n + 1, h, i, u, o, F + 1, Wd, Sc, hh, h1, h2, hi, hu => by
    have L := ht.1
    simp only [t236, beq_iff_eq]
    by_cases h6 : bget t i = 6
    · obtain ⟨x1, x2, x3⟩ := word_at h6 (by decide) L
      obtain ⟨ns, a1, a2, a3⟩ := t234_ok ht 16777216 (i + 1) (F + 1) (by omega) (by omega) (by omega)
      have le := a1.le
      simp only [h6, ite_true]
      generalize t234 16777216 t (i + 1) = j at *
      by_cases h8 : bget t j = 8
      · obtain ⟨y1, y2, y3⟩ := word_at h8 (by decide) L
        have T := t232_ok ht (by omega) Wd (i := j + 1) Sc hh (by omega)
        simp only [h8, ite_true]
        cases et : ty ss (t.drop (j + 1).toNat) with
        | none => rw [et] at T; simp only [TyAt] at T; simp only [T, ite_true, show ¬ ((0 : UInt64) = 7) by decide, ite_false]; exact .inl trivial
        | some q =>
          obtain ⟨c, w, r⟩ := q
          rw [et] at T; simp only [TyAt] at T
          generalize t232 t u h (j + 1) = rc at *
          obtain ⟨r1, c1⟩ := rc
          simp only at T ⊢
          obtain ⟨T1, T2, T3, rfl, T5, T6⟩ := T
          have r0 : ¬ r1 = 0 := fun h => by rw [h] at T2; simp at T2
          simp only [r0, ite_false]
          by_cases h7 : bget t r1 = 7
          · obtain ⟨z1, z2, z3⟩ := word_at h7 (by decide) L
            simp only [h7, ite_true]
            obtain ⟨w1, b1, b2, b3⟩ := t235_ok ht T1 a1 16777216 u (by omega) (by omega)
            rw [b1, copy_ok ht (by omega) (by omega), t233_ok ht (by omega) Wd T1 (by omega) T3 T5 T6]
            have IH := t236_ok ht n h (r1 + 1) (u ++ w1) (t26 (o ++ slice t i.toNat (j + 1).toNat ++ w) 7) F (Wd.app _) (Sc.app _) hh (by omega) (by omega) (by omega) (by simp; omega)
            rcases IH with IH | ⟨bs, w2, w3, c1, c2, c3, c4, c5, c6, c7⟩
            · exact .inl IH
            · refine .inr ⟨ns.map (·, c) ++ bs, [6] ++ ns.flatten ++ [8] ++ w ++ [7] ++ w2, w1 ++ w3, ?_, ?_, by rw [c3, List.append_assoc], ?_, by omega, c6, by rw [List.length_append]; omega⟩
              · rw [x3]; simp only [binders, a3, y3, et, Option.bind_some, z3, c1, Option.map_some]
              · rw [c2, a1.words a2, slice_split (b := (i + 1).toNat) (by omega) (by omega), slice_split (a := (i + 1).toNat) (b := j.toNat) (by omega) (by omega)]
                have e1 : slice t i.toNat (i + 1).toNat = [6] := by simp only [slice, x3, show (i + 1).toNat - i.toNat = 1 by omega]; rfl
                have e2 : slice t j.toNat (j + 1).toNat = [8] := by simp only [slice, y3, show (j + 1).toNat - j.toNat = 1 by omega]; rfl
                rw [e1, e2]; simp [bpush]
              · rw [← List.append_assoc]; exact (b3.app w3).append c4
          · simp only [h7, ite_false]; exact .inl trivial
      · simp only [h8, ite_false, show ¬ ((0 : UInt64) = 7) by decide]; exact .inl trivial
    · simp only [h6, ite_false]
      refine .inr ⟨[], [], [], ?_, by simp, by simp, by simpa using Rows.nil, Nat.le_refl _, hi, by simp⟩
      unfold binders
      split
      · rename_i e; cases e
      · rename_i e; exact absurd e (word_no h6)
      · rfl

/-! ### arrows and patterns -/
/-- the rows of `T → … → R` -/
theorem t237_ok (ht : Txt t) : ∀ (n : Nat) (h i : UInt64) (u : Buf) (o : W) (F : Nat), World t ss P u → Scope t ss P ds u h [] → h.toNat < 33554432 → t.length - i.toNat < n → t.length - i.toNat < F →
    i.toNat ≤ t.length → u.length + t.length ≤ 33554430 + i.toNat →
    (t237 n t h i u o).1 = 0 ∨ ∃ cs w w', arrows ss F (t.drop i.toNat) = some (cs, w, t.drop (t237 n t h i u o).1.toNat) ∧ (t237 n t h i u o).2.2 = o ++ w ∧ (t237 n t h i u o).2.1 = u ++ w' ∧
      Rows (ParR P) (u ++ w') (bsize u) (bsize (u ++ w')) cs ∧ cs ≠ [] ∧ i.toNat < (t237 n t h i u o).1.toNat ∧ (t237 n t h i u o).1.toNat ≤ t.length ∧
      w'.length + i.toNat ≤ (t237 n t h i u o).1.toNat + 1
  | 0, _, _, _, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, h, i, u, o, 0, _, _, _, _, h2, _, _ => by omega
  | n + 1, h, i, u, o, F + 1, Wd, Sc, hh, h1, h2, hi, hu => by
    have L := ht.1
    have T := t232_ok ht (by omega) Wd (i := i) Sc hh hi
    simp only [t237, beq_iff_eq]
    cases et : ty ss (t.drop i.toNat) with
    | none => rw [et] at T; simp only [TyAt] at T; simp only [T, ite_true]; exact .inl trivial
    | some q =>
      obtain ⟨c, w, r⟩ := q
      rw [et] at T; simp only [TyAt] at T
      generalize t232 t u h i = rc at *
      obtain ⟨r1, c1⟩ := rc
      simp only at T ⊢
      obtain ⟨T1, T2, T3, rfl, T5, T6⟩ := T
      have r0 : ¬ r1 = 0 := fun h => by rw [h] at T2; simp at T2
      have hb : ∀ x y : UInt64, t26 (t26 u x) y = u ++ [x, y] := fun x y => by simp [bpush]
      have one : Rows (ParR P) (u ++ [0, c1]) (bsize u) (bsize (u ++ [0, c1])) [c] := by
        rw [size_two (by omega)]; exact .cons (at_last (size_nat (by omega))) T1 .nil
      simp only [r0, ite_false, hb, t233_ok ht (by omega) Wd T1 (by omega) T3 T5 T6]
      by_cases h17 : bget t r1 = 17
      · obtain ⟨z1, z2, z3⟩ := word_at h17 (by decide) L
        simp only [h17, ite_true]
        have IH := t237_ok ht n h (r1 + 1) (u ++ [0, c1]) (t26 (o ++ w) 17) F (Wd.app _) (Sc.app _) hh (by omega) (by omega) (by omega) (by simp; omega)
        rcases IH with IH | ⟨cs, w2, w3, d1, d2, d3, d4, d5, d6, d7, d8⟩
        · exact .inl IH
        · refine .inr ⟨c :: cs, w ++ [17] ++ w2, [0, c1] ++ w3, ?_, by rw [d2]; simp [bpush], by rw [d3, List.append_assoc], ?_, by simp, by omega, d7, by rw [List.length_append]; simp; omega⟩
          · simp only [arrows, et, Option.bind_some, z3, d1, Option.map_some]
          · rw [← List.append_assoc]; exact (one.app w3).append d4
      · simp only [h17, ite_false]
        refine .inr ⟨[c], w, [0, c1], ?_, rfl, rfl, one, by simp, by omega, T3, by simp; omega⟩
        simp only [arrows, et, Option.bind_some]
        split
        · rename_i e; exact absurd e (word_no h17)
        · rfl

theorem slice_one {i : UInt64} {k : UInt64} (h : bget t i = k) (h0 : k ≠ 0) (L : t.length < 16777216) : slice t i.toNat (i + 1).toNat = [k] := by
  obtain ⟨x1, x2, x3⟩ := word_at h h0 L
  simp only [slice, x3, show (i + 1).toNat - i.toNat = 1 by omega]; rfl
/-- the names of a pattern get the types of the rows from `a` to `b` -/
theorem t238_ok (ht : Txt t) {b : UInt64} : ∀ (n : Nat) (i a : UInt64) (u : Buf) (cs : List Nat) (F : Nat), Rows (ParR P) u a b cs → t.length - i.toNat < n → t.length - i.toNat < F →
    i.toNat ≤ t.length → u.length + t.length ≤ 33554430 + i.toNat →
    (t238 n t i a b u).1 = 0 ∨ ∃ ns w w', pats F (t.drop i.toNat) = some (ns, w, t.drop (t238 n t i a b u).1.toNat) ∧ ns.length = cs.length ∧ (t238 n t i a b u).2 = u ++ w' ∧
      Rows (BindR t P) (u ++ w') (bsize u) (bsize (u ++ w')) (ns.zip cs) ∧ w = slice t i.toNat (t238 n t i a b u).1.toNat ∧ i.toNat < (t238 n t i a b u).1.toNat ∧ (t238 n t i a b u).1.toNat ≤ t.length ∧
      w'.length + i.toNat ≤ (t238 n t i a b u).1.toNat
  | 0, _, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, i, a, u, cs, 0, _, _, h2, _, _ => by omega
  | n + 1, i, a, u, cs, F + 1, R, h1, h2, hi, hu => by
    have L := ht.1
    simp only [t238, beq_iff_eq]
    have LL := R.lt (by omega)
    by_cases h19 : bget t i = 19
    · obtain ⟨x1, x2, x3⟩ := word_at h19 (by decide) L
      simp only [h19, ite_true]
      by_cases ab : a = b
      · subst ab
        have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simp only [ite_true]
        exact .inr ⟨[], [19], [], by rw [x3]; rfl, rfl, by simp, by simpa using Rows.nil, (slice_one h19 (by decide) L).symm, by omega, by omega, by simp; omega⟩
      · simp only [ab, ite_false]; exact .inl trivial
    simp only [h19, ite_false]
    by_cases h15 : bget t i = 15
    · obtain ⟨x1, x2, x3⟩ := word_at h15 (by decide) L
      simp only [h15, ite_true]
      cases R with
      | nil => simp only [UInt64.lt_iff_toNat_lt, Nat.lt_irrefl, ite_false, show ¬ ((0 : UInt64) = 14) by decide]; exact .inl trivial
      | cons R1 R2 R3 =>
        rename_i x p c cs
        have ab : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at LL; omega
        have v1 := R1.rd (by omega) 1 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
        simp only [ab, ite_true, v1]
        by_cases h14 : bget t (i + 1) = 14
        · simp only [h14, ite_true]
          rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
          · rw [h0]; left
            cases n with
            | zero => rfl
            | succ n => simp [t238, ht.zero]
          · have i2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
            rw [i2] at g3 hm
            have hb : t26 (t26 u (i + 2)) p = u ++ [i + 2, p] := by simp [bpush]
            have IH := t238_ok ht n (t0 t (i + 1)) (a + 2) (u ++ [i + 2, p]) cs F (R3.app _) (by omega) (by omega) g2 (by simp; omega)
            rw [hb]
            rcases IH with IH | ⟨ns, w, w', d1, d2, d3, d4, d5, d6, d7, d8⟩
            · exact .inl IH
            · refine .inr ⟨(14 :: m) :: ns, [15] ++ (14 :: m) ++ w, [i + 2, p] ++ w', ?_, by simp [d2], by rw [d3, List.append_assoc], ?_, ?_, by omega, d7, by rw [List.length_append]; simp; omega⟩
              · rw [x3]; simp only [pats, hn, Option.bind_some, d1, Option.map_some]
              · rw [← List.append_assoc, List.zip_cons_cons]
                refine .cons (x := i + 2) (p := p) (((at_last (size_nat (by omega))).app _)) ⟨by omega, ⟨m, _, rfl, hm⟩, R2⟩ ?_
                rw [← size_two (by omega) (i + 2) p]; exact d4
              · rw [d5, slice_split (a := i.toNat) (b := (i + 1).toNat) (by omega) (by omega), slice_split (a := (i + 1).toNat) (b := (t0 t (i + 1)).toNat) (by omega) (by omega), hsl, slice_one h15 (by decide) L, List.append_assoc]
        · simp only [h14, ite_false]; exact .inl trivial
    · simp only [h15, ite_false, show ¬ ((0 : UInt64) = 14) by decide]; exact .inl trivial
end TypSound

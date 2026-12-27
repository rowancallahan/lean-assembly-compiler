/- Nano/Lexer/TypClause: a clause of a fuel loop (`t241`) against `TypSpec.clause`. -/
import Nano.Lexer.TypDecl
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem t238_len {b : UInt64} : ∀ (n : Nat) (i a : UInt64) (u : Buf), (t238 n t i a b u).2.length ≤ u.length + 2 * n
  | 0, _, _, _ => by simp [t238]
  | n + 1, i, a, u => by
    have IH := t238_len (b := b) n (t0 t (i + 1)) (a + 2) (bpush (bpush u (i + 2)) (bget u (a + 1)))
    simp only [bpush, List.length_append, List.length_singleton] at IH
    simp only [t238, bpush]
    generalize t238 n t (t0 t (i + 1)) (a + 2) b _ = z at IH ⊢
    repeat' split
    all_goals first | omega | (simp only; omega)
theorem t238_end {b : UInt64} (n : Nat) (i a : UInt64) (u : Buf) (h : t.length ≤ i.toNat) : (t238 n t i a b u).1 = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [t238, show bget t i = 0 by rw [BufL.bget_eq_getD, getD_none h]]
theorem LoopOk.of {o w1 : W} {i i1 : UInt64} {w2 : W} {res res1 : Option (W × W)} {p : Buf × Buf} (h : LoopOk t ss ds (u ++ w2) (o ++ w1) i1 res1 p) (hi : i.toNat ≤ i1.toNat)
    (hr : ∀ w r, res1 = some (w, r) → res = some (w1 ++ w, r)) : LoopOk t ss ds u o i res p := by
  rcases h with h | ⟨w, ext, v, j, a1, a2, a3, a4, a5, a6, a7⟩
  · exact .inl h
  · exact .inr ⟨w1 ++ w, w2 ++ ext, v, j, hr _ _ a1, by rw [a2, List.append_assoc], by rw [a3, List.append_assoc], a4, a5, by omega, a7⟩

/-- ten words from `j` on -/
theorem take_words : ∀ (k : Nat) (j : Nat), j + k ≤ t.length → (t.drop j).take k = (List.range k).map fun d => t.getD (j + d) 0
  | k, j, h => by
    apply List.ext_getElem
    · simp; omega
    · intro d h1 h2
      simp at h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem chain6 {A B C D E F : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D] [Decidable E] [Decidable F] {q : UInt64}
    (h : (if A then if B then 0 else if C then if D then if E then if F then q else 0 else 0 else 0 else 0 else 0) ≠ 0) :
    (A ∧ ¬ B ∧ C ∧ D ∧ E ∧ F) ∧ q ≠ 0 ∧ (if A then if B then 0 else if C then if D then if E then if F then q else 0 else 0 else 0 else 0 else 0) = q := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> by_cases e : E <;> by_cases f : F <;> simp_all

/-- from the pattern on; `wn` is the row of the predecessor -/
theorem tail_ok (ht : Txt t) (Wd : World t ss P u) {h : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) {a b v : UInt64} {cs : List Nat} {res : Nat}
    (R : Rows (ParR P) u a b cs) (hv : TyR P res v) {i e : UInt64} (hi : i.toNat ≤ e.toNat) (he : e.toNat ≤ t.length) (h4 : 4 ≤ u.length) (hu : u.length + t.length ≤ 33554420 + e.toNat) (o w0 : W)
    {nb : List (W × Nat)} {wn : W} (hw : wn.length ≤ 2) (hl : nb.length ≤ 1) (hnb : ∀ u' : Buf, u'.length < 33554430 → Rows (BindR t P) (u' ++ wn) (bsize u') (bsize (u' ++ wn)) nb) {q : UInt64} {u1 : Buf}
    (E : t238 16777216 t e a b u = (q, u1)) (q0 : q ≠ 0) :
    LoopOk t ss ds u o i ((pats ((t.drop e.toNat).length + 1) (t.drop e.toNat)).bind fun (ns, w', r3) =>
        if ns.length ≠ cs.length then none else (body ss ds (ns.zip cs ++ nb) res r3).map fun (o, r4) => (w0 ++ w' ++ o, r4))
      (t239 16777216 t h (bsize u) (bsize (u1 ++ wn)) v q (u1 ++ wn) (o ++ (w0 ++ slice t e.toNat q.toNat))) := by
  have L := ht.1
  have T := t238_ok ht 16777216 e a u cs ((t.drop e.toNat).length + 1) R (by omega) (by simp) he (by omega)
  rw [E] at T
  rcases T with T | ⟨ns, w, w', d1, d2, d3, d4, d5, d6, d7, d8⟩
  · exact absurd T q0
  simp only at d1 d2 d3 d4 d5 d6 d7 d8
  subst d3
  have RR := (d4.app wn).append (hnb (u ++ w') (by simp; omega))
  have ln : (ns.zip cs ++ nb).length < 16777216 := by have := RR.lt (by simp; omega); simp only [List.length_append, List.length_zip]; have := d4.lt (by simp; omega); rw [size_nat (u := u) (by omega), size_nat (u := u ++ w') (by simp; omega)] at this; simp at this; omega
  rw [List.append_assoc] at RR ⊢
  have B := t239_ok (ds := ds) ht hv d7 16777216 (ns.zip cs ++ nb) (u ++ (w' ++ wn)) (o ++ (w0 ++ slice t e.toNat q.toNat)) h (bsize u) [] (Wd.app _) RR (Sc.app _) hh (by simp; omega) ln (Nat.le_refl _) (by simp; omega)
  refine B.of (by omega) ?_
  intro x r hx
  rw [d1]; simp only [Option.bind_some, d2, ne_eq, not_true_eq_false, ite_false]
  simp only [List.append_nil] at hx
  simp only [body, hx, Option.map_some, d5]

theorem t241_ok (ht : Txt t) (Wd : World t ss P u) {h : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) {a b v : UInt64} {cs : List Nat} {res : Nat}
    (R : Rows (ParR P) u a b cs) (hv : TyR P res v) (step : Bool) {i : UInt64} (hi : i.toNat ≤ t.length) (h4 : 4 ≤ u.length) (hu : u.length + t.length ≤ 33554430 + i.toNat) (o : W) :
    LoopOk t ss ds u o (i + 10) (clause ss ds step cs res (t.drop i.toNat)) (t241 t h i (if step then 1 else 0) a b v u o) := by
  have L := ht.1
  simp only [t241]
  generalize E : t238 16777216 t _ a b u = p
  obtain ⟨q, u1⟩ := p
  simp only
  generalize hk : (if (bget t i == 18) = true then _ else (0 : UInt64)) = k
  by_cases k0 : k = 0
  · rw [k0]; left
    refine t239_zero (by omega) _ _ _ _ _ _ _ ?_
    have hl : u1.length ≤ u.length + 2 * 16777216 := by
      have h := congrArg (fun p => p.2.length) E; simp only at h; rw [← h]; exact t238_len _ _ _ _
    split <;> simp [bpush] <;> omega
  rw [← hk] at k0
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, q0, c7⟩ := chain6 k0
  rw [hk] at c7; clear hk k0; subst c7
  simp only [beq_iff_eq] at c1 c2 c3 c4 c5 c6
  obtain ⟨x1, x2, x3⟩ := word_at c1 (by decide) L
  have i10 : (i + 10).toNat = i.toNat + 10 := by rw [toU (by simp; omega)]; rfl
  cases step
  · simp only [Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide, show ((0 : UInt64) == 1) = false from rfl] at c3 c4 c5 c6 E ⊢
    have el : (i + 1 + 9).toNat < t.length := by
      rcases Nat.lt_or_ge (i + 1 + 9).toNat t.length with h | h
      · exact h
      · have := t238_end (b := b) 16777216 _ a u h; rw [E] at this; exact absurd this q0
    have ee : ∀ k : UInt64, k.toNat < 11 → (i + 1 + k).toNat = i.toNat + 1 + k.toNat := fun k hk => by rw [toU (by omega), x2]
    have e9 : (i + 1 + 9).toNat = i.toNat + 10 := (ee 9 (by decide)).trans (by simp)
    simp only [UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff, and_assoc, BufL.bget_eq_getD, ee 1 (by decide), ee 2 (by decide), ee 3 (by decide), ee 4 (by decide), ee 5 (by decide), ee 6 (by decide), ee 7 (by decide), ee 8 (by decide)] at c6
    simp at c6
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := c6
    have W : (t.drop (i + 1).toNat).take 9 = [5, 0, 0, 0, 0, 0, 0, 0, 0] := by
      rw [x2, take_words 9 (i.toNat + 1) (by omega)]
      rw [BufL.bget_eq_getD, x2, List.getD_eq_getElem?_getD] at c4
      simp [List.range_succ, z1, z2, z3, z4, z5, z6, z7, z8, c4]
    have D : t.drop (i + 1).toNat = [5, 0, 0, 0, 0, 0, 0, 0, 0] ++ t.drop (i + 1 + 9).toNat := by
      rw [← W, e9, show i.toNat + 10 = (i + 1).toNat + 9 by omega, ← List.drop_drop, List.take_append_drop]
    have ST : splitTok (t.drop (i + 1).toNat) = some ([5, 0, 0, 0, 0, 0, 0, 0, 0], t.drop (i + 1 + 9).toNat) := by
      rw [D]; simp [splitTok]
    have K := tail_ok (ds := ds) ht Wd Sc hh R hv (i := i + 10) (e := i + 1 + 9) (by omega) (by omega) h4 (by omega) o (w0 := [18] ++ [5, 0, 0, 0, 0, 0, 0, 0, 0]) (nb := []) (wn := []) (by simp) (by simp)
      (fun u' _ => by simpa using Rows.nil) E q0
    simp only [List.append_nil] at K
    have T := t238_ok ht 16777216 (i + 1 + 9) a u cs 16777217 R (by omega) (by omega) (by omega) (by omega)
    rw [E] at T
    rcases T with T | ⟨_, _, _, _, _, _, _, _, d6, d7, _⟩
    · exact absurd T q0
    simp only at d6 d7
    rw [copy_ok ht (by omega) d7, slice_split (b := (i + 1).toNat) (by omega) (by omega), slice_split (a := (i + 1).toNat) (b := (i + 1 + 9).toNat) (by omega) (by omega), slice_one c1 (by decide) L,
      show slice t (i + 1).toNat (i + 1 + 9).toNat = [5, 0, 0, 0, 0, 0, 0, 0, 0] by rw [← W]; simp only [slice]; congr 1; omega, ← List.append_assoc [18]]
    rw [x3]
    simp only [clause, ST, Option.bind_some, Bool.false_eq_true, ite_false, ite_true, List.append_nil]
    exact K
  · simp only [ite_true, show ((1 : UInt64) == 1) = true from rfl] at c3 c4 c5 c6 E ⊢
    rcases name_ok ht c4 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
    · exact absurd (by simpa using h0) c2
    generalize t0 t (i + 1) = j at *
    have el : (j + 1 + 9).toNat < t.length := by
      rcases Nat.lt_or_ge (j + 1 + 9).toNat t.length with h | h
      · exact h
      · have := t238_end (b := b) 16777216 _ a u h; rw [E] at this; exact absurd this q0
    have j1 : (j + 1).toNat = j.toNat + 1 := add1 (by omega)
    have ee : ∀ k : UInt64, k.toNat < 11 → (j + 1 + k).toNat = j.toNat + 1 + k.toNat := fun k hk => by rw [toU (by omega), j1]
    have e9 : (j + 1 + 9).toNat = j.toNat + 10 := (ee 9 (by decide)).trans (by simp)
    simp only [UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff, and_assoc, BufL.bget_eq_getD, ee 1 (by decide), ee 2 (by decide), ee 3 (by decide), ee 4 (by decide), ee 5 (by decide), ee 6 (by decide), ee 7 (by decide), ee 8 (by decide)] at c6
    simp at c6
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := c6
    have W : (t.drop j.toNat).take 10 = [10, 5, 1, 0, 0, 0, 0, 0, 0, 0] := by
      rw [take_words 10 j.toNat (by omega)]
      rw [BufL.bget_eq_getD] at c3 c5; rw [j1] at c5; rw [List.getD_eq_getElem?_getD] at c3 c5
      have := z1; have := z2; simp only [Nat.add_assoc, Nat.reduceAdd] at z1 z2 z3 z4 z5 z6 z7 z8
      simp [List.range_succ, z1, z2, z3, z4, z5, z6, z7, z8, c3, c5]
    have D : (t.drop j.toNat).drop 10 = t.drop (j + 1 + 9).toNat := by rw [List.drop_drop, e9]
    have ST : splitTok (t.drop (i + 1).toNat) = some (14 :: m, t.drop j.toNat) := by
      obtain ⟨y1, y2, y3⟩ := word_at c4 (by decide) L
      rw [y3]; simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, hm, Option.map_some]
    have i2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
    rw [i2] at g3 hm
    have K := tail_ok (ds := ds) ht Wd Sc hh R hv (i := i + 10) (e := j + 1 + 9) (by omega) (by omega) h4 (by omega) o (w0 := [18] ++ (14 :: m ++ [10, 5, 1, 0, 0, 0, 0, 0, 0, 0])) (nb := [(14 :: m, 1)]) (wn := [i + 2, 10]) (by simp) (by simp)
      (fun u' hu' => by
        rw [size_two (by omega)]
        exact .cons (at_last (size_nat (by omega))) ⟨by omega, ⟨m, _, rfl, hm⟩, .inl ⟨rfl, rfl⟩⟩ .nil) E q0
    have T := t238_ok ht 16777216 (j + 1 + 9) a u cs 16777217 R (by omega) (by omega) (by omega) (by omega)
    rw [E] at T
    rcases T with T | ⟨_, _, _, _, _, _, _, _, d6, d7, _⟩
    · exact absurd T q0
    simp only at d6 d7
    rw [copy_ok ht (by omega) d7, slice_split (b := (i + 1).toNat) (by omega) (by omega), slice_split (a := (i + 1).toNat) (b := j.toNat) (by omega) (by omega),
      slice_split (a := j.toNat) (b := (j + 1 + 9).toNat) (by omega) (by omega), slice_one c1 (by decide) L, hsl,
      show slice t j.toNat (j + 1 + 9).toNat = [10, 5, 1, 0, 0, 0, 0, 0, 0, 0] by rw [← W]; simp only [slice]; congr 1; omega,
      show bpush (bpush u1 (i + 2)) 10 = u1 ++ [i + 2, 10] by simp [bpush], ← List.append_assoc (14 :: m), ← List.append_assoc [18]]
    rw [x3]
    simp only [clause, ST, Option.bind_some, ite_true, List.head?_cons, W, and_self, D]
    exact K
end TypSound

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
theorem t159_len {b : UInt64} : ∀ (n : Nat) (i a : UInt64) (u : Buf), (t159 n t i a b u).2.2.length ≤ u.length + 2 * n
  | 0, _, _, _ => by simp [t159]
  | n + 1, i, a, u => by
    simp only [t159]
    generalize (if a < b then _ else (0 : UInt64)) = q
    split
    · exact Nat.le_trans (t159_len n _ _ _) (by simp [bpush]; omega)
    · simp only; omega

/-- the scan for the counter's pattern: it reads the names of `pre`, as long as there are parameters left -/
theorem t159_ok (ht : Txt t) {b : UInt64} : ∀ (n : Nat) (i a : UInt64) (u : Buf) (cs : List Nat) (F : Nat), Rows (ParR P) u a b cs → t.length - i.toNat < n → t.length - i.toNat < F →
    i.toNat ≤ t.length → u.length + t.length ≤ 33554430 + i.toNat →
    ∃ ns w w' a1 e, t159 n t i a b u = (e, a1, u ++ w') ∧ ns.length ≤ cs.length ∧ (ns.length < cs.length → pre F (t.drop i.toNat) = (ns, w, t.drop e.toNat)) ∧
      Rows (ParR P) (u ++ w') a1 b (cs.drop ns.length) ∧ Rows (BindR t P) (u ++ w') (bsize u) (bsize (u ++ w')) (ns.zip cs) ∧ w = slice t i.toNat e.toNat ∧ i.toNat ≤ e.toNat ∧ e.toNat ≤ t.length ∧
      w'.length + i.toNat ≤ e.toNat
  | 0, _, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, i, a, u, cs, 0, _, _, h2, _, _ => by omega
  | n + 1, i, a, u, cs, F + 1, R, h1, h2, hi, hu => by
    have L := ht.1
    have LL := R.lt (by omega)
    have stop : (cs ≠ [] → pre (F + 1) (t.drop i.toNat) = ([], [], t.drop i.toNat)) →
        ∃ ns w w' a1 e, (i, a, u) = (e, a1, u ++ w') ∧ ns.length ≤ cs.length ∧ (ns.length < cs.length → pre (F + 1) (t.drop i.toNat) = (ns, w, t.drop e.toNat)) ∧
      Rows (ParR P) (u ++ w') a1 b (cs.drop ns.length) ∧ Rows (BindR t P) (u ++ w') (bsize u) (bsize (u ++ w')) (ns.zip cs) ∧ w = slice t i.toNat e.toNat ∧ i.toNat ≤ e.toNat ∧ e.toNat ≤ t.length ∧
      w'.length + i.toNat ≤ e.toNat := fun h =>
      ⟨[], [], [], a, i, by simp, by simp, fun q => h (by rintro rfl; simp at q), by simpa using R, by simpa using Rows.nil, by simp [slice], Nat.le_refl _, hi, by simp⟩
    simp only [t159, beq_iff_eq]
    cases R with
    | nil => simp only [UInt64.lt_iff_toNat_lt, Nat.lt_irrefl, ite_false, show ¬ ((0 : UInt64) = 15) by decide]; exact stop fun h => absurd rfl h
    | cons R1 R2 R3 =>
      rename_i x p c cs
      have ab : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at LL; omega
      have v1 := R1.rd (by omega) 1 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
      simp only [ab, ite_true, v1]
      by_cases h14 : bget t i = 14
      rotate_left
      · simp only [h14, ite_false, show ¬ ((0 : UInt64) = 15) by decide]
        exact stop fun _ => by simp only [pre, name_no h14]
      simp only [h14, ite_true]
      rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
      · simp only [h0, ite_true, show ¬ ((0 : UInt64) = 15) by decide, ite_false]
        exact stop fun _ => by simp only [pre, hn]
      simp only [h0, ite_false]
      by_cases h15 : bget t (t0 t i) = 15
      rotate_left
      · simp only [h15, ite_false]
        refine stop fun _ => ?_
        simp only [pre, hn]
        split
        · rename_i e; injection e with e; injection e with _ e; exact absurd e (word_no h15)
        · rfl
      simp only [h15, ite_true]
      obtain ⟨x1, x2, x3⟩ := word_at h15 (by decide) L
      have hb : bpush (bpush u (i + 1)) p = u ++ [i + 1, p] := by simp [bpush]
      rw [hb]
      obtain ⟨ns, w, w', a1, e, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := t159_ok ht n (t0 t i + 1) (a + 2) (u ++ [i + 1, p]) cs F (R3.app _) (by omega) (by omega) (by omega) (by simp; omega)
      refine ⟨(14 :: m) :: ns, (14 :: m) ++ [15] ++ w, [i + 1, p] ++ w', a1, e, by rw [d1, List.append_assoc], by simp; omega, fun q => ?_, by rw [← List.append_assoc]; simpa using d4, ?_, ?_, by omega, d8, by rw [List.length_append]; simp; omega⟩
      · simp only [pre, hn, x3, d3 (by simpa using q)]
      · rw [← List.append_assoc, List.zip_cons_cons]
        refine .cons (x := i + 1) (p := p) (((at_last (size_nat (by omega))).app _)) ⟨by omega, ⟨m, _, rfl, hm⟩, R2⟩ ?_
        rw [← size_two (by omega) (i + 1) p]; exact d5
      · rw [d6, slice_split (a := i.toNat) (b := (t0 t i).toNat) (by omega) (by omega), slice_split (a := (t0 t i).toNat) (b := (t0 t i + 1).toNat) (by omega) (by omega), hsl, slice_one h15 (by decide) L, List.append_assoc]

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

/-- from the counter's pattern on; `w9` are the rows of the names `l0` before it, `wn` is the row of the predecessor -/
theorem tail_ok {F : Nat} (hF : F = 16777216) (ht : Txt t) (Wd : World t ss P u) {h : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) {a b v : UInt64} {cs : List Nat} {res : Nat}
    {w9 : W} {l0 : List (W × Nat)} (R0 : Rows (BindR t P) (u ++ w9) (bsize u) (bsize (u ++ w9)) l0) (R : Rows (ParR P) (u ++ w9) a b cs) (hv : TyR P res v) {i e : UInt64} (hi : i.toNat ≤ e.toNat) (he : e.toNat ≤ t.length) (h4 : 4 ≤ u.length) (hu : (u ++ w9).length + t.length ≤ 33554422 + e.toNat) (o w0 : W)
    {nb : List (W × Nat)} {wn : W} (hw : wn.length ≤ 2) (hl : nb.length ≤ 1) (hnb : ∀ u' : Buf, u'.length < 33554430 → Rows (BindR t P) (u' ++ wn) (bsize u') (bsize (u' ++ wn)) nb) {q : UInt64} {u1 : Buf}
    (E : t238 F t e a b (u ++ w9) = (q, u1)) (q0 : q ≠ 0) :
    LoopOk t ss ds u o i ((pats ((t.drop e.toNat).length + 1) (t.drop e.toNat)).bind fun (ns, w', r3) =>
        if ns.length ≠ cs.length then none else (body ss ds (l0 ++ ns.zip cs ++ nb) res r3).map fun (o, r4) => (w0 ++ w' ++ o, r4))
      (t239 F t h (bsize u) (bsize (u1 ++ wn)) v q (u1 ++ wn) (o ++ (w0 ++ slice t e.toNat q.toNat))) := by
  have L := ht.1
  have hu9 : (u ++ w9).length = u.length + w9.length := List.length_append
  have T := t238_ok ht F e a (u ++ w9) cs ((t.drop e.toNat).length + 1) R (by omega) (by simp) he (by omega)
  rw [E] at T
  rcases T with T | ⟨ns, w, w', d1, d2, d3, d4, d5, d6, d7, d8⟩
  · exact absurd T q0
  simp only at d1 d2 d3 d4 d5 d6 d7 d8
  subst d3
  have RR := ((R0.app w').append d4 |>.app wn).append (hnb (u ++ w9 ++ w') (by simp; omega))
  have ln : (l0 ++ ns.zip cs ++ nb).length < 16777216 := by
    have := ((R0.app w').append d4).lt (by simp; omega)
    rw [size_nat (u := u) (by omega), size_nat (u := u ++ w9 ++ w') (by simp; omega)] at this
    simp only [List.length_append] at this ⊢; omega
  rw [List.append_assoc u w9 w', List.append_assoc u (w9 ++ w') wn] at RR ⊢
  have B := t239_ok (ds := ds) ht hv d7 F (l0 ++ ns.zip cs ++ nb) (u ++ (w9 ++ w' ++ wn)) (o ++ (w0 ++ slice t e.toNat q.toNat)) h (bsize u) [] (Wd.app _) RR (Sc.app _) hh (by simp; omega) (hF ▸ ln) (by omega) (by simp; omega)
  refine B.of (by omega) ?_
  intro x r hx
  rw [d1]; simp only [Option.bind_some, d2, ne_eq, not_true_eq_false, ite_false]
  simp only [List.append_nil] at hx
  simp only [body, hx, Option.map_some, d5]

theorem t238_over {a b : UInt64} (n : Nat) (i : UInt64) (u : Buf) (h : a < b → False) (h' : a ≠ b) : (t238 n t i a b u).1 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : ¬ a < b := h
    simp only [t238, beq_iff_eq, h1, h', ite_false]
    split
    · rfl
    · split
      · simp only [show ¬ ((0 : UInt64) = 14) by decide, ite_false]
      · simp only [show ¬ ((0 : UInt64) = 14) by decide, ite_false]

theorem t241_ok (ht : Txt t) (Wd : World t ss P u) {h : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) {a b v : UInt64} {cs : List Nat} {res : Nat}
    (R : Rows (ParR P) u a b cs) (hv : TyR P res v) (step : Bool) {i : UInt64} (hi : i.toNat ≤ t.length) (h4 : 4 ≤ u.length) (ha : a.toNat ≤ u.length) (hu : u.length + t.length ≤ 33554431 + i.toNat) (o : W) :
    LoopOk t ss ds u o (i + 10) (clause ss ds step cs res (t.drop i.toNat)) (t241 t h i (if step then 1 else 0) a b v u o) := by
  have L := ht.1
  obtain ⟨F, hF⟩ : ∃ F : Nat, F = 16777216 := ⟨_, rfl⟩
  unfold t241
  rw [← hF]
  dsimp only
  by_cases h18 : bget t i = 18
  rotate_left
  · left
    simp only [show (bget t i == 18) = false by simpa using h18, Bool.false_eq_true, ite_false]
    refine t239_zero (by omega) _ _ _ _ _ _ _ ?_
    have l1 := t159_len (t := t) (b := b) F (i + 1) a u
    have l2 := t238_len (t := t) (b := b) F ((if (if step = true then (1 : UInt64) else 0) == 1 then t0 t (t159 F t (i + 1) a b u).1 + 1 else (t159 F t (i + 1) a b u).1) + 9) ((t159 F t (i + 1) a b u).2.1 + 2) (t159 F t (i + 1) a b u).2.2
    generalize t238 F t _ _ b _ = p at l2 ⊢
    split <;> simp [bpush] <;> omega
  obtain ⟨x1, x2, x3⟩ := word_at h18 (by decide) L
  obtain ⟨n0, w0, w9, a1, e, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := t159_ok ht F (i + 1) a u cs ((t.drop (i + 1).toNat).length + 1) R (by omega) (by simp) (by omega) (by omega)
  rw [y1]
  simp only
  generalize E : t238 F t _ (a1 + 2) b (u ++ w9) = p
  obtain ⟨q, u1⟩ := p
  simp only
  generalize hk : (if (bget t i == 18) = true then _ else (0 : UInt64)) = k
  by_cases k0 : k = 0
  · rw [k0]; left
    refine t239_zero (by omega) _ _ _ _ _ _ _ ?_
    have hl : u1.length ≤ (u ++ w9).length + 2 * F := by
      have h := congrArg (fun p => p.2.length) E; simp only at h; rw [← h]; exact t238_len _ _ _ _
    rw [List.length_append] at hl
    split <;> simp [bpush] <;> omega
  rw [← hk] at k0
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, q0, c7⟩ := chain6 k0
  rw [hk] at c7; clear hk k0; subst c7
  simp only [beq_iff_eq] at c1 c2 c3 c4 c5 c6
  -- the counter has a parameter
  have hc0 : n0.length < cs.length := by
    rcases Nat.lt_or_ge n0.length cs.length with h | h
    · exact h
    · exfalso; apply q0
      rw [List.drop_eq_nil_of_le h] at y4
      have : a1 = b := by cases y4; rfl
      subst this
      have hb : a1.toNat < 2 ^ 40 := by
        have LL := R.lt (by omega)
        by_cases h0 : cs = []
        · subst h0; simp at LL; omega
        · have := LL.2 h0; omega
      have e2 : (a1 + 2).toNat = a1.toNat + 2 := by rw [toU (by simp; omega)]; rfl
      refine Eq.trans (congrArg (·.1) E).symm ?_
      exact t238_over F _ (u ++ w9) (fun h => by rw [UInt64.lt_iff_toNat_lt] at h; omega) (fun h => by have := congrArg UInt64.toNat h; omega)
  obtain ⟨c0, cs', hcs⟩ : ∃ c0 cs', cs.drop n0.length = c0 :: cs' := by
    cases h : cs.drop n0.length with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c0 cs' => exact ⟨c0, cs', rfl⟩
  rw [hcs] at y4
  have R' : Rows (ParR P) (u ++ w9) (a1 + 2) b cs' := by cases y4; assumption
  have hpre := y3 hc0
  have he0 : cs.eraseIdx n0.length = cs.take n0.length ++ cs' := by
    rw [List.eraseIdx_eq_take_drop_succ, ← List.tail_drop, hcs]; rfl
  have hlen : cs.length = n0.length + 1 + cs'.length := by
    have := congrArg List.length hcs; simp at this; omega
  have hz0 : n0.zip cs = n0.zip (cs.take n0.length) := by
    conv => lhs; rw [← List.take_append_drop n0.length cs, ← List.append_nil n0]
    rw [List.zip_append (by simp; omega)]; simp
  have hfun : ∀ (ws : W) (nb : List (W × Nat)), (fun (x : List W × W × W) => if n0.length + 1 + x.1.length ≠ cs.length then none else
        (body ss ds ((n0 ++ x.1).zip (cs.eraseIdx n0.length) ++ nb) res x.2.2).map fun (z : W × W) => (ws ++ x.2.1 ++ z.1, z.2)) =
      (fun (x : List W × W × W) => if x.1.length ≠ cs'.length then none else (body ss ds (n0.zip cs ++ x.1.zip cs' ++ nb) res x.2.2).map fun (z : W × W) => (ws ++ x.2.1 ++ z.1, z.2)) := by
    intro ws nb; funext x
    rw [he0, List.zip_append (by simp; omega), ← hz0, hlen]
    simp only [ne_eq, show (n0.length + 1 + x.1.length = n0.length + 1 + cs'.length) ↔ (x.1.length = cs'.length) by omega]
  have hu9 : (u ++ w9).length = u.length + w9.length := List.length_append
  have i10 : (i + 10).toNat = i.toNat + 10 := by rw [toU (by simp; omega)]; rfl
  cases step
  · simp only [Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide, show ((0 : UInt64) == 1) = false from rfl] at c3 c4 c5 c6 E ⊢
    have el : (e + 9).toNat < t.length := by
      rcases Nat.lt_or_ge (e + 9).toNat t.length with h | h
      · exact h
      · have := t238_end (b := b) F _ (a1 + 2) (u ++ w9) h; rw [E] at this; exact absurd this q0
    have ee : ∀ k : UInt64, k.toNat < 11 → (e + k).toNat = e.toNat + k.toNat := fun k hk => toU (by omega)
    have e9 : (e + 9).toNat = e.toNat + 9 := (ee 9 (by decide)).trans (by simp)
    simp only [UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff, and_assoc, BufL.bget_eq_getD, ee 1 (by decide), ee 2 (by decide), ee 3 (by decide), ee 4 (by decide), ee 5 (by decide), ee 6 (by decide), ee 7 (by decide), ee 8 (by decide)] at c6
    simp at c6
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := c6
    have W : (t.drop e.toNat).take 9 = [5, 0, 0, 0, 0, 0, 0, 0, 0] := by
      rw [take_words 9 e.toNat (by omega)]
      rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD] at c4
      simp [List.range_succ, z1, z2, z3, z4, z5, z6, z7, z8, c4]
    have D : t.drop e.toNat = [5, 0, 0, 0, 0, 0, 0, 0, 0] ++ t.drop (e + 9).toNat := by
      rw [← W, e9, ← List.drop_drop, List.take_append_drop]
    have ST : splitTok (t.drop e.toNat) = some ([5, 0, 0, 0, 0, 0, 0, 0, 0], t.drop (e + 9).toNat) := by
      rw [D]; simp [splitTok]
    have K := tail_ok (ds := ds) hF ht Wd Sc hh y5 R' hv (i := i + 10) (e := e + 9) (by omega) (by omega) h4 (by omega) o (w0 := [18] ++ w0 ++ [5, 0, 0, 0, 0, 0, 0, 0, 0]) (nb := []) (wn := []) (by simp) (by simp)
      (fun u' _ => by simpa using Rows.nil) E q0
    simp only [List.append_nil] at K
    have T := t238_ok ht F (e + 9) (a1 + 2) (u ++ w9) cs' 16777217 R' (by omega) (by omega) (by omega) (by omega)
    rw [E] at T
    rcases T with T | ⟨_, _, _, _, _, _, _, _, d6, d7, _⟩
    · exact absurd T q0
    simp only at d6 d7
    rw [hF, copy_ok ht (by omega) d7, ← hF, slice_split (b := (i + 1).toNat) (by omega) (by omega), slice_split (a := (i + 1).toNat) (b := e.toNat) (by omega) (by omega), slice_split (a := e.toNat) (b := (e + 9).toNat) (by omega) (by omega),
      slice_one c1 (by decide) L, ← y6, show slice t e.toNat (e + 9).toNat = [5, 0, 0, 0, 0, 0, 0, 0, 0] by rw [← W]; simp only [slice]; congr 1; omega, ← List.append_assoc w0, ← List.append_assoc [18], ← List.append_assoc [18]]
    rw [x3]
    simp only [clause, hpre, ST, Option.bind_some, Bool.false_eq_true, ite_false, ite_true]
    have hf := hfun ([18] ++ w0 ++ [5, 0, 0, 0, 0, 0, 0, 0, 0]) []
    rw [hf]; simpa only [List.append_nil] using K
  · simp only [ite_true, show ((1 : UInt64) == 1) = true from rfl] at c3 c4 c5 c6 E ⊢
    rcases name_ok ht c4 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
    · exact absurd (by simpa using h0) c2
    generalize t0 t e = j at *
    have el : (j + 1 + 9).toNat < t.length := by
      rcases Nat.lt_or_ge (j + 1 + 9).toNat t.length with h | h
      · exact h
      · have := t238_end (b := b) F _ (a1 + 2) (u ++ w9) h; rw [E] at this; exact absurd this q0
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
    have ST : splitTok (t.drop e.toNat) = some (14 :: m, t.drop j.toNat) := by
      obtain ⟨y1, y2, y3⟩ := word_at c4 (by decide) L
      rw [y3]; simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, hm, Option.map_some]
    have K := tail_ok (ds := ds) hF ht Wd Sc hh y5 R' hv (i := i + 10) (e := j + 1 + 9) (by omega) (by omega) h4 (by omega) o (w0 := [18] ++ w0 ++ (14 :: m ++ [10, 5, 1, 0, 0, 0, 0, 0, 0, 0])) (nb := [(14 :: m, 1)]) (wn := [e + 1, 10]) (by simp) (by simp)
      (fun u' hu' => by
        rw [size_two (by omega)]
        exact .cons (at_last (size_nat (by omega))) ⟨by omega, ⟨m, _, rfl, hm⟩, .inl (.inl ⟨rfl, rfl⟩)⟩ .nil) E q0
    have T := t238_ok ht F (j + 1 + 9) (a1 + 2) (u ++ w9) cs' 16777217 R' (by omega) (by omega) (by omega) (by omega)
    rw [E] at T
    rcases T with T | ⟨_, _, _, _, _, _, _, _, d6, d7, _⟩
    · exact absurd T q0
    simp only at d6 d7
    rw [hF, copy_ok ht (by omega) d7, ← hF, slice_split (b := (i + 1).toNat) (by omega) (by omega), slice_split (a := (i + 1).toNat) (b := e.toNat) (by omega) (by omega), slice_split (a := e.toNat) (b := j.toNat) (by omega) (by omega),
      slice_split (a := j.toNat) (b := (j + 1 + 9).toNat) (by omega) (by omega), slice_one c1 (by decide) L, ← y6, hsl,
      show slice t j.toNat (j + 1 + 9).toNat = [10, 5, 1, 0, 0, 0, 0, 0, 0, 0] by rw [← W]; simp only [slice]; congr 1; omega,
      show bpush (bpush u1 (e + 1)) 10 = u1 ++ [e + 1, 10] by simp [bpush], ← List.append_assoc (14 :: m), ← List.append_assoc w0, ← List.append_assoc [18], ← List.append_assoc [18]]
    rw [x3]
    simp only [clause, hpre, ST, Option.bind_some, ite_true, List.head?_cons, W, and_self, D]
    have hf := hfun ([18] ++ w0 ++ (14 :: m ++ [10, 5, 1, 0, 0, 0, 0, 0, 0, 0])) [(14 :: m, 1)]
    rw [hf]; exact K
end TypSound

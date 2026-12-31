/- Nano/Lexer/TypOper: a step after a complete operand (`t226`, `t228`) against `TypSpec.oper`. -/
import Nano.Lexer.TypWf
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### a new name in the scope -/
theorem at_len {p : Nat} {ws : W} (h : At u p ws) (h0 : ws ≠ []) : p + ws.length ≤ u.length := by
  have := h.lt; have := List.length_pos_iff.2 h0; omega
theorem Scope.le {h env} (S : Scope t ss P ds u h env) (hu : 4 ≤ u.length) : h.toNat + 4 ≤ u.length := by
  obtain ⟨l, g, C, L, G, -⟩ := S
  rcases l with _ | ⟨⟨n, q⟩, l⟩
  · rcases g with _ | ⟨⟨n, q⟩, g⟩
    · cases C; simpa using hu
    · cases C with | cons c1 c2 c3 c4 c5 =>
      have := (G n).1 h (by simp)
      rcases this with ⟨d, _, _, _, _, _, _, _, A, _⟩ | ⟨c, _, _, _, _, _, _, _, A⟩
      · have := at_len A (by simp); simp at this; omega
      · have := at_len A (by simp); simp at this; omega
  · cases C with | cons c1 c2 c3 c4 c5 =>
    cases L with | cons A _ _ _ => have := at_len A (by simp); simp at this; omega
theorem scope_cons (hu : u.length < 33554000) (h4 : 4 ≤ u.length) {h x p : UInt64} {n : W} {c : Nat} {env} (S : Scope t ss P ds u h env) (Nx : Nm t x n) (hc : codeOf ss n = none) (T : TyR P c p) :
    Scope t ss P ds (u ++ [h, x, 0, p]) (UInt64.ofNat u.length) ((n, c) :: env) := by
  have le := S.le h4
  have z : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
  obtain ⟨l, g, C, L, G⟩ := S.app [h, x, 0, p]
  refine ⟨(n, _) :: l, g, ?_, .cons (at_last z) T hc L, G⟩
  exact .cons (by omega) (by omega) (At.left (b := [0, p]) (at_last z)) Nx C

/-! ### the part around the innermost one -/
theorem Stk.pop {r : UInt64} {s : St} {f : Fr} {fs : List Fr} (H : Stk t ss P ds u r s.env s.e s.l s.stk) (hs : s.stk = f :: fs) (hb : f.k ≠ .body) :
    ∃ r' g a b p h ex cu i, At u r.toNat [r', g, a, b, p, h, ex, lb s.l, cu, i] ∧ KR t ss P u f.k g a b p ∧ ExR P s.e ex ∧ f.n ≤ s.env.length ∧
      Stk t ss P ds u r' (back s f fs).env (back s f fs).e (back s f fs).l (back s f fs).stk := by
  obtain ⟨env, stk, e, c, l⟩ := s
  simp only at hs H; subst hs
  cases H with
  | body _ _ _ _ h => exact absurd h hb
  | part A K _ _ E N _ _ H' => exact ⟨_, _, _, _, _, _, _, _, _, A, K, E, N, H'⟩

/-- `t210` on a longer buffer -/
theorem goes_lift {w : W} (hw : w.length ≤ 10) (hu : (u ++ w).length < 33554000) {r env e l stk} (H : Stk t ss P ds (u ++ w) r env e l stk) {h ex cu i : UInt64} {s : St}
    (G : Goes t ss P ds (u ++ w) (t210 (u ++ w) r h ex cu i) s i) : Goes t ss P ds u (t210 (u ++ w) r h ex cu i) s i := by
  obtain ⟨q, g, a, b, p, h0, e0, c0, i0, A, -⟩ := H.top
  refine ⟨?_, G.2⟩
  rw [t210_eq hu A]; exact ⟨w ++ [q, g, a, b, p, h, ex, lb l, cu, i], by simp, by simp; omega⟩
theorem rej_lift {w : W} (hw : w.length ≤ 10) (hu : (u ++ w).length < 33554000) {r env e l stk} (H : Stk t ss P ds (u ++ w) r env e l stk) (h ex cu : UInt64) :
    Rej u (t210 (u ++ w) r h ex cu 0) := by
  obtain ⟨q, g, a, b, p, h0, e0, c0, i0, A, -⟩ := H.top
  rw [t210_eq hu A]; exact ⟨⟨w ++ [q, g, a, b, p, h, ex, lb l, cu, 0], by simp, by simp; omega⟩, u ++ w ++ [q, g, a, b, p, h, ex, lb l, cu], by simp⟩

/-! ### after a field of a structure value -/
/-- the end `)` after `⟩` or `}` -/
def finR (ss : List S) (s1 : St) (w : W) (c : Nat) (r : W) : Option (W × St × W) := (done ss s1 c).map fun (w', s2) => (w ++ w', s2, r)

/-- `⟨ … ⟩` -/
theorem t226_anon (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {c k : Nat} {a b i p : UInt64} (C : CurF t ss P u c k a b) (o e : W) :
    StepOk t ss P ds u o i ((row ss c).bind fun t' => match t'.flds[k + 1]? with
      | some g => if bget t i = 15 then some (e ++ [15] ++ opn g.ty (wrap ss s.l g.ty), push s (.anon c (k + 1)) g.ty (inl ss s.l g.ty), t.drop (i + 1).toNat) else none
      | none => (match t.drop (i + 1).toNat with | 7 :: r1 => if bget t i = RA then finR ss s (e ++ [7]) c r1 else none | _ => none))
      (t226 t u r i (bget t i) 9 a b 0 (o ++ e)) := by
  have L := ht.1
  have T10 : ∀ {n x}, TyR P n x → (n ≠ 4 ∧ n ≠ 5 → (bget u (x + 6) < 24 ↔ norm n = 1 ∨ isE ss n = true)) ∧ (x = 47 ↔ n = 4) ∧ (x = 60 ↔ n = 5) := fun h => ⟨(word_ok2 (by omega) Wd h).2, h.n4 Wd, h.n5 Wd⟩
  obtain ⟨q', g', a', b', p', h', ex', cu', i', A, -⟩ := H.top
  have r7 := A.rd (by omega) 7 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r7
  obtain ⟨T, hM, q, x, k0, v0, fs, fe, f, y, w, C1, C2, C3, C4, C5, C6⟩ := id C
  have a5 := C1.rd (by omega) 5 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at a5
  have kl : k < (flds ss c).length := (List.getElem?_eq_some_iff.1 C2).1
  have c2 : 6 ≤ c := by
    rcases Nat.lt_or_ge c 6 with h | h
    · simp [flds, row, h] at kl
    · exact h
  obtain ⟨st, S1, S2⟩ := T.struct Wd c2 hM
  have b2 : (b + 2).toNat = b.toNat + 2 := by have := C4.lt; simp at this; rw [toU (by simp; omega)]; rfl
  have LL := C6.lt (by omega)
  have ln : ((flds ss c).drop (k + 1)).length = (flds ss c).length - (k + 1) := by simp
  simp only [t226, r7, a5, beq_iff_eq, S1, Option.bind_some, ← S2, ite_true, show ¬ ((9 : UInt64) = 11) by decide, ite_false]
  by_cases more : k + 1 < (flds ss c).length
  · have f1 : (flds ss c)[k + 1]? = some (flds ss c)[k + 1] := List.getElem?_eq_getElem more
    have lt : b + 2 < fe := by rw [UInt64.lt_iff_toNat_lt]; omega
    have ne : ¬ b + 2 = fe := fun e => by rw [e] at lt; exact absurd lt (by simp [UInt64.lt_iff_toNat_lt])
    rw [f1]; simp only [lt, ite_true, ne, ite_false, ite_self]
    by_cases q15 : bget t i = 15
    · obtain ⟨x1, x2, x3⟩ := word_at q15 (by decide) L
      simp only [q15, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false]
      rw [List.drop_eq_getElem_cons more] at C6
      cases C6 with | cons g1 g2 g3 =>
      have v1 := g1.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
      have empty : ∀ (o : W), t214 16777216 t u (b + 2) (b + 2) 0 0 o = o := fun o => by simp [t214]
      rw [v1, empty]
      rw [t257_ok r7 (T10 g2.2.2.1), lb_add, t219_ok Wd (.inr g2.2.2.1)]
      refine .inr ⟨by simp [bpush], i + 1, ?_, by omega, by omega, rfl⟩
      exact goes_push hu H (k := .anon _ _) ⟨rfl, rfl, T, hM, q, x, k0, v0, fs, fe, _, _, _, C1, f1, by omega, g1, g2.2.2.1, g3⟩ (by simp) (.inr g2.2.2.1) (by simp [isArg]) _ _
    · simp only [q15, ite_false, show ¬ ((0 : UInt64) = 7) by decide]; exact t212_rej _ _ _ _
  · have f1 : (flds ss c)[k + 1]? = none := List.getElem?_eq_none (by omega)
    have nl : ¬ b + 2 < fe := by
      have : ((flds ss c).drop (k + 1)).length = 0 := by omega
      have := List.eq_nil_of_length_eq_zero this
      rw [this] at C6; cases C6; simp [UInt64.lt_iff_toNat_lt]
    have ee : b + 2 = fe := by
      have : ((flds ss c).drop (k + 1)).length = 0 := by omega
      have := List.eq_nil_of_length_eq_zero this
      rw [this] at C6; cases C6; rfl
    rw [f1]; simp only [nl, ite_false]
    by_cases q15 : bget t i = 15
    · have b0 : ¬ (0 : UInt64) = b + 2 := fun e => by rw [← e] at b2; simp at b2
      simp only [q15, ite_true, b0, ite_false, RA, show ¬ ((15 : UInt64) = 103) by decide]
      split
      · exact t209_rej _ _ _ _ _ _ _ _
      · exact t209_rej _ _ _ _ _ _ _ _
    · have empty : ∀ (o : W), t214 16777216 t u fe fe 0 1 o = o := fun o => by simp [t214]
      simp only [q15, ite_false, ee, empty, ite_true, RA]
      by_cases q85 : bget t i = 103
      · obtain ⟨x1, x2, x3⟩ := word_at q85 (by decide) L
        simp only [q85, ite_true]
        by_cases k7 : bget t (i + 1) = 7
        · obtain ⟨y1, y2, y3⟩ := word_at k7 (by decide) L
          rw [UInt64.add_assoc] at y2 y3; change (i + 2).toNat = _ at y2; change _ = 7 :: t.drop (i + 2).toNat at y3
          rw [y3]; simp only [k7, ite_true]
          exact (by rw [show t26 (o ++ e) 7 = o ++ (e ++ [7]) by simp [bpush]]; exact fin_ok hu Wd H T (by omega) (by omega) o _)
        · simp only [k7, ite_false]
          split
          · rename_i r1 e; exact absurd e (word_no k7)
          · exact t212_rej _ _ _ _
      · simp only [q85, ite_false, show ¬ ((0 : UInt64) = 7) by decide]
        split <;> exact t212_rej _ _ _ _
/-- `{ x := …, y := … }` -/
theorem t226_recd (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {c k : Nat} {a b i : UInt64} (C : CurF t ss P u c k a b) (o e : W) :
    StepOk t ss P ds u o i ((row ss c).bind fun t' => match t'.flds[k + 1]? with
      | some g => if bget t i = 15 then (fldEq ss c (t.drop (i + 1).toNat)).bind fun (j, _, r1) =>
          if j = k + 1 then some (e ++ [15] ++ opn g.ty (wrap ss s.l g.ty), push s (.recd c j) g.ty (inl ss s.l g.ty), r1) else none else none
      | none => (match t.drop (i + 1).toNat with | 7 :: r1 => if bget t i = RB then finR ss s (e ++ [7]) c r1 else none | _ => none))
      (t226 t u r i (bget t i) 10 a b 0 (o ++ e)) := by
  have L := ht.1
  have T10 : ∀ {n x}, TyR P n x → (n ≠ 4 ∧ n ≠ 5 → (bget u (x + 6) < 24 ↔ norm n = 1 ∨ isE ss n = true)) ∧ (x = 47 ↔ n = 4) ∧ (x = 60 ↔ n = 5) := fun h => ⟨(word_ok2 (by omega) Wd h).2, h.n4 Wd, h.n5 Wd⟩
  obtain ⟨q', g', a', b', p', h', ex', cu', i', A, -⟩ := H.top
  have r7 := A.rd (by omega) 7 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r7
  obtain ⟨T, hM, q, x, k0, v0, fs, fe, f, y, w, C1, C2, C3, C4, C5, C6⟩ := id C
  have a5 := C1.rd (by omega) 5 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at a5
  have a4 := C1.rd (by omega) 4 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at a4
  have kl : k < (flds ss c).length := (List.getElem?_eq_some_iff.1 C2).1
  have c2 : 6 ≤ c := by
    rcases Nat.lt_or_ge c 6 with h | h
    · simp [flds, row, h] at kl
    · exact h
  obtain ⟨st, S1, S2⟩ := T.struct Wd c2 hM
  have b2 : (b + 2).toNat = b.toNat + 2 := by have := C4.lt; simp at this; rw [toU (by simp; omega)]; rfl
  have LL := C6.lt (by omega)
  have ln : ((flds ss c).drop (k + 1)).length = (flds ss c).length - (k + 1) := by simp
  have e3 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have F := t213_ok ht (by omega) Wd (i := i + 1) T hM
  rw [a4] at F
  simp only [t226, r7, a5, beq_iff_eq, S1, Option.bind_some, ← S2, ite_true, show ¬ ((10 : UInt64) = 11) by decide, show ¬ ((10 : UInt64) = 9) by decide, ite_false]
  by_cases q15 : bget t i = 15
  · obtain ⟨x1, x2, x3⟩ := word_at q15 (by decide) L
    simp only [q15, ite_true, show ¬ ((15 : UInt64) = RB) by decide, ite_false]
    generalize t213 t u a (i + 1) = v at F ⊢
    cases ef : fldEq ss c (t.drop (i + 1).toNat) with
    | none =>
      rw [ef] at F; simp only at F; subst F
      have b0 : ¬ (0 : UInt64) = b + 2 := fun e => by rw [← e] at b2; simp at b2
      simp only [b0, ite_false, ite_true, Option.bind_none]
      split
      · exact t209_rej _ _ _ _ _ _ _ _
      · split <;> exact t209_rej _ _ _ _ _ _ _ _
    | some kf =>
      obtain ⟨j, f', r2⟩ := kf
      rw [ef] at F; simp only at F; obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := F
      have jl : j < (flds ss c).length := (List.getElem?_eq_some_iff.1 F1).1
      have jv : v = b + 2 ↔ j = k + 1 := by rw [← UInt64.toNat_inj]; omega
      simp only [Option.bind_some, jv]
      by_cases ej : j = k + 1
      · subst ej
        have := jv.2 rfl
        rw [F1]; simp only [ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false, ← this]
        obtain ⟨-, -, _, _, _, _, _, _, f2, _, _, -, G1, -, G2, G3, -⟩ := id F4
        rw [F1] at G1; injection G1 with G1; subst G1
        have v1 := G2.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
        have empty : ∀ (o : W), t214 16777216 t u v v 0 0 o = o := fun o => by simp [t214]
        rw [v1, empty]
        rw [t257_ok r7 (T10 G3), lb_add, t219_ok Wd (.inr G3)]
        refine .inr ⟨by simp [bpush], _, ?_, ?_, F6, F5⟩
        · exact goes_push hu H (k := .recd _ _) ⟨rfl, rfl, F4⟩ (by simp) (.inr G3) (by simp [isArg]) _ _
        · rw [F8]; omega
      · simp only [ej, ite_false, ite_true]
        split
        · exact t209_rej _ _ _ _ _ _ _ _
        · split <;> exact t209_rej _ _ _ _ _ _ _ _
  simp only [q15, ite_false]
  by_cases more : k + 1 < (flds ss c).length
  · have f1 : (flds ss c)[k + 1]? = some (flds ss c)[k + 1] := List.getElem?_eq_getElem more
    have ne : ¬ b + 2 = fe := fun e => by have := congrArg UInt64.toNat e; omega
    rw [f1]; simp only [ne, ite_false, ite_self, show ¬ ((0 : UInt64) = 7) by decide]; exact t212_rej _ _ _ _
  · have f1 : (flds ss c)[k + 1]? = none := List.getElem?_eq_none (by omega)
    have ee : b + 2 = fe := by
      have : ((flds ss c).drop (k + 1)).length = 0 := by omega
      have := List.eq_nil_of_length_eq_zero this
      rw [this] at C6; cases C6; rfl
    have empty : ∀ (o : W), t214 16777216 t u fe fe 0 1 o = o := fun o => by simp [t214]
    rw [f1]; simp only [ee, empty, ite_true, RB]
    by_cases q85 : bget t i = 101
    · obtain ⟨x1, x2, x3⟩ := word_at q85 (by decide) L
      simp only [q85, ite_true]
      by_cases k7 : bget t (i + 1) = 7
      · obtain ⟨y1, y2, y3⟩ := word_at k7 (by decide) L
        rw [e3] at y2 y3
        rw [y3]; simp only [k7, ite_true]
        exact (by rw [show t26 (o ++ e) 7 = o ++ (e ++ [7]) by simp [bpush]]; exact fin_ok hu Wd H T (by omega) (by omega) o _)
      · simp only [k7, ite_false]
        split
        · rename_i r1 e; exact absurd e (word_no k7)
        · exact t212_rej _ _ _ _
    · simp only [q85, ite_false, show ¬ ((0 : UInt64) = 7) by decide]
      split <;> exact t212_rej _ _ _ _

/-- `{ q with x := …, y := … }` -/
theorem t226_wth (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {c k : Nat} {a b i p : UInt64} (C : CurF t ss P u c k a b) {n : W} (hn : ∃ m r, n = 14 :: m ∧ identTok (t.drop p.toNat) = some (m, r)) (o e : W) :
    StepOk t ss P ds u o i ((row ss c).bind fun t' =>
      if bget t i = 15 then (fldEq ss c (t.drop (i + 1).toNat)).bind fun (j, g, r1) =>
        if k < j then some (e ++ [15] ++ keep t' n (k + 1) j ++ opn g.ty (wrap ss s.l g.ty), push s (.wth c j n) g.ty (inl ss s.l g.ty), r1) else none
      else if bget t i = RB then
        match t.drop (i + 1).toNat with
        | 7 :: r1 => finR ss s (e ++ tail t' n (k + 1) ++ [7]) c r1
        | _ => none
      else none)
      (t226 t u r i (bget t i) 11 a b p (o ++ e)) := by
  have L := ht.1
  have T10 : ∀ {n x}, TyR P n x → (n ≠ 4 ∧ n ≠ 5 → (bget u (x + 6) < 24 ↔ norm n = 1 ∨ isE ss n = true)) ∧ (x = 47 ↔ n = 4) ∧ (x = 60 ↔ n = 5) := fun h => ⟨(word_ok2 (by omega) Wd h).2, h.n4 Wd, h.n5 Wd⟩
  obtain ⟨q', g', a', b', p', h', ex', cu', i', A, -⟩ := H.top
  have r7 := A.rd (by omega) 7 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r7
  obtain ⟨T, hM, q, x, k0, v0, fs, fe, f, y, w, C1, C2, C3, C4, C5, C6⟩ := id C
  have a5 := C1.rd (by omega) 5 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at a5
  have a4 := C1.rd (by omega) 4 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at a4
  have kl : k < (flds ss c).length := (List.getElem?_eq_some_iff.1 C2).1
  have c2 : 6 ≤ c := by
    rcases Nat.lt_or_ge c 6 with h | h
    · simp [flds, row, h] at kl
    · exact h
  obtain ⟨st, S1, S2⟩ := T.struct Wd c2 hM
  have b2 : (b + 2).toNat = b.toNat + 2 := by have := C4.lt; simp at this; rw [toU (by simp; omega)]; rfl
  have LL := C6.lt (by omega)
  have ln : ((flds ss c).drop (k + 1)).length = (flds ss c).length - (k + 1) := by simp
  have e3 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have F := t213_ok ht (by omega) Wd (i := i + 1) T hM
  rw [a4] at F
  have flen : (flds ss c).length < 16777216 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, R2, -⟩ := T.trow Wd; exact flds_len (by omega) R2
  simp only [t226, r7, a5, beq_iff_eq, S1, Option.bind_some, ite_true, show ¬ ((11 : UInt64) = 9) by decide, show ¬ ((11 : UInt64) = 10) by decide, ite_false]
  by_cases q15 : bget t i = 15
  · obtain ⟨x1, x2, x3⟩ := word_at q15 (by decide) L
    simp only [q15, ite_true]
    generalize t213 t u a (i + 1) = v at F ⊢
    cases ef : fldEq ss c (t.drop (i + 1).toNat) with
    | none =>
      rw [ef] at F; simp only at F; subst F
      have b0 : ¬ b < (0 : UInt64) := by simp [UInt64.lt_iff_toNat_lt]
      simp only [b0, ite_false, ite_true, Option.bind_none]; exact t209_rej _ _ _ _ _ _ _ _
    | some kf =>
      obtain ⟨j, f', r2⟩ := kf
      rw [ef] at F; simp only at F; obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := F
      have jl : j < (flds ss c).length := (List.getElem?_eq_some_iff.1 F1).1
      have jv : b < v ↔ k < j := by rw [UInt64.lt_iff_toNat_lt]; omega
      simp only [Option.bind_some, jv]
      by_cases ej : k < j
      · simp only [ej, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false]
        obtain ⟨-, -, _, _, _, _, _, _, f2, _, _, -, G1, -, G2, G3, -⟩ := id F4
        rw [F1] at G1; injection G1 with G1; subst G1
        have v1 := G2.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
        have RT := C6.take (by omega) (j - (k + 1)) (by omega) v (by omega)
        rw [v1, t214_eq ht (by omega) Wd hn 0 _ _ _ _ _ (by rw [List.length_take]; omega) RT, keep_eq (s := st) n (k + 1) j _ (by rw [S2])]
        rw [t257_ok r7 (T10 G3), lb_add, t219_ok Wd (.inr G3)]
        refine .inr ⟨by simp [bpush], _, ?_, by omega, F6, F5⟩
        exact goes_push hu H (k := .wth _ _ _) ⟨rfl, hn, F4⟩ (by simp) (.inr G3) (by simp [isArg]) _ _
      · simp only [ej, ite_false, ite_true]; exact t209_rej _ _ _ _ _ _ _ _
  simp only [q15, ite_false, RB]
  by_cases q83 : bget t i = 101
  · obtain ⟨x1, x2, x3⟩ := word_at q83 (by decide) L
    simp only [q83, ite_true]
    by_cases k7 : bget t (i + 1) = 7
    · obtain ⟨y1, y2, y3⟩ := word_at k7 (by decide) L
      rw [e3] at y2 y3
      rw [y3]; simp only [k7, ite_true]
      rw [t214_eq ht (by omega) Wd hn 1 _ _ _ _ _ (by omega) C6]
      have : t26 (o ++ e ++ ((flds ss c).drop (k + 1)).flatMap fun f => if (1 : UInt64) = 1 then [15] ++ sub n f.val else sub n f.val ++ [15]) 7 =
          o ++ (e ++ tail st n (k + 1) ++ [7]) := by simp [bpush, tail, S2]
      rw [this]
      exact fin_ok hu Wd H T (by omega) (by omega) o _
    · simp only [k7, ite_false]
      split
      · rename_i r1 e; exact absurd e (word_no k7)
      · exact t212_rej _ _ _ _
  · simp only [q83, ite_false, show ¬ ((0 : UInt64) = 7) by decide]; exact t212_rej _ _ _ _

/-! ### the step -/
/-- `else` parts end with the operand in them (`close`); what follows is a step of the innermost other part -/
def noEls : List Fr → Bool | f :: _ => (match f.k with | .els _ => false | _ => true) | [] => true
theorem close_id {s : St} (h : noEls s.stk = true) : close s.stk s = some s := by
  obtain ⟨env, stk, e, c, l⟩ := s
  rcases stk with _ | ⟨⟨k, _, _, _⟩, _⟩
  · rfl
  · cases k <;> first | rfl | cases h
/-- `t210` in the part around, after a new name -/
theorem let_ok (hu : u.length < 33553000) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk) (hr : topArg s.stk = false) (hcz : s.c = 0) (Wd : World t ss P u)
    {q : Buf} {w : W} (hq : q = u ++ w) (hw : w.length ≤ 10) {env : List (W × Nat)} {h : UInt64} (S : Scope t ss P ds q h (env ++ s.env)) (hh : h.toNat < 33554432) (i : UInt64) :
    Goes t ss P ds u (t210 q r h (if bget u (r + 6) = 0 then 10 else bget u (r + 6)) 0 i) (after s env) i := by
  subst hq
  obtain ⟨q', g', a', b', p', h', ex', cu', i', A, -, -, he⟩ := H.top
  have r6 := A.rd (by omega) 6 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r6
  have ln : (u ++ w).length < 33554000 := by simp; omega
  have E : after s env = ⟨env ++ s.env, s.stk, if s.e = 0 then 1 else s.e, 0, s.l⟩ := by simp [after, hcz]
  rw [E]
  refine goes_lift hw ln (H.app w) (goes_same ln (H.app w) S hh (e' := if s.e = 0 then 1 else s.e) (c' := 0) ?_ (.inl ⟨rfl, rfl⟩) i ?_ ?_)
  · rw [r6]
    by_cases h0 : s.e = 0
    · simp only [(he.zero Wd).2 h0, h0, ite_true]; exact .inr (.inl (.inl ⟨rfl, rfl⟩))
    · have : ¬ ex' = 0 := fun h => h0 ((he.zero Wd).1 h)
      simp only [this, h0, ite_false]; exact he
  · intro f fs _ h; refine ⟨by simp; omega, ?_⟩
    rw [show (env ++ s.env).length - f.n = env.length + (s.env.length - f.n) by simp; omega, ← List.drop_drop, List.drop_left]
  · intro f fs h h2; rw [h] at hr; simp only [topArg] at hr; rw [hr] at h2; cases h2

/-- **a step after an operand** of type `s.c ≠ 0`, at a word that is no operator, in a part that is no `else` -/
theorem t228_ok (ht : Txt t) (hu : u.length < 33553000) (h4 : 4 ≤ u.length) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk) (hw : Wf s) (hc0 : s.c ≠ 0)
    {cu : UInt64} (hc : TyR P s.c cu) {i : UInt64} (hop : isOp (bget t i) = false) (hne : noEls s.stk = true) (o : W) :
    StepOk t ss P ds u o i (oper ss s (bget t i) (t.drop (i + 1).toNat))
      (t228 t u r (bget u r) i (bget t i) cu (bget u (r + 1)) (bget u (r + 2)) (bget u (r + 3)) o) := by
  have L := ht.1
  simp only [oper, hop, Bool.false_eq_true, ite_false, close_id hne, Option.bind_some]
  cases es : s.stk with
  | nil => rw [es] at H; cases H
  | cons f fs =>
  by_cases hb : f.k = .body
  · -- a body does not end at another word
    simp only [hb]
    rw [es] at H
    cases H with
    | part _ _ _ _ _ _ h => exact absurd hb h
    | body A =>
      have r1 := A.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1
      simp only [t228, r1, beq_iff_eq, show ¬ ((1 : UInt64) = 2) by decide, show ¬ ((1 : UInt64) = 3) by decide, show ¬ ((1 : UInt64) = 4) by decide, show ¬ ((1 : UInt64) = 7) by decide,
        show (1 : UInt64) - 1 = 0 by decide, show ((1 : UInt64) < 8) by decide, ite_true, ite_false, ite_self]
      have q4 : ¬ ((if bget t i = 33 then (1 : UInt64) else 0) = 4) := by split <;> decide
      rw [ite_eq_right q4]
      split
      · exact t212_rej _ _ _ _
      · exact t210_sh _ _ _ _ _
  obtain ⟨r', g, a, b, p, h, ex, cu0, i0, A, KK, he, hn, H'⟩ := H.pop es hb
  obtain ⟨q2, g2, a2, b2, p2, h', ex', cu', i2, A', S', hh', he'⟩ := H'.top
  have r0 := A.rd (by omega) 0 (by simp); have r1 := A.rd (by omega) 1 (by simp); have r2 := A.rd (by omega) 2 (by simp); have r3 := A.rd (by omega) 3 (by simp)
  have r4 := A.rd (by omega) 4 (by simp); have r6 := A.rd (by omega) 6 (by simp)
  have s5 := A'.rd (by omega) 5 (by simp); have s6 := A'.rd (by omega) 6 (by simp); have s7 := A'.rd (by omega) 7 (by simp); have r7 := A.rd (by omega) 7 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r0 r1 r2 r3 r4 r6 r7 s5 s6 s7
  have E22 := fun o : W => t222_ok r7 s7 o
  rw [show r + 0 = r by simp] at r0
  have WW := hw.1; rw [es] at WW
  have hu' : u.length < 33554000 := by omega
  have T1 : TyR P 1 10 := .inl (.inl ⟨rfl, rfl⟩)
  have j1 : bget t i ≠ 0 → i.toNat < (i + 1).toNat ∧ (i + 1).toNat ≤ t.length := fun h => by
    obtain ⟨x1, x2, -⟩ := word_at (t := t) (i := i) rfl h L; omega
  have hz : bsize u = UInt64.ofNat u.length := rfl
  have c10 : cu = 10 ↔ s.c = 1 := hc.eq_iff Wd T1
  have pe := ex_one Wd he
  have c47 : cu < 61 ↔ norm s.c = 1 := by rw [norm_eq hc0, ← (hc.pos Wd).2.2, UInt64.lt_iff_toNat_lt]; rfl
  obtain ⟨k, e2, n, l2⟩ := f
  simp only at KK hb hn WW ⊢
  rw [r0, r1, r2, r3]
  simp only [t228, r4, r6, s5, s7, beq_iff_eq]
  have N : ∀ {q n : UInt64}, q = n → n ≠ 0 → q ≠ 0 := fun h1 h2 => by rw [h1]; exact h2
  cases k with
  | body => exact absurd rfl hb
  | els c => rw [es] at hne; cases hne
  | args ps res mk =>
    have := hw.2 hc0; rw [es] at this; cases this
  | letv x mm =>
    obtain ⟨rfl, Nx, Cx, mm2, rfl⟩ := KK
    have b1 : UInt64.ofNat mm = 1 ↔ mm = 1 := by rw [← UInt64.toNat_inj]; simp; omega
    have b2 : UInt64.ofNat mm = 2 ↔ mm = 2 := by rw [← UInt64.toNat_inj]; simp; omega
    simp only [ite_true, b1, b2, t311_ok (by omega) Wd (.inr hc)]
    by_cases hE : mm = 2 ∧ isM ss s.c = true
    · have hk : kd ss s.c ≠ 0 := fun h => by have := kd0.1 h; rw [hE.2] at this; cases this
      simp only [hE.1, hE.2, hk, ite_true, and_self, not_true_eq_false, and_false, ite_false, ite_self, t205_eq]; exact rej_lift (by simp) (by simp; omega) (H'.app _) _ _ _
    have k0 : (if (if mm = 2 then kd ss s.c else 0) = 0 then i + 1 else (0 : UInt64)) = i + 1 := by
      by_cases h1 : mm = 2
      · have : kd ss s.c = 0 := kd0.2 (by simpa using fun h => hE ⟨h1, h⟩)
        simp [this]
      · simp [h1]
    simp only [k0, hE, not_false_eq_true, and_true]
    by_cases q : bget t i = 13
    · obtain ⟨_, _, _, _, _, a0, a1, a2', a3, R1, -, -, -, -, R2, -, -, R3, R4⟩ := hc.trow Wd
      have w8 := R1.rd (by omega) 8 (by simp); have w9 := R1.rd (by omega) 9 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w8 w9
      obtain ⟨m, rr, rfl, im, -⟩ := id Nx
      have al := R2.lt
      simp only [q, ite_true, w8, w9]
      rw [t208_eq L (by omega) ⟨m, _, rfl, im⟩ (s := none) rfl _ _ _ _ _ (by omega) R2 R3, ← splitW_eq]
      refine .inr ⟨by by_cases m1 : mm = 1 <;> simp [bpush, m1], i + 1, ?_, (j1 (N q (by decide))).1, (j1 (N q (by decide))).2, rfl⟩
      rw [hz]
      exact let_ok hu H' WW.1 rfl Wd (env := [(_, s.c)]) (t205_eq _ _ _ _ _) (by simp) (by rw [t205_eq]; exact scope_cons hu' h4 S' Nx Cx hc) (by simp; omega) _
    · simp only [q, ite_false, t205_eq]; exact rej_lift (by simp) (by simp; omega) (H'.app _) _ _ _
  | arm c seen ty =>
    obtain ⟨rfl, Ta, hE, M, hp⟩ := KK
    have x4 : ¬ ((if bget t i = 33 then (12 : UInt64) else if bget t i = 34 then 11 else 0) = 4) := by split <;> (try split) <;> decide
    simp only [show ¬ ((12 : UInt64) = 2) by decide, show ¬ ((12 : UInt64) = 3) by decide, show (12 : UInt64) - 1 = 11 by decide, x4, ite_false, show ¬ (12 : UInt64) < 8 by decide, ite_true]
    have C : p = 0 ∨ t276 p cu = 1 ↔ ¬ (ty ≠ 0 ∧ norm ty ≠ norm s.c) := by
      rw [hp.zero Wd]
      by_cases t0 : ty = 0
      · simp [t0]
      · have := (hp.get t0).same Wd hc; simp [t0, this]
    by_cases q : bget t i = 110
    rotate_left
    · simp only [q, ite_false, ite_true, show ARN = 110 from rfl, ne_eq, not_false_eq_true, true_or]; exact rej0 _
    by_cases hty : ty ≠ 0 ∧ norm ty ≠ norm s.c
    · have : ¬ (p = 0 ∨ t276 p cu = 1) := fun h => (C.1 h) hty
      rw [not_or] at this
      have z0 : t276 p cu = 0 := t276_no this.2
      simp only [q, this.1, z0, hty, ite_false, ite_true, or_true, ne_eq, not_false_eq_true, and_self]; exact rej0 _
    obtain ⟨x1, x2, x3⟩ := word_at q (by decide) L
    simp only [q, ite_true, ite_false, show ARN = 110 from rfl, ne_eq, not_true_eq_false, false_or]
    rw [ite_eq_right (show ¬ (¬ ty = 0 ∧ ¬ norm ty = norm s.c) from hty)]
    rcases C.2 hty with z | z <;> simp only [z, show k1 = 1 from rfl, ite_true, ite_self, show ¬ ((1 : UInt64) = 0) by decide, ite_false]
    all_goals
      simp only [head_drop (t := t) (i := i + 1) (k := 34) (by decide)]
      by_cases k34 : bget t (i + 1) = 34
      · obtain ⟨y1, y2, y3⟩ := word_at k34 (by decide) L
        rw [y3]; simp only [k34, ite_true, List.tail_cons]
        rw [s6]
        exact .inr ⟨rfl, i + 1 + 1, goes_push hu' H' (k := .els _) ⟨rfl, hc⟩ (by simp) he' (by simp [isArg]) _ _, by omega, by omega, rfl⟩
      · simp only [k34, ite_false]
        have T := t318_ok ht hu' Wd H' WW.1 Ta hE M (ty := s.c) (.inr hc) (fun h => absurd h hc0) (i0 := i) (i := i + 1) (by omega) (by omega)
          (f := (t.drop (i + 1).toNat).length + 1) (by simp) o
        simp only [hc0, ite_false] at T
        exact T
  | letp x y =>
    obtain ⟨rfl, ⟨Nx, Cx⟩, Ny, Cy⟩ := KK
    simp only [show ¬ ((3 : UInt64) = 2) by decide, ite_false, ite_true]
    by_cases q : bget t i = 13
    · simp only [q, ite_true]
      refine .inr ⟨by simp [bpush], i + 1, ?_, (j1 (N q (by decide))).1, (j1 (N q (by decide))).2, rfl⟩
      rw [hz]
      have S1 := scope_cons hu' h4 S' Nx Cx T1
      have S2 := scope_cons (by simp; omega) (by simp) S1 Ny Cy T1
      have z4 : UInt64.ofNat (u ++ [h', a, 0, 10]).length = UInt64.ofNat u.length + 4 := by
        apply UInt64.toNat_inj.1; rw [toU] <;> simp <;> omega
      rw [z4] at S2
      exact let_ok hu H' WW.1 rfl Wd (env := [(y, 1), (x, 1)]) (w := [h', a, 0, 10] ++ [UInt64.ofNat u.length, b, 0, 10]) (by simp [t205_eq]) (by simp) (by simpa [t205_eq] using S2)
        (by rw [← z4]; simp; omega) _
    · simp only [q, ite_false, t205_eq, List.append_assoc]; exact rej_lift (by simp) (by simp; omega) (H'.app _) _ _ _
  | cond =>
    have gs := fun (c' : Nat) (cw : UInt64) (h : ExR P c' cw) => goes_same hu' H S' hh' (e' := s.c) (c' := c') (.inr hc) h (i + 1) (by
      intro f fs' h _; rw [es] at h; injection h with h _; subst h; simp only [back]; rw [List.length_drop]
      refine ⟨by omega, ?_⟩
      rw [show s.env.length - (s.env.length - n) - n = 0 by omega, List.drop_zero]) (by
      intro f fs' h h2; rw [es] at h; injection h with h _; subst h; cases h2)
    have IQ := kd_q Wd (.inr hc)
    have IB := t322_ok L (by omega) Wd (.inr hc)
    simp only [KR] at KK; subst KK
    simp only [show ¬ ((4 : UInt64) = 2) by decide, show ¬ ((4 : UInt64) = 3) by decide, show (4 : UInt64) - 1 = 3 by decide, ite_false, ite_true, t323, IB, t311_ok (by omega) Wd (.inr hc), IQ, beq_iff_eq]
    by_cases q33 : bget t i = 33
    · simp only [q33, ite_true, show ¬ ((33 : UInt64) = 23 ∨ (33 : UInt64) = 20 ∨ (33 : UInt64) = 60) by decide, show ¬ ((33 : UInt64) = TST) by decide, ite_false]
      refine .inr ⟨rfl, i + 1, ?_, (j1 (N q33 (by decide))).1, (j1 (N q33 (by decide))).2, rfl⟩
      rw [s6]; exact goes_push hu' H' (k := .thn) rfl (by simp) he' (by simp [isArg]) _ _
    have x4 : ¬ ((if bget t i = 34 then (3 : UInt64) else 0) = 4) := by split <;> decide
    simp only [q33, ite_false, x4]
    by_cases q114 : bget t i = 114
    · have o1 : ∀ o : W, t314 1 (t26 o 23) = o ++ [23, 5, 1, 0, 0, 0, 0, 0, 0, 0] := fun o => by
        rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, t314_ok (by decide)]; simp [bpush, LexSpec.le8]; decide
      simp only [q114, show TST = 114 from rfl, ite_true, o1]
      by_cases hB : isB ss s.c = true
      · simp only [hB, ite_true]
        refine .inr ⟨rfl, i + 1, ?_, (j1 (N q114 (by decide))).1, (j1 (N q114 (by decide))).2, rfl⟩
        have gc := gs s.c cu (.inr hc)
        rw [← es]; exact gc
      · simp only [hB, Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact t210_sh _ _ _ _ _
    simp only [q114, show ¬ (bget t i = TST) from q114, ite_false]
    have gc := gs 0 0 (.inl ⟨rfl, rfl⟩)
    have hq : ∀ k : UInt64, k ≠ 0 → bget t i = k → StepOk t ss P ds u o i (some ([bget t i], { s with stk := ⟨.cond, e2, n, l2⟩ :: fs, c := 0, e := s.c, env := s.env.drop (s.env.length - n) }, t.drop (i + 1).toNat)) (t210 u r h' cu 0 (i + 1), t26 o (bget t i)) := fun k k0 q => by
      refine .inr ⟨rfl, i + 1, ?_, (j1 (N q k0)).1, (j1 (N q k0)).2, rfl⟩
      rw [← es]; exact gc
    have ck : (if cu = 10 then k1 else if cu = 47 then k1 else if cu = 60 then k1 else if bget t i = 23 then (if isQ ss s.c = true then 1 else 0) else 0) = 1 ↔ (s.c = 1 ∨ s.c = 4 ∨ s.c = 5 ∨ (bget t i = 23 ∧ isQ ss s.c = true)) := by
      by_cases a : cu = 10
      · simp [a, c10.1 a, k1]
      · have : ¬ s.c = 1 := fun h => a (c10.2 h)
        by_cases d : cu = 47
        · simp [d, (hc.n4 Wd).1 d, k1]
        · have : ¬ s.c = 4 := fun h => d ((hc.n4 Wd).2 h)
          by_cases d5 : cu = 60
          · simp [d5, (hc.n5 Wd).1 d5, k1]
          have : ¬ s.c = 5 := fun h => d5 ((hc.n5 Wd).2 h)
          by_cases b : bget t i = 23 <;> by_cases c : isQ ss s.c = true <;> simp [a, d, d5, *]
    simp only [ck]
    by_cases q : bget t i = 23 ∨ bget t i = 20 ∨ bget t i = 60
    · simp only [q, ite_true]
      by_cases hk : s.c = 1 ∨ s.c = 4 ∨ s.c = 5 ∨ (bget t i = 23 ∧ isQ ss s.c = true)
      · simp only [hk, ite_true]
        have : (if bget t i = 23 then i + 1 else if bget t i = 20 then i + 1 else if bget t i = 60 then i + 1 else 0) = i + 1 := by
          rcases q with q | q | q <;> simp [q]
        rw [this]
        rcases q with q | q | q
        · exact hq _ (by decide) q
        · exact hq _ (by decide) q
        · exact hq _ (by decide) q
      · simp only [hk, ite_false]; exact t210_sh _ _ _ _ _
    · simp only [q, ite_false]
      simp only [not_or] at q
      simp only [q.1, q.2.1, q.2.2, ite_false, ite_self]; exact t210_sh _ _ _ _ _
  | thn =>
    simp only [KR] at KK; subst KK
    simp only [show ¬ ((5 : UInt64) = 2) by decide, show ¬ ((5 : UInt64) = 3) by decide, show (5 : UInt64) - 1 = 4 by decide, ite_false, ite_true, show (5 : UInt64) < 8 by decide]
    by_cases q34 : bget t i = 34
    · simp only [q34, ite_true, show ¬ ((34 : UInt64) = 33) by decide, ite_false, show ¬ ((5 : UInt64) = 4) by decide]
      refine .inr ⟨rfl, i + 1, ?_, (j1 (N q34 (by decide))).1, (j1 (N q34 (by decide))).2, rfl⟩
      rw [s6]; exact goes_push hu' H' (k := .els _) ⟨rfl, hc⟩ (by simp) he' (by simp [isArg]) _ _
    have x4 : ¬ ((if bget t i = 33 then (5 : UInt64) else 0) = 4) := by split <;> decide
    simp only [q34, ite_false, x4, show ¬ ((5 : UInt64) = 4) by decide, show ¬ ((5 : UInt64) = 7) by decide]
    split
    · exact t212_rej _ _ _ _
    · exact t210_sh _ _ _ _ _
  | par =>
    have gs := goes_same hu' H S' hh' (e' := 1) (c' := 0) (.inr T1) (.inl ⟨rfl, rfl⟩) (i + 1) (by
      intro f fs' h _; rw [es] at h; injection h with h _; subst h; simp only [back]; rw [List.length_drop]
      refine ⟨by omega, ?_⟩
      rw [show s.env.length - (s.env.length - n) - n = 0 by omega, List.drop_zero]) (by
      intro f fs' h h2; rw [es] at h; injection h with h _; subst h; cases h2)
    simp only [KR] at KK; subst KK
    have x4 : ¬ ((if bget t i = 33 then (7 : UInt64) else if bget t i = 34 then 6 else 0) = 4) := by split <;> (try split) <;> decide
    simp only [show ¬ ((7 : UInt64) = 2) by decide, show ¬ ((7 : UInt64) = 3) by decide, show ¬ ((7 : UInt64) = 4) by decide, show (7 : UInt64) - 1 = 6 by decide, x4, ite_false, ite_true,
      show (7 : UInt64) < 8 by decide]
    by_cases q7 : bget t i = 7
    · simp only [q7, ite_true, E22]
      rw [show ∀ e : W, t26 o 7 ++ e = o ++ ([7] ++ e) by simp [bpush]]
      exact fin_ok hu' Wd H' hc (j1 (N q7 (by decide))).1 (j1 (N q7 (by decide))).2 o _
    simp only [q7, ite_false]
    by_cases q15 : bget t i = 15
    · simp only [q15, ite_true, true_and, c47, pe]
      by_cases c1 : norm s.c = 1
      · by_cases c2 : s.e < 2
        · simp only [c1, c2, and_self, ite_true]
          refine .inr ⟨rfl, i + 1, ?_, (j1 (N q15 (by decide))).1, (j1 (N q15 (by decide))).2, rfl⟩
          rw [← es]; exact gs
        · simp only [c1, c2, and_false, ite_false, ite_true]; exact t210_sh _ _ _ _ _
      · simp only [c1, false_and, ite_false]; exact t210_sh _ _ _ _ _
    · simp only [q15, false_and, ite_false]; exact t210_sh _ _ _ _ _
  | anon c k =>
    obtain ⟨rfl, rfl, C⟩ := KK
    have x4 : ¬ ((if bget t i = 33 then (9 : UInt64) else if bget t i = 34 then 8 else 0) = 4) := by split <;> (try split) <;> decide
    simp only [show ¬ ((9 : UInt64) = 2) by decide, show ¬ ((9 : UInt64) = 3) by decide, show (9 : UInt64) - 1 = 8 by decide, x4, ite_false, show ¬ (9 : UInt64) < 8 by decide]
    rw [E22]; exact t226_anon (p := 0) ht hu' Wd H' C o _
  | recd c k =>
    obtain ⟨rfl, rfl, C⟩ := KK
    have x4 : ¬ ((if bget t i = 33 then (10 : UInt64) else if bget t i = 34 then 9 else 0) = 4) := by split <;> (try split) <;> decide
    simp only [show ¬ ((10 : UInt64) = 2) by decide, show ¬ ((10 : UInt64) = 3) by decide, show (10 : UInt64) - 1 = 9 by decide, x4, ite_false, show ¬ (10 : UInt64) < 8 by decide]
    rw [E22]; exact t226_recd ht hu' Wd H' C o _
  | wth c k n =>
    obtain ⟨rfl, hnn, C⟩ := KK
    have x4 : ¬ ((if bget t i = 33 then (11 : UInt64) else if bget t i = 34 then 10 else 0) = 4) := by split <;> (try split) <;> decide
    simp only [show ¬ ((11 : UInt64) = 2) by decide, show ¬ ((11 : UInt64) = 3) by decide, show (11 : UInt64) - 1 = 10 by decide, x4, ite_false, show ¬ (11 : UInt64) < 8 by decide]
    rw [E22]; exact t226_wth ht hu' Wd H' C hnn o _
end TypSound

/- Nano/Lexer/TypPar: `(`, `⟨`, `{` and `{ p with` where an operand must come (`t217`). -/
import Nano.Lexer.TypNam
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem Rows.take {α} {R : α → UInt64 → UInt64 → Prop} (hu : u.length < 33554432) : ∀ {l : List α} {a b : UInt64} (k : Nat), Rows R u a b l → k ≤ l.length →
    ∀ v : UInt64, v.toNat = a.toNat + 2 * k → Rows R u a v (l.take k)
  | l, a, b, 0, _, _, v, hv => by
    have : v = a := UInt64.toNat_inj.1 (by omega)
    subst this; rw [List.take_zero]; exact .nil
  | [], _, _, _ + 1, _, h, _, _ => by simp at h
  | g :: l, a, b, k + 1, H, hk, v, hv => by
    cases H with | cons h1 h2 h3 =>
    have := h1.lt; simp only [List.length_cons, List.length_nil] at this
    exact .cons h1 h2 (Rows.take hu k h3 (by simpa using hk) v (by rw [toU (by simp; omega)]; simp; omega))
/-- the code and its row; the fields of a structure -/
theorem TyR.struct (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hc : 6 ≤ c) (hM : isM ss c = false) : ∃ s, row ss c = some s ∧ flds ss c = s.flds := by
  rcases h with h | ⟨_, h⟩
  · have := h.lt; omega
  · have : c - 6 < P.length := (List.getElem?_eq_some_iff.1 h).1
    rw [Wd.len] at this
    have e : ss[c - 6]? = some ss[c - 6] := List.getElem?_eq_getElem this
    have r : row ss c = some ss[c - 6] := by simp [row, show ¬ c < 6 by omega, e]
    exact ⟨_, r, by simp [flds, r, show (ss[c - 6]).ctrs = [] by simpa [isM, r] using hM]⟩
theorem keep_eq {s : S} (p : W) (i j : Nat) (l : List Fld) (h : (s.flds.drop i).take (j - i) = l) :
    (l.flatMap fun f => if (0 : UInt64) = 1 then [15] ++ sub p f.val else sub p f.val ++ [15]) = keep s p i j := by
  simp [keep, h]
theorem ex_small (Wd : World t ss P u) {e ex} (h : ExR P e ex) : ex < 61 ↔ e < 6 := by
  rw [UInt64.lt_iff_toNat_lt]
  rcases h with ⟨rfl, rfl⟩ | h
  · decide
  · exact (h.pos Wd).2.2

theorem ex_one (Wd : World t ss P u) {e ex} (h : ExR P e ex) : ex < 11 ↔ e < 2 := by
  rw [UInt64.lt_iff_toNat_lt]
  rcases h with ⟨rfl, rfl⟩ | h
  · decide
  · have a := h.pos Wd; have b := h.eq_iff Wd (.inl (.inl ⟨rfl, rfl⟩))
    rw [← UInt64.toNat_inj] at b
    simp only [UInt64.reduceToNat] at b ⊢; omega

/-- `t217`; the text does not end after the `(` -/
theorem t217_ok (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {i w : UInt64} (hw : ExR P (want s) w) (h6 : bget t i = 6) (hend : i.toNat + 1 < t.length) (o : W) :
    StepOk t ss P ds u o i (opnd ss ds s (t.drop i.toNat)) (t217 t u r i w o) := by
  have L := ht.1
  obtain ⟨q, g, a, b, p, h, ex, cu, i0, A, S, hh, he, g8, W1, W2⟩ := H.look hu
  have r5 := A.rd (by omega) 5 (by simp); have r7 := A.rd (by omega) 7 (by simp)
  have r1 := A.rd (by omega) 1 (by simp); have r4 := A.rd (by omega) 4 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r4 r5 r7
  have T10 : ∀ {n x}, TyR P n x → (n ≠ 4 ∧ n ≠ 5 → (bget u (x + 6) < 24 ↔ norm n = 1 ∨ isE ss n = true)) ∧ (x = 47 ↔ n = 4) ∧ (x = 60 ↔ n = 5) := fun h => ⟨(word_ok2 (by omega) Wd h).2, h.n4 Wd, h.n5 Wd⟩
  obtain ⟨i1, i2, i3⟩ := word_at h6 (by decide) L
  have j2 : (i + 2).toNat = i.toNat + 2 := add2 (by omega)
  have j2' : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have d1 : t.drop (i + 1).toNat = bget t (i + 1) :: t.drop (i + 2).toNat := by
    rw [drop_cons' (by omega), ← BufL.bget_eq_getD, i2, j2]
  have O : opnd ss ds s (t.drop i.toNat) =
      if (bget t (i + 1) = LA ∨ bget t (i + 1) = LB ∨ bget t (i + 1) = LW) ∧ isM ss (want s) = true then none
      else if bget t (i + 1) = LA then (row ss (want s)).bind fun t' => (t'.flds.head?).map fun f =>
        (([6] : W) ++ opn f.ty (wrap ss s.l f.ty), push s (.anon (want s) 0) f.ty (inl ss s.l f.ty), t.drop (i + 2).toNat)
      else if bget t (i + 1) = LB then (fldEq ss (want s) (t.drop (i + 2).toNat)).bind fun (k, f, r2) =>
        if k ≠ 0 then none else some ([6] ++ opn f.ty (wrap ss s.l f.ty), push s (.recd (want s) 0) f.ty (inl ss s.l f.ty), r2)
      else if bget t (i + 1) = LW then (name (t.drop (i + 2).toNat)).bind fun (p, r2) => (local? ss s.env p).bind fun (c, _) =>
        if want s ≠ c then none else
        (row ss c).bind fun t' => (fldEq ss c r2).map fun (k, f, r3) => (([6] : W) ++ keep t' p 0 k ++ opn f.ty (wrap ss s.l f.ty), push s (.wth c k p) f.ty (inl ss s.l f.ty), r3)
      else some (opn (want s) (inFld s && wrap ss s.l (want s)) ++ [6], push s .par (want s) (if inFld s && wrap ss s.l (want s) then 2 else s.l), t.drop (i + 1).toNat) := by
    rw [i3]; simp only [opnd, splitTok, show ¬ ((6 : UInt64) = 5) by decide, show ¬ ((6 : UInt64) = 14) by decide, ite_false, Option.bind_some]
    simp only [show ¬ (([6] : W) = [2]) by decide, show ¬ (([6] : W) = [32]) by decide, show ¬ (([6] : W) = [ARM]) by decide, show ¬ (([6] : W) = [PRP]) by decide, ite_false, ite_true, d1, inl]
  rw [O]
  simp only [t217, r1, r4, r5, r7, beq_iff_eq]
  have C : ((if bget t (i + 1) < 100 then k1 else if bget t (i + 1) = 115 then 1 else if 128 < bget t (i + 1) then 1 else 0) = 1) = (bget t (i + 1) < 100 ∨ bget t (i + 1) = 115 ∨ 128 < bget t (i + 1)) := by
    by_cases x : bget t (i + 1) < 100 <;> by_cases y : bget t (i + 1) = 115 <;> by_cases z : 128 < bget t (i + 1) <;> simp [x, y, z, k1]
  simp only [C]
  by_cases h82 : bget t (i + 1) < 100 ∨ bget t (i + 1) = 115 ∨ 128 < bget t (i + 1)
  · have n1 : ∀ k : UInt64, 100 ≤ k → k ≠ 115 → k ≤ 128 → bget t (i + 1) ≠ k := fun k hk h5 h8 e => by
      rw [e] at h82; exact h82.elim (fun h => absurd h (UInt64.not_lt.2 hk)) (fun h => h.elim h5 (fun h => absurd h (UInt64.not_lt.2 h8)))
    simp only [h82, ite_true, LA, LB, LW, n1 102 (by decide) (by decide) (by decide), n1 100 (by decide) (by decide) (by decide), n1 104 (by decide) (by decide) (by decide), or_self, false_and, ite_false]
    have B : (if g = 8 then if p = 0 then 0 else t257 u r w else 0) = if (inFld s && wrap ss s.l (want s)) = true then (1 : UInt64) else 0 := by
      cases e : inFld s with
      | false =>
        have : ¬ (g = 8 ∧ p ≠ 0) := fun h => by rw [W2.1 h] at e; cases e
        by_cases e8 : g = 8 <;> by_cases e1 : p = 0 <;> simp_all
      | true =>
        obtain ⟨e8, e1⟩ := W2.2 e
        simp only [e8, e1, ite_true, ite_false, Bool.true_and]
        exact t257_ok r7 (T10 (hw.get (H.want0 hu Wd e)))
    have Bl : (if (if (inFld s && wrap ss s.l (want s)) = true then (1 : UInt64) else 0) = 1 then 2 else lb s.l) =
        lb (if inFld s && wrap ss s.l (want s) then 2 else s.l) := by
      cases inFld s && wrap ss s.l (want s)
      · simp
      · rfl
    simp only [B, Bl, t219_ok Wd hw]
    exact .inr ⟨by simp [bpush], i + 1, goes_push hu H (k := .par) rfl (by simp) hw (by simp [isArg]) _ _, by omega, by omega, rfl⟩
  simp only [h82, ite_false]
  by_cases hs : w < 61
  · simp only [hs, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false]; exact step_rej (rej0 _)
  have w2 : 6 ≤ want s := by have := (not_congr (ex_small Wd hw)).1 hs; omega
  have Tw : TyR P (want s) w := hw.get (by omega)
  simp only [hs, ite_false, t311_ok (by omega) Wd (.inr Tw)]
  cases hM : isM ss (want s) with
  | true =>
    have hk : kd ss (want s) ≠ 0 := fun h => by rw [kd0.1 h] at hM; cases hM
    simp only [hk, ite_false]; exact step_rej (rej0 _)
  | false =>
  simp only [kd0.2 hM, ite_true, Bool.false_eq_true, and_false, ite_false]
  obtain ⟨st, S1, S2⟩ := Tw.struct Wd w2 hM
  obtain ⟨q', x', k', a', b', a0, a1, a2, a3, R1, ha, R2, -⟩ := Tw.trow Wd
  have w4 := R1.rd (by omega) 4 (by simp); have w5 := R1.rd (by omega) 5 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w4 w5
  have a0' : a' ≠ 0 := fun e => by rw [e] at ha; simp at ha
  have empty : ∀ (z : UInt64) (o : W), t214 16777216 t u a' a' z 0 o = o := fun z o => by simp [t214]
  simp only [w4, w5]
  by_cases k84 : bget t (i + 1) = 102
  · -- ⟨
    by_cases em : flds ss (want s) = []
    · have ab : a' = b' := by rw [em] at R2; cases R2; rfl
      have hd : st.flds.head? = none := by rw [← S2, em]; rfl
      simp only [k84, LA, ite_true, S1, Option.bind_some, hd, Option.map_none, ab]; exact t209_rej _ _ _ _ _ _ _ _
    have hf0 : 0 < (flds ss (want s)).length := List.length_pos_iff.2 em
    have f0 : (flds ss (want s))[0]? = some (flds ss (want s))[0] := List.getElem?_eq_getElem hf0
    have ab : ¬ a' = b' := by
      intro e; have := R2.lt (by omega); rw [e] at this; omega
    obtain ⟨x, v, g1, g2, g3⟩ := R2.at (by omega) f0 a' (by omega)
    have v1 := g1.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
    simp only [k84, LA, ite_true, beq_self_eq_true, S1, Option.bind_some, beq_iff_eq, a0', ab, ite_false, show ¬ ((102 : UInt64) = 104) by decide,
      show ¬ ((102 : UInt64) = 103) by decide, show ¬ ((102 : UInt64) = 101) by decide, show ¬ ((104 : UInt64) < 102) by decide, v1, empty]
    have : st.flds.head? = some (flds ss (want s))[0] := by rw [← S2, List.head?_eq_getElem?, f0]
    rw [this]
    rw [t257_ok r7 (T10 g2.2.2.1), lb_add, t219_ok Wd (.inr g2.2.2.1)]
    refine .inr ⟨by simp [bpush], i + 2, ?_, by omega, by omega, rfl⟩
    exact goes_push hu H (k := .anon _ 0) ⟨rfl, rfl, Tw, hM, q', x', k', w, a', b', _, x, v, At.left (b := [a0, a1, a2, a3]) R1, f0, by omega, g1, g2.2.2.1, g3⟩
      (by simp) (.inr g2.2.2.1) (by simp [isArg]) _ _
  by_cases k82 : bget t (i + 1) = 100
  · -- {
    have F := t213_ok ht (by omega) Wd (i := i + 2) Tw hM
    simp only [k82, LA, LB, ite_true, beq_self_eq_true, beq_iff_eq, show ¬ ((100 : UInt64) = 102) by decide, ite_false, show ¬ ((100 : UInt64) = 104) by decide,
      show ¬ ((100 : UInt64) = 103) by decide, show ¬ ((100 : UInt64) = 101) by decide, show ¬ ((104 : UInt64) < 100) by decide]
    generalize t213 t u w (i + 2) = v at F ⊢
    cases e : fldEq ss (want s) (t.drop (i + 2).toNat) with
    | none => rw [e] at F; simp only at F; subst F; simp only [ite_true]; exact step_rej (t209_rej _ _ _ _ _ _ _ _)
    | some kf =>
      obtain ⟨k, f, r2⟩ := kf
      rw [e] at F; simp only at F; obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := F
      rw [w4] at F3
      simp only [F2, ite_false, Option.bind_some]
      by_cases k0 : k = 0
      · subst k0
        have : v = a' := UInt64.toNat_inj.1 (by omega)
        subst this
        obtain ⟨-, -, _, _, _, _, _, _, f', x, y, -, G1, -, G2, G3, -⟩ := id F4
        rw [F1] at G1; injection G1 with G1; subst G1
        have v1 := G2.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
        simp only [ite_true, ne_eq, not_true_eq_false, ite_false, v1, empty]
        rw [t257_ok r7 (T10 G3), lb_add, t219_ok Wd (.inr G3)]
        refine .inr ⟨by simp [bpush], _, ?_, by omega, F6, F5⟩
        exact goes_push hu H (k := .recd _ 0) ⟨rfl, rfl, F4⟩ (by simp) (.inr G3) (by simp [isArg]) _ _
      · have : v ≠ a' := fun h => k0 (by rw [h] at F3; omega)
        simp only [this, ite_false, ite_true, ne_eq, k0, not_false_eq_true]; exact t209_rej _ _ _ _ _ _ _ _
  by_cases k86 : bget t (i + 1) = 104
  · -- { p with
    have j3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
    simp only [k86, LA, LB, LW, ite_true, beq_self_eq_true, beq_iff_eq, show ¬ ((104 : UInt64) = 102) by decide, ite_false, show ¬ ((104 : UInt64) = 100) by decide]
    by_cases h14 : bget t (i + 2) = 14
    · rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, h1, h2, h3, m, hn, hsl, hm⟩
      · have : t213 t u w 0 = 0 := by simp [t213, ht.zero]
        simp only [h0, this, ite_true]; exact step_rej (t209_rej _ _ _ _ _ _ _ _)
      · rw [j3] at hm h3
        have F := t213_ok ht (by omega) Wd (i := t0 t (i + 2)) Tw hM
        have T := t216_ok L (by omega) Wd (i := i + 3) (by omega) hm S hh
        simp only [hn, Option.bind_some, h14, ite_true]
        generalize t213 t u w (t0 t (i + 2)) = v at F ⊢
        by_cases v0 : v = 0
        · simp only [v0, ite_true]; exact step_rej (t209_rej _ _ _ _ _ _ _ _)
        simp only [v0, ite_false]
        cases el : local? ss s.env (14 :: m) with
        | none =>
          rw [el] at T; simp only at T
          have wp := (Tw.pos Wd).2.1
          have lp := R1.lt; simp only [List.length_cons, List.length_nil] at lp
          have w1 : (w + 1).toNat = w.toNat + 1 := by rw [toU (by simp; omega)]; rfl
          have : t216 t u h (i + 3) ≠ w + 1 := by
            intro e; rcases T with ⟨T, -⟩ | ⟨T, -⟩ <;> rw [T] at e <;> rw [← e] at w1 <;> simp at w1 <;> omega
          simp only [this, ite_false, ite_true, Option.bind_none]; exact t209_rej _ _ _ _ _ _ _ _
        | some cn =>
          obtain ⟨c, cn⟩ := cn
          rw [el] at T; obtain ⟨pt, T1, T2⟩ := T
          simp only [T2, Option.bind_some, UInt64.add_left_inj]
          have E := T1.eq_iff Wd Tw
          by_cases ew : want s = c
          · have pw := E.2 ew.symm
            subst pw
            simp only [ite_true, ew, ne_eq, not_true_eq_false, ite_false]
            rw [ew] at S1 S2 F R2 Tw
            simp only [S1, Option.bind_some]
            cases e : fldEq ss c (t.drop (t0 t (i + 2)).toNat) with
            | none => rw [e] at F; exact absurd F v0
            | some kf =>
              obtain ⟨k, f, r2⟩ := kf
              rw [e] at F; simp only at F; obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := F
              rw [w4] at F3
              obtain ⟨-, -, _, _, _, _, _, _, f', x, y, -, G1, -, G2, G3, -⟩ := id F4
              rw [F1] at G1; injection G1 with G1; subst G1
              have v1 := G2.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
              have kl : k < (flds ss c).length := (List.getElem?_eq_some_iff.1 F1).1
              have RT := R2.take (by omega) k (by omega) v F3
              have fl := flds_len (by omega) R2
              simp only [v1, Option.map_some]
              rw [t214_eq ht (by omega) Wd ⟨m, _, rfl, hm⟩ 0 _ _ _ _ _ (by rw [List.length_take]; omega) RT,
                keep_eq (s := st) (14 :: m) 0 k _ (by rw [← S2]; simp)]
              rw [t257_ok r7 (T10 G3), lb_add, t219_ok Wd (.inr G3)]
              refine .inr ⟨by simp [bpush], _, ?_, by omega, F6, F5⟩
              exact goes_push hu H (k := .wth _ k _) ⟨rfl, ⟨m, _, rfl, hm⟩, F4⟩ (by simp) (.inr G3) (by simp [isArg]) _ _
          · have : pt ≠ w := fun h => ew (E.1 h).symm
            simp only [this, ite_false, ite_true, ne_eq, ew, not_false_eq_true]; exact t209_rej _ _ _ _ _ _ _ _
    · simp only [h14, ite_false, ite_self, ite_true]; exact step_rej (t209_rej _ _ _ _ _ _ _ _)
  · -- another word above 100: the code rejects
    apply step_rej
    simp only [beq_iff_eq, k84, k82, k86, ite_false]
    have : (if t213 t u w (i + 2) = 0 then (1 : Nat) else if t213 t u w (i + 2) = a' then (if bget t (i + 1) = 103 then 1 else if bget t (i + 1) = 101 then 1 else if 104 < bget t (i + 1) then 1 else 0) else 1) = 1 := by
      split
      · rfl
      · split
        · split
          · rfl
          · split
            · rfl
            · rename_i n85 n83
              have : 104 < bget t (i + 1) := by
                generalize bget t (i + 1) = k at *
                rw [UInt64.lt_iff_toNat_lt] at *
                have t1 : ∀ n : UInt64, k ≠ n → k.toNat ≠ n.toNat := fun n h e => h (UInt64.toNat_inj.1 e)
                have := t1 _ k84; have := t1 _ k82; have := t1 _ k86; have := t1 _ n85; have := t1 _ n83
                simp at *; omega
              rw [ite_eq_left this]
        · rfl
    rw [ite_eq_left (t := (0 : UInt64)) this]; exact t209_rej _ _ _ _ _ _ _ _
end TypSound

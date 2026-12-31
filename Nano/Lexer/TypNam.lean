/- Nano/Lexer/TypNam: a name where an operand must come (`t220`): a variable or field, a def, `P.mk`. -/
import Nano.Lexer.TypOpnd
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem t220_ok (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {i j : UInt64} {m : W} (hij : i.toNat < j.toNat) (hj : j.toNat ≤ t.length) (hi1 : (i + 1).toNat = i.toNat + 1)
    (hs : slice t i.toNat j.toNat = 14 :: m) (hm : identTok (t.drop (i + 1).toNat) = some (m, t.drop j.toNat)) {w : UInt64} (hw : ExR P (want s) w) (o : W)
    {z : UInt64} (hz : z = if (inFld s && (want s == 4 || want s == 5 || s.l == 1)) = true then 1 else 0) :
    StepOk t ss P ds u o i (nameR ss ds s m (t.drop j.toNat)) (t220 t u r i j w (if inArgs s = true then 1 else 0) z o) := by
  have L := ht.1
  have hwR := hw
  obtain ⟨q, g, a, b, p, h, ex, cu, i0, A, S, hh, he, g8, W1, W2⟩ := H.look hu
  have r5 := A.rd (by omega) 5 (by simp); have r7 := A.rd (by omega) 7 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r5 r7
  have cp : ∀ o, t6 16777216 t i j o = o ++ 14 :: m := fun o => by rw [copy_ok ht (by omega) hj, hs]
  have T := t216_ok L (by omega) Wd (i := i + 1) (by omega) hm S hh
  have TC := t312_ok ht (by omega) Wd S hh hw (i := i + 1) (by omega) hm
  simp only [t220, r5, r7]
  generalize t312 t u h w (i + 1) = ek at TC ⊢
  obtain ⟨ce, ck⟩ := ek
  have T10 : ∀ {n x}, TyR P n x → (x < 61 ↔ norm n = 1) := fun h => by rw [norm_eq (h.pos Wd).1, ← (h.pos Wd).2.2, UInt64.lt_iff_toNat_lt]; rfl
  have Z : ∀ {n x}, TyR P n x → (if x < 61 then z else 0) = if (inFld s && (want s == 4 || want s == 5 || s.l == 1) && norm n == 1) = true then (1 : UInt64) else 0 := by
    intro n x h
    by_cases e : norm n = 1 <;> simp [T10 h, e, hz]
  cases el : local? ss s.env (14 :: m) with
  | some cn =>
    obtain ⟨c, cn⟩ := cn
    rw [el] at T; obtain ⟨pt, T1, T2⟩ := T
    simp only [nameR, el]
    obtain ⟨q', x', k', a', b', a0, a1, a2, a3, R1, -, -, -, R2, -, -, R3, R4, R5⟩ := T1.trow Wd
    have lp := R1.lt; simp only [List.length_cons, List.length_nil] at lp
    have p10 := (T1.pos Wd).2.1
    have e1 : (pt + 1).toNat = pt.toNat + 1 := by rw [toU (by simp; omega)]; rfl
    have n0 : pt + 1 ≠ 0 := fun e => by rw [e] at e1; simp at e1
    have n1 : pt + 1 ≠ 1 := fun e => by rw [e] at e1; simp at e1; omega
    have w7 := R1.rd (by omega) 7 (by simp); have w8 := R1.rd (by omega) 8 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w7 w8
    have c6 : pt + 1 + 6 = pt + 7 := by rw [UInt64.add_assoc]; rfl
    have c7 : pt + 1 + 7 = pt + 8 := by rw [UInt64.add_assoc]; rfl
    have c1 : pt + 1 - 1 = pt := by simp
    have e11 : pt + 1 < 62 ↔ pt < 61 := by rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, e1]; show pt.toNat + 1 < 62 ↔ pt.toNat < 61; omega
    simp only [T2, beq_iff_eq, e11, n0, n1, ite_false, show ¬ ((0 : UInt64) = 1) by decide, c6, c7, c1, w7, w8]
    -- the canonical name
    rcases e : pieces m with _ | ⟨n0, ps⟩
    · exact absurd e (pieces_ne m)
    have SC := scope_ok L (by omega) (i := i + 1) (by omega) hm e S hh
    simp only [local?, List.tail_cons, e, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at el
    obtain ⟨c0, el, c1, w, ep, rfl, rfl⟩ := el
    rw [el] at SC; simp only at SC; obtain ⟨-, q2, x2, pt2, -, S2, S3, -⟩ := SC
    have l3 := S2.rd (by omega) 3 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at l3
    obtain ⟨P1, P2, P3⟩ := t263_ok L 16777216 (i + 1) m _ n0 ps (by omega) (by omega) hm e
    have nd : n0.dropLast = 14 :: slice t (i + 1).toNat (t263 16777216 t (i + 1)).toNat := by rw [P3]; exact List.dropLast_concat (l₁ := 14 :: _)
    have b256 : ∀ k ∈ t, k ≠ 256 := fun k hk e => by have := ht.2.1 k hk; rw [e] at this; exact absurd this (by decide)
    have L' := P1.2.1
    have hw : ∀ o, t265 16777216 t u (bget u (t202 16777216 t u (i + 1) h + 3)) (t263 16777216 t (i + 1)) (t6 16777216 t i (t263 16777216 t (i + 1)) o) =
        o ++ (n0.dropLast ++ w).dropLast := fun o => by
      obtain ⟨G1, G2, G3⟩ := t265_ok L b256 (by omega) Wd 16777216 c0 pt2 _ ps c1 w (t6 16777216 t i (t263 16777216 t (i + 1)) o) (by omega) S3 P1 ep
      have w0 : w ≠ [] := by intro h; rw [h] at G2; simp at G2
      rw [l3, G1, copy_ok ht (by omega) (by omega), List.dropLast_append_of_ne_nil w0, nd]
      have : slice t i.toNat (t263 16777216 t (i + 1)).toNat = 14 :: slice t (i + 1).toNat (t263 16777216 t (i + 1)).toNat := by
        have hd : (slice t i.toNat j.toNat).head? = some 14 := by rw [hs]; rfl
        have : t.drop i.toNat = 14 :: t.drop (i.toNat + 1) := by
          have hl : i.toNat < t.length := by omega
          unfold slice at hd; rw [drop_cons' hl, show j.toNat - i.toNat = (j.toNat - i.toNat - 1) + 1 by omega, List.take_succ_cons] at hd
          simp only [List.head?_cons, Option.some.injEq] at hd; rw [drop_cons' hl, hd]
        unfold slice; rw [this, hi1, show (t263 16777216 t (i + 1)).toNat - i.toNat = ((t263 16777216 t (i + 1)).toNat - (i.toNat + 1)) + 1 by omega, List.take_succ_cons]
      rw [this]; simp
    have nn : Nam (n0.dropLast ++ w) := by
      obtain ⟨-, G2, G3⟩ := t265_ok L b256 (by omega) Wd 16777216 c0 pt2 _ ps c1 w o (by omega) S3 P1 ep
      have w0 : w ≠ [] := by intro h; rw [h] at G2; simp at G2
      refine ⟨slice t (i + 1).toNat (t263 16777216 t (i + 1)).toNat ++ w, by rw [nd]; simp, by simp [w0], by rw [List.dropLast_append_of_ne_nil w0, List.append_assoc, G2], fun k hk => ?_⟩
      rcases List.mem_append.1 hk with hk | hk
      · exact b256 k (List.mem_of_mem_drop (List.mem_of_mem_take hk))
      · exact G3 k hk
    rw [t266_eq (by omega) hw _ _ _ _ _ (by omega) R2 R3, show (n0.dropLast ++ w).dropLast = hole (n0.dropLast ++ w) none by simp [hole, suf], ← valW_eq nn]
    exact atom_ok hu Wd H T1 hij hj o _ hwR (Z T1)
  | none =>
    rw [el] at T; simp only at T
    simp only [nameR, el]
    rcases e : pieces m with _ | ⟨n, ps⟩
    · exact absurd e (pieces_ne m)
    rcases T with ⟨T1, T2⟩ | ⟨T1, T2⟩
    · simp only [T1, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, show ((0 : UInt64) == 1) = false from rfl]
      exact step_rej (t212_rej _ _ _ _)
    · have el := T2 n ps e
      simp only [T1, beq_self_eq_true, ite_true]
      cases et : ctr? ss s.env (want s) (14 :: m) with
      | some q =>
        obtain ⟨c, k⟩ := q
        rw [et] at TC; obtain ⟨C1, C2, C3, C4, C5⟩ := TC
        simp only at C1 C2 C3
        have n62 := nc_le Wd C2 C5
        obtain ⟨l0, l1, l2, -, R1, -, -, p1, -, ar, -⟩ := ctr_rows (by omega) Wd C2 C5 C4
        have E := R1.nil_iff (by omega)
        rw [ar] at E
        simp only [beq_iff_eq, C1, show k1 = 1 from rfl, ite_false, ite_true, C3, t375_ok (by omega) Wd C2 C5 C4, t376_ok (by omega) Wd C2 C5 C4, E]
        by_cases a0 : arity ss c k = 0
        · simp only [a0, ite_true, List.append_assoc o]; exact fin_ok hu Wd H C2 hij hj o _
        simp only [a0, ite_false]
        by_cases hi : inArgs s = true
        · simp only [hi, ite_true]; exact t209_rej _ _ _ _ _ _ _ _
        simp only [hi, ite_false, Bool.false_eq_true, show ¬ ((0 : UInt64) = 1) by decide]
        refine .inr ⟨rfl, j, ?_, hij, hj, rfl⟩
        obtain ⟨st, _, _, _, _, r, -, fl, -, A4, -, -, -, -, -, -, sm⟩ := C2.ctr Wd C5
        obtain ⟨q1, x1, k1, a', b', a0', a1, a2, a3, R0, -⟩ := C2.trow Wd
        have T1 := t372_ok (by omega) Wd C2 C5 r (x := k + 1) C4
        have w4 := R0.rd (by omega) 4 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w4
        rw [w4, show UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 by simp] at T1
        have sum := ar_sum Wd C2 C5 a0
        exact goes_push hu H (k := .args _ c (k + 2)) ⟨rfl, by rw [← p1]; intro e; rw [List.map_eq_nil_iff] at e; rw [e] at ar; exact a0 ar.symm, ⟨by simp, by omega⟩,
          q1, x1, k1, ce, a', _, At.left (b := [b', a0', a1, a2, a3]) R0, C2, by rw [← p1]; exact R1.tys, by omega, fun _ => ⟨C2, sum, C4, st, r, T1⟩⟩
          (by simp) (.inl ⟨rfl, rfl⟩) (fun _ => rfl) s.l j
      | none =>
      rw [et] at TC; simp only [CtrOk] at TC
      simp only [TC, beq_self_eq_true, ite_true, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
      have SC := scope_ok L (by omega) (i := i + 1) (by omega) hm e S hh
      have T3 := t201_ok L 16777216 (i + 1) m _ (by omega) hm
      rw [el] at SC; simp only at SC
      rw [T3, e]
      generalize t202 16777216 t u (i + 1) h = d at SC ⊢
      cases ec : codeOf ss n with
      | some c =>
        rw [ec] at SC; obtain ⟨q', x', pt, S1, S2, S3, S4, S5, S6⟩ := SC
        obtain ⟨c2, st, cr, cs⟩ := codeOf_row ec
        obtain ⟨q1, x1, k1, a', b', a0, a1, a2, a3, R1, ha, RF, -⟩ := S3.trow Wd
        have k2 := S2.rd (by omega) 2 (by simp); have w1 := S2.rd (by omega) 1 (by simp)
        have w3 := R1.rd (by omega) 3 (by simp); have w4 := R1.rd (by omega) 4 (by simp); have w5 := R1.rd (by omega) 5 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k2 w1 w3 w4 w5
        have ES := t311_ok (by omega) Wd (.inr S3)
        by_cases hE : isM ss c = true
        · have k2 := S2.rd (by omega) 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k2
          have hk : kd ss c ≠ 0 := fun h => by rw [kd0.1 h] at hE; cases hE
          simp only [k2, ES, beq_iff_eq, hk, ite_true, ite_false, ite_self, show ¬ ((0 : UInt64) = 1) by decide, show ¬ ((0 : UInt64) = 2) by decide, show ((0 : UInt64) == 1) = false from rfl, show ((0 : UInt64) == 2) = false from rfl, Bool.false_eq_true, ite_false]
          have : glbR ss ds s m (t.drop j.toNat) (n :: ps) = none := by
            rcases ps with _ | ⟨m', _ | ⟨_, _⟩⟩
            · simp [glbR, el, S6]
            · simp [glbR, ec, hE]
            · rfl
          rw [this]
          split
          · exact t212_rej _ _ _ _
          · exact t209_rej _ _ _ _ _ _ _ _
        have nc : st.ctrs = [] := by simpa [isM, cr] using hE
        have fe : flds ss c = st.flds := by simp [flds, cr, nc]
        have hk : kd ss c = 0 := kd0.2 (by simpa using hE)
        have ne : st.flds ≠ [] := by
          obtain ⟨s', -, -, r', _, _, _, _, -, -, -, -, -, -, E, -⟩ := S3.en Wd S4
          rw [cr] at r'; injection r' with r'; subst r'
          intro h; rw [ite_eq_left h] at E; exact E.1 nc
        have ab : a' ≠ b' := by
          intro e; have := RF.lt (by omega); rw [e, fe] at this; have := List.length_pos_iff.2 ne; omega
        have K := t218_ok ht S5
        simp only [k2, w1, w3, w4, w5, beq_iff_eq, S1, ab, ite_false, ite_true, show ¬ ((2 : UInt64) = 0) by decide, show ¬ ((2 : UInt64) = 1) by decide, K,
          show (2 : UInt64) - 1 = 1 from rfl, ES, hk, show ¬ ((0 : UInt64) = 1) by decide, Bool.false_eq_true]
        by_cases hk : ps = [MK]
        · subst hk
          simp only [glbR, ite_true, el, Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false, false_or]
          by_cases hi : inArgs s = true
          · simp only [hi, ite_true]; exact t209_rej _ _ _ _ _ _ _ _
          · simp only [hi, ite_false, ec, cr, hE, Bool.false_eq_true, Option.bind_some, Option.map_some, show ¬ ((0 : UInt64) = 1) by decide]
            refine .inr ⟨by simp [bpush], j, ?_, hij, hj, rfl⟩
            exact goes_push hu H (k := .args _ c 1) ⟨rfl, by simpa using ne, ⟨rfl, by omega⟩, q1, x1, k1, d, a', b', At.left (b := [b', a0, a1, a2, a3]) R1, S3, by rw [← fe]; exact RF.tys, fun _ => At.left (b := [a0, a1, a2, a3]) (At.right (a := [q1, x1, k1, d, a']) R1), by omega⟩
              (by simp) (.inl ⟨rfl, rfl⟩) (fun _ => rfl) s.l j
        · simp only [hk, ite_false, show ¬ ((0 : UInt64) = 1) by decide, ite_self]
          have : glbR ss ds s m (t.drop j.toNat) (n :: ps) = none := by
            rcases ps with _ | ⟨m', _ | ⟨_, _⟩⟩
            · simp [glbR, el, S6]
            · have : m' ≠ MK := fun h => hk (by rw [h])
              simp [glbR, this]
            · rfl
          rw [this]; exact t209_rej _ _ _ _ _ _ _ _
      | none =>
        rw [ec] at SC; simp only at SC
        have two : ∀ m', glbR ss ds s m (t.drop j.toNat) [n, m'] = none := by
          intro m'; simp [glbR, ec]
        cases ed : ds.find? (fun d => d.name == n) with
        | none =>
          rw [ed] at SC; subst SC
          have : glbR ss ds s m (t.drop j.toNat) (n :: ps) = none := by
            rcases ps with _ | ⟨m', _ | ⟨_, _⟩⟩
            · simp [glbR, el, ed]
            · exact two m'
            · rfl
          rw [this]
          simp only [beq_self_eq_true, ite_true, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false, ite_self]
          split
          · exact t212_rej _ _ _ _
          · exact t209_rej _ _ _ _ _ _ _ _
        | some dd =>
          rw [ed] at SC; obtain ⟨S1, h', x', pt, a', b', D1, D2, D3⟩ := SC
          have k2 := D1.rd (by omega) 2 (by simp); have w3 := D1.rd (by omega) 3 (by simp); have w4 := D1.rd (by omega) 4 (by simp); have w5 := D1.rd (by omega) 5 (by simp)
          simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k2 w3 w4 w5
          simp only [k2, w3, w4, w5, beq_iff_eq, S1, ite_false, ite_true, show ¬ ((1 : UInt64) = 0) by decide, show ¬ ((1 : UInt64) = 2) by decide,
            show (1 : UInt64) - 1 = 0 from rfl, cp]
          rcases ps with _ | ⟨m', ps'⟩
          · simp only [glbR, List.length_singleton, ite_true, el, Option.isSome_none, Bool.false_eq_true, ite_false, ed, Option.bind_some]
            by_cases hp : dd.ps = []
            · have : a' = b' := by rw [hp] at D3; cases D3; rfl
              simp only [this, ite_true, hp]; exact atom_ok hu Wd H D2 hij hj o _ hw (Z D2)
            · have : a' ≠ b' := by
                intro e; have := D3.lt (by omega); rw [e] at this; have := List.length_pos_iff.2 hp; omega
              simp only [this, ite_false, hp]
              by_cases hi : inArgs s = true
              · simp only [hi, ite_true]; exact t209_rej _ _ _ _ _ _ _ _
              · simp only [hi, ite_false, Bool.false_eq_true, show ¬ ((0 : UInt64) = 1) by decide]
                refine .inr ⟨rfl, j, ?_, hij, hj, rfl⟩
                exact goes_push hu H (k := .args _ dd.res 0) ⟨rfl, hp, ⟨rfl, by omega⟩, h', x', 1, pt, a', b', At.left (b := [b']) D1, D2, D3, fun _ => At.right (a := [h', x', 1, pt, a']) D1, by omega⟩ (by simp) (.inl ⟨rfl, rfl⟩) (fun _ => rfl) 0 j
          · have : glbR ss ds s m (t.drop j.toNat) (n :: m' :: ps') = none := by
              rcases ps' with _ | ⟨_, _⟩
              · exact two m'
              · rfl
            rw [this]
            simp only [List.length_cons, show ¬ (ps'.length + 1 + 1 = 1) by omega, ite_false, show ¬ ((0 : UInt64) = 1) by decide, ite_self]
            split
            · exact t212_rej _ _ _ _
            · exact t209_rej _ _ _ _ _ _ _ _
end TypSound

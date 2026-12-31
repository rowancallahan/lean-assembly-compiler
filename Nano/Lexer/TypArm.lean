/- Nano/Lexer/TypArm: the arms of a match on an enum (`t318` to `t320`, Typ.lean) against the steps of `TypSpec.opnd` and `oper`. -/
import Nano.Lexer.TypLet
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-- the innermost part is an argument list -/
def topArg : List Fr → Bool | f :: _ => isArg f.k | [] => false
theorem inArgs_top (s : St) : inArgs s = topArg s.stk := by
  obtain ⟨env, stk, e, c, l⟩ := s
  rcases stk with _ | ⟨⟨k, _, _, _⟩, _⟩
  · rfl
  · cases k <;> rfl

/-- `t319`: 0 only outside of every arm -/
theorem t319_ok (hu : u.length < 33554000) : ∀ (n : Nat) {r : UInt64} {env e l stk}, Stk t ss P ds u r env e l stk → t319 n u r = 1 ∨ inArm stk = false
  | 0, _, _, _, _, _, _ => .inl rfl
  | n + 1, r, env, e, l, stk, H => by
    cases H with
    | @body _ q a b p h ex cu i0 _ _ _ f B B1 B2 B3 B4 B5 =>
      obtain ⟨k, _, _, _⟩ := f
      have B4' : k = .body := B4
      subst B4'; exact .inr rfl
    | @part _ r' g a b p h ex cu i0 _ _ _ f stk B B1 B2 B3 B4 B5 B6 Ba B7 =>
      have r1 := B.rd (by omega) 1 (by simp); have r0 := B.rd0 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r0 r1
      obtain ⟨k, e1, n1, l1⟩ := f
      have IH := t319_ok hu n B7
      cases k <;> first
        | exact .inr rfl
        | (left; have := B1.1; simp only [t319, r1, this]; rfl)
        | (have G : g = 5 ∨ g = 6 := by first | exact .inl B1 | exact .inr B1.1
           simp only [t319, r1, r0, inArm]
           rcases G with rfl | rfl <;> exact IH)

/-- `t318`: an arm after others of type `ty`, or the first one (`ty = 0`) -/
theorem t318_ok (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk) (hna : topArg s.stk = false)
    {c : Nat} {cp : UInt64} (hc : TyR P c cp) (hE : isM ss c = true) {m p : UInt64} {seen : List Nat} (M : MaskR m seen (nc ss c)) {ty : Nat} (hp : ExR P ty p) (hz : ty = 0 → s.c = 0)
    {i0 i : UInt64} (h0 : i0.toNat < i.toNat) (hi : i.toNat ≤ t.length) {f : Nat} (hf : t.length - i.toNat < f) (o : W) :
    StepOk t ss P ds u o i0 ((arm ss s.env c f seen (t.drop i.toNat)).map fun (l, r1) =>
        if full ss c l = true then (if ty = 0 then ([], s, r1) else ([34], push s (.els ty) s.e s.l, r1))
        else ((if ty = 0 then [] else [34]) ++ armW (tagW ss c) (new seen l), push s (.arm c l ty) s.e s.l, r1))
      (t318 t u r cp i m p o) := by
  have L := ht.1
  obtain ⟨q, g, a, b, p0, h, ex, cu, i1, A, S, hh, he⟩ := H.top
  have r5 := A.rd (by omega) 5 (by simp); have r6 := A.rd (by omega) 6 (by simp); have r7 := A.rd (by omega) 7 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r5 r6 r7
  have T := t313_ok ht (by omega) Wd S hh hc hE 16777216 f i m seen (by omega) hf hi M
  have p0 : p = 0 ↔ ty = 0 := hp.zero Wd
  obtain ⟨sr, _, _, ra, rb, n0, -, -, n1, -, -, -, R1, R2, R3, R4, -⟩ := hc.ctr Wd hE
  have d10 : bget u (cp + 10) = ra := by simpa using At.rdo (k := 10) R1 (by omega) (by simp)
  have d11 : bget u (cp + 11) = rb := by simpa using At.rdo (k := 11) (At.right (a := [ra]) R1) (by omega) (by simp)
  have N : (rb - ra) >>> 1 = UInt64.ofNat (nc ss c) := by
    have := (R3.lt (by omega)).1; rw [cends_len] at this
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), this, n1]
    simp [Nat.shiftRight_eq_div_pow]; omega
  simp only [t318, r5, r6, r7, d10, d11, N, beq_iff_eq, p0]
  generalize t313 16777216 t u h cp i m = ja at T ⊢
  obtain ⟨j, w⟩ := ja
  simp only at T ⊢
  cases ea : arm ss s.env c f seen (t.drop i.toNat) with
  | none =>
    rw [ea] at T; simp only at T; subst T
    show Rej u _
    split
    · split
      · exact t210_sh _ _ _ _ _
      · exact t209_rej _ _ _ _ _ _ _ _
    · exact t209_rej _ _ _ _ _ _ _ _
  | some q' =>
    obtain ⟨l, r1⟩ := q'
    rw [ea] at T; obtain ⟨rfl, T2, T3, T4, l', T5, T6⟩ := T
    have F : w = (k1 <<< UInt64.ofNat (nc ss c)) - 1 ↔ full ss c l = true := by
      rw [show k1 = 1 from rfl, mask_full T4 (by omega)]; simp [full, n0, n1]
    have E : new seen l = l' := by simp [new, T5]
    simp only [Option.map_some, F, E]
    by_cases hF : full ss c l = true
    · simp only [hF, ite_true]
      by_cases t0 : ty = 0
      · simp only [t0, ite_true]
        have G := goes_same hu H S hh he (.inl ⟨rfl, rfl⟩) j (fun _ _ _ h => ⟨h, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
        have es : (⟨s.env, s.stk, s.e, 0, s.l⟩ : St) = s := by rw [← hz t0]
        rw [es] at G
        exact .inr ⟨by simp, j, G, by omega, T3, rfl⟩
      · simp only [t0, ite_false]
        exact .inr ⟨rfl, j, goes_push hu H (k := .els ty) ⟨rfl, hp.get t0⟩ (by simp) he (by simp [isArg]) _ _, by omega, T3, rfl⟩
    · simp only [hF, Bool.false_eq_true, ite_false]
      refine .inr ⟨?_, j, goes_push hu H (k := .arm c l ty) ⟨rfl, hc, hE, T4, hp⟩ (by simp) he (by simp [isArg]) _ _, by omega, T3, rfl⟩
      simp only [t317_ok ht (by omega) Wd hc hE T6]
      by_cases t0 : ty = 0 <;> simp [t0, bpush]

/-- `t320`: the first arm -/
theorem t320_ok (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk) (hc0 : s.c = 0) (hia : inArgs s = false)
    {i : UInt64} (h9 : bget t i = 109) (o : W) :
    StepOk t ss P ds u o i (opnd ss ds s (t.drop i.toNat)) (t320 t u r (i + 1) o) := by
  have L := ht.1
  obtain ⟨x1, x2, x3⟩ := word_at h9 (by decide) L
  obtain ⟨q, g, a, b, p0, h, ex, cu, i1, A, Sc, hh, he⟩ := H.top
  have r5 := A.rd (by omega) 5 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r5
  rw [x3]
  simp only [opnd, splitTok, show ¬ ((109 : UInt64) = 5) by decide, show ¬ ((109 : UInt64) = 14) by decide, ite_false, Option.bind_some, show ¬ (([109] : W) = [2]) by decide,
    show ([109] : W) = [ARM] from rfl, show ¬ (([ARM] : W) = [2]) by decide, ite_true, hia, Bool.false_eq_true, false_or]
  simp only [t320, r5, beq_iff_eq]
  rcases t319_ok hu 16777216 H with Z | Z
  · simp only [Z, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; exact step_rej (rej0 _)
  simp only [Z, Bool.false_eq_true, ite_false]
  by_cases z1 : t319 16777216 u r = 1
  · simp only [z1, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; exact step_rej (rej0 _)
  simp only [z1, ite_false]
  obtain ⟨l, gl, C, LL, G, -⟩ := id Sc
  cases ee : s.env with
  | nil =>
    simp only
    rw [ee] at LL; cases LL
    have K : ¬ h = 0 → ¬ bget u (h + 2) = 0 := by
      intro h0
      rcases gl with _ | ⟨⟨n, q'⟩, gl⟩
      · cases C; exact absurd rfl h0
      · cases C with | cons c1 c2 c3 c4 c5 =>
        rcases (G n).1 h (by simp) with ⟨d, _, _, _, _, _, _, _, B, _⟩ | ⟨c, _, _, _, _, _, _, _, B⟩ <;>
        · have := B.rd (by omega) 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at this; rw [this]; decide
    have : (if h = 0 then (0 : UInt64) else if bget u (h + 2) = 0 then t311 u (bget u (h + 3)) else 0) = 0 := by
      split
      · rfl
      · rename_i h0; rw [ite_eq_right (K h0)]
    rw [ite_eq_left this]; exact rej0 _
  | cons nc' env' =>
    obtain ⟨n, c⟩ := nc'
    simp only
    rw [ee] at LL
    cases LL with
    | cons B1 B2 B3 B4 =>
    rename_i rr q' x' p' l'
    have hr : h = rr := by cases C; rfl
    have h0 : ¬ h = 0 := by
      cases C with | cons c1 _ _ _ _ => intro e; rw [e] at c1; simp at c1
    subst hr
    have w2 := B1.rd (by omega) 2 (by simp); have w3 := B1.rd (by omega) 3 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w2 w3
    simp only [h0, w2, w3, ite_false, ite_true, t311_ok (by omega) Wd (.inr B2)]
    by_cases hE : isM ss c = true
    · have hk : ¬ kd ss c = 0 := fun h => by rw [kd0.1 h] at hE; cases hE
      simp only [hE, hk, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      have T := t318_ok ht hu Wd H (by rw [← inArgs_top]; exact hia) B2 hE (mask0 _) (ty := 0) (.inl ⟨rfl, rfl⟩) (fun _ => hc0) (i0 := i) (i := i + 1) (by omega) (by omega)
        (f := (t.drop (i + 1).toNat).length + 1) (by simp) o
      simp only [ite_true, List.nil_append] at T
      rw [ee] at T
      exact T
    · simp only [hE, kd0.2 (by simpa using hE), Bool.false_eq_true, ite_false, Bool.not_false, ite_true]; exact rej0 _
end TypSound

/- Nano/Lexer/TypDone: opening a part, going on in a part, and a complete operand (`t212` against `TypSpec.done`). -/
import Nano.Lexer.TypSum
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem at_last {u : Buf} {r : UInt64} {ws : W} (hr : r.toNat = u.length) : At (u ++ ws) r.toNat ws := by
  rw [hr]; exact at_end _ _
/-- a new part `k` in the state `(env, e, l, stk)` whose innermost row is `r` -/
theorem goes_push (hu : u.length < 33554000) {r env e l stk} (H : Stk t ss P ds u r env e l stk) {k : K} {g a b p : UInt64}
    (hk : KR t ss P u k g a b p) (hb : k ≠ .body) {e' : Nat} {ex : UInt64} (he : ExR P e' ex) (ha : isArg k = true → e' = 0) (l' : Nat) (i : UInt64) {c : Nat} :
    Goes t ss P ds u (t209 u r g a b p ex (lb l') i) (push ⟨env, stk, e, c, l⟩ k e' l') i := by
  obtain ⟨h, S, hh, E⟩ := t209_eq (by omega) H g a b p ex (lb l') i
  rw [E]
  refine ⟨⟨_, rfl, by simp⟩, ⟨u ++ [r, g, a, b, p, h, ex, lb l', 0], by simp⟩, fun _ => ?_⟩
  have z : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
  refine ⟨by simp, UInt64.ofNat u.length, 0, by simp; omega, ?_, .inl ⟨rfl, rfl⟩, ?_⟩
  · refine .part (f := ⟨k, e, env.length, l⟩) (at_last z) (hk.app _) (S.app _) hh he (Nat.le_refl _) hb (fun h => ⟨rfl, ha h⟩) ?_
    simp only [push, Nat.sub_self, List.drop_zero]; exact H.app _
  · rw [z]; exact At.right (a := [r, g, a, b, p, h, ex, lb l']) (at_end _ _)

/-- what stays when the names, the expected type or the type change: the part itself and the parts around it -/
theorem Stk.again {r env e l stk} (H : Stk t ss P ds u r env e l stk) {q g a b p h0 e0 l0 c0 i0 : UInt64}
    (A : At u r.toNat [q, g, a, b, p, h0, e0, l0, c0, i0]) (hu : u.length < 33554000) {env' : List (W × Nat)} {h ex cu i : UInt64} {e' : Nat}
    (S : Scope t ss P ds u h env') (hh : h.toNat < 33554432) (he : ExR P e' ex)
    (hd : ∀ f fs, stk = f :: fs → f.n ≤ env.length → f.n ≤ env'.length ∧ env'.drop (env'.length - f.n) = env.drop (env.length - f.n))
    (ha : ∀ f fs, stk = f :: fs → isArg f.k = true → env'.length = env.length ∧ e' = e) :
    Stk t ss P ds (u ++ [q, g, a, b, p, h, ex, l0, cu, i]) (UInt64.ofNat u.length) env' e' l stk := by
  have z : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
  have same : ∀ {q' g' a' b' p' h' e'' l' c' i' : UInt64}, At u r.toNat [q', g', a', b', p', h', e'', l', c', i'] →
      q' = q ∧ g' = g ∧ a' = a ∧ b' = b ∧ p' = p ∧ l' = l0 := by
    intro q' g' a' b' p' h' e'' l' c' i' B
    have w : ∀ k, k < 10 → [q', g', a', b', p', h', e'', l', c', i'].getD k 0 = [q, g, a, b, p, h0, e0, l0, c0, i0].getD k 0 := fun k hk => by
      rw [← B.get k (by simpa using hk), ← A.get k (by simpa using hk)]
    exact ⟨w 0 (by omega), w 1 (by omega), w 2 (by omega), w 3 (by omega), w 4 (by omega), w 7 (by omega)⟩
  cases H with
  | body B B1 B2 B3 B4 B5 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same B
    exact .body (at_last z) (S.app _) hh he B4 (hd _ _ rfl B5).1
  | part B B1 B2 B3 B4 B5 B6 Ba B7 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same B
    exact .part (at_last z) (B1.app _) (S.app _) hh he (hd _ _ rfl B5).1 B6 (fun h => by rw [(ha _ _ rfl h).1, (ha _ _ rfl h).2]; exact Ba h) (by rw [(hd _ _ rfl B5).2]; exact B7.app _)
/-- going on in the part of the row `r` -/
theorem goes_same (hu : u.length < 33554000) {r env e l stk} (H : Stk t ss P ds u r env e l stk) {env' : List (W × Nat)} {h ex cu : UInt64}
    {e' c' : Nat} (S : Scope t ss P ds u h env') (hh : h.toNat < 33554432) (he : ExR P e' ex) (hc : ExR P c' cu) (i : UInt64)
    (hd : ∀ f fs, stk = f :: fs → f.n ≤ env.length → f.n ≤ env'.length ∧ env'.drop (env'.length - f.n) = env.drop (env.length - f.n))
    (ha : ∀ f fs, stk = f :: fs → isArg f.k = true → env'.length = env.length ∧ e' = e) :
    Goes t ss P ds u (t210 u r h ex cu i) ⟨env', stk, e', c', l⟩ i := by
  obtain ⟨q, g, a, b, p, h0, e0, c0, i0, A, -⟩ := H.top
  rw [t210_eq hu A]
  refine ⟨⟨_, rfl, by simp⟩, ⟨u ++ [q, g, a, b, p, h, ex, lb l, cu], by simp⟩, fun _ => ?_⟩
  have z : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
  refine ⟨by simp, UInt64.ofNat u.length, cu, by simp; omega, H.again A hu S hh he hd ha, hc, ?_⟩
  rw [z]; exact At.right (a := [q, g, a, b, p, h, ex, lb l]) (at_end _ _)

theorem ExR.zero {e ex} (Wd : World t ss P u) (h : ExR P e ex) : ex = 0 ↔ e = 0 := by
  rcases h with ⟨rfl, rfl⟩ | h
  · simp
  · have := h.pos Wd; constructor
    · rintro rfl; simp at this
    · intro e; exact absurd e this.1

/-- the code has rejected -/
def Rej (u u' : Buf) : Prop := (∃ w, u' = u ++ w ∧ w.length ≤ 20) ∧ ∃ v, u' = v ++ [0]
theorem rej_push (hu : u.length < 33554432) {r env e l stk} (H : Stk t ss P ds u r env e l stk) (g a b p ex cl : UInt64) :
    Rej u (t209 u r g a b p ex cl 0) := by
  obtain ⟨h, -, -, E⟩ := t209_eq hu H g a b p ex cl 0
  rw [E]; exact ⟨⟨_, rfl, by simp⟩, u ++ [r, g, a, b, p, h, ex, cl, 0], by simp⟩
theorem rej_same (hu : u.length < 33554000) {r env e l stk} (H : Stk t ss P ds u r env e l stk) (h ex cu : UInt64) : Rej u (t210 u r h ex cu 0) := by
  obtain ⟨q, g, a, b, p, h0, e0, c0, i0, A, -⟩ := H.top
  rw [t210_eq hu A]; exact ⟨⟨_, rfl, by simp⟩, u ++ [q, g, a, b, p, h, ex, lb l, cu], by simp⟩
theorem rej0 (u : Buf) : Rej u (t26 u 0) := ⟨⟨[0], rfl, by simp⟩, u, rfl⟩

theorem ExR.get {e ex} (h : ExR P e ex) (h0 : e ≠ 0) : TyR P e ex := h.resolve_left fun h => h0 h.1

/-- **a complete operand**: `t212` against `done` -/
theorem t212_ok (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {c : UInt64} {cn : Nat} (hc : TyR P cn c) (i : UInt64) (o : W) :
    match done ss s cn with
    | none => Rej u (t212 u r c i o).1
    | some (w, s') => (t212 u r c i o).2 = o ++ w ∧ Goes t ss P ds u (t212 u r c i o).1 s' i := by
  obtain ⟨env, stk, e, c0, l⟩ := s
  simp only at H
  have H0 := H
  have cn0 := (hc.pos Wd).1
  -- an operand that is not an argument
  have plain : ∀ {q g a b p h ex cu i0 : UInt64}, At u r.toNat [q, g, a, b, p, h, ex, lb l, cu, i0] → g ≠ 8 → Scope t ss P ds u h env → h.toNat < 33554432 →
      ExR P e ex → (∀ f fs, stk = f :: fs → isArg f.k = false) →
      if e ≠ 0 ∧ norm e ≠ norm cn then Rej u (t212 u r c i o).1 else (t212 u r c i o).2 = o ∧ Goes t ss P ds u (t212 u r c i o).1 ⟨env, stk, e, cn, l⟩ i := by
    intro q g a b p h ex cu i0 A hg S hh he hn
    have r1 := A.rd (by omega) 1 (by simp); have r5 := A.rd (by omega) 5 (by simp); have r6 := A.rd (by omega) 6 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r5 r6
    simp only [t212, r1, r5, r6, beq_iff_eq, hg, ite_false]
    have go := goes_same hu H S hh he (.inr hc) i (fun _ _ _ h => ⟨h, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    by_cases e0 : e = 0
    · have : ex = 0 := (he.zero Wd).2 e0
      simp only [this, ite_true, e0, ne_eq, not_true_eq_false, false_and, ite_false]; subst e0; subst this; exact ⟨trivial, go⟩
    · have x0 : ex ≠ 0 := fun h => e0 ((he.zero Wd).1 h)
      have T := (he.get e0).same Wd hc
      by_cases ec : norm e = norm cn
      · simp only [x0, T, ec, ite_false, ite_true, ne_eq, not_true_eq_false, and_false]; exact ⟨trivial, go⟩
      · simp only [x0, T, ite_false, ne_eq, e0, ec, not_false_eq_true, and_self, ite_true]
        exact rej_same hu H _ _ _
  cases H with
  | @body _ q a b p h ex cu i0 _ _ _ f B B1 B2 B3 B4 B5 =>
    obtain ⟨k, _, _, _⟩ := f
    have B4' : k = .body := B4
    subst B4'
    have := plain B (by decide) B1 B2 B3 (by intro f fs h; injection h with h _; subst h; rfl)
    rename_i e2 n2 l2
    have d : done ss ⟨env, [⟨.body, e2, n2, l2⟩], e, c0, l⟩ cn = if e ≠ 0 ∧ norm e ≠ norm cn then none else some ([], ⟨env, [⟨.body, e2, n2, l2⟩], e, cn, l⟩) := rfl
    rw [d]
    by_cases hb : e ≠ 0 ∧ norm e ≠ norm cn
    · rw [ite_eq_left hb] at this ⊢; exact this
    · rw [ite_eq_right hb] at this ⊢; simpa using this
  | part B B1 B2 B3 B4 B5 B6 Ba B7 =>
    rename_i r' g a b p h ex cu i0 f stk
    obtain ⟨k, e1, n1, l1⟩ := f
    cases ka : isArg k with
    | false =>
      have hg : g ≠ 8 := by
        cases k <;> simp only [KR, isArg] at B1 ka <;> first | (rw [B1]; decide) | (rw [B1.1]; decide) | cases ka
      have := plain B hg B2 B3 B4 (by intro f fs h; injection h with h _; subst h; exact ka)
      have w : want ⟨env, ⟨k, e1, n1, l1⟩ :: stk, e, c0, l⟩ = e := by cases k <;> first | rfl | cases ka
      have d : done ss ⟨env, ⟨k, e1, n1, l1⟩ :: stk, e, c0, l⟩ cn = if e ≠ 0 ∧ norm e ≠ norm cn then none else some ([], ⟨env, ⟨k, e1, n1, l1⟩ :: stk, e, cn, l⟩) := by
        unfold done; rw [w]; cases k <;> first | rfl | cases ka
      rw [d]
      by_cases hb : e ≠ 0 ∧ norm e ≠ norm cn
      · rw [ite_eq_left hb] at this ⊢; exact this
      · rw [ite_eq_right hb] at this ⊢; simpa using this
    | true =>
      cases k <;> simp only [isArg] at ka <;> try cases ka
      rename_i ps res mk
      simp only [KR] at B1
      obtain ⟨rfl, hps, hp, q1, x1, k1, v, fs, fe, A1, hv, R, M1, M2⟩ := B1
      obtain ⟨en, rfl⟩ := Ba rfl
      simp only at en B5 B7
      obtain ⟨q', g', a', b', p', h', ex', cu', i', A', S', hh', he'⟩ := B7.top
      have RL := R.lt (by omega)
      cases R with
      | nil => exact absurd rfl hps
      | cons R1 R2 R3 =>
      rename_i y v1 p1 ps1
      have r0 := B.rd0 (by simp); have r1 := B.rd (by omega) 1 (by simp); have r2 := B.rd (by omega) 2 (by simp)
      have r3 := B.rd (by omega) 3 (by simp); have r4 := B.rd (by omega) 4 (by simp); have r6 := B.rd (by omega) 6 (by simp); have r7 := B.rd (by omega) 7 (by simp)
      have b1 := R1.rd (by omega) 1 (by simp); have a3 := A1.rd (by omega) 3 (by simp); have a4 := A1.rd (by omega) 4 (by simp)
      have s5 := A'.rd (by omega) 5 (by simp); have s6 := A'.rd (by omega) 6 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r0 r1 r2 r3 r4 r6 r7 b1 a3 a4 s5 s6
      have b2 : (b + 2).toNat = b.toNat + 2 := by have := R1.lt; simp only [List.length_cons, List.length_nil] at this; rw [toU (by simp; omega)]; rfl
      have L3 := R3.lt (by omega)
      have hp1 : TyR P p1 v1 := R2
      have p10 := (hp1.pos Wd).1
      have T := hp1.same Wd hc
      have drop0 : env.drop (env.length - n1) = env := by rw [en, Nat.sub_self]; rfl
      rw [drop0] at B7 S'
      have mk64 : mk ≤ 64 := by
        by_cases h : mk < 2
        · omega
        · obtain ⟨T, s, n, -⟩ := M2 (by omega)
          obtain ⟨_, _, _, _, _, _, _, _, n', _, _, _, _, _, _, h62, _⟩ := T.ctr Wd (isSum_isM s); omega
      have pz : p = 0 ↔ mk = 0 := by rw [hp, ← UInt64.toNat_inj]; simp; omega
      have po : p = 1 ↔ mk = 1 := by rw [hp, ← UInt64.toNat_inj]; simp; omega
      have pt : p < 2 ↔ mk < 2 := by rw [hp, UInt64.lt_iff_toNat_lt]; simp; omega
      -- the end of the arguments' rows
      have E1 : (if p < 2 then bget u (a + 5) else t372 u a (p - 1)) = fe := by
        by_cases h : mk < 2
        · rw [ite_eq_left (pt.2 h)]; simpa using (M1 h).rdo (k := 5) (by omega) (by simp)
        · obtain ⟨T, s, n, s', r', e'⟩ := M2 (by omega)
          have := t372_ok (by omega) Wd T (isSum_isM s) r' n
          rw [ite_eq_right (fun h' => h (pt.1 h')), hp, show UInt64.ofNat mk - 1 = UInt64.ofNat (mk - 1) by
            apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega]
          apply UInt64.toNat_inj.1; rw [this, a4, e']
      -- the words after the last one
      have E2 : (if p = 0 then o else if p = 1 then t26 o 7 else t376 u a (p - 2) o) = o ++ (if mk = 0 then [] else if mk = 1 then [7] else conZ ss res (mk - 2)) := by
        simp only [pz, po]
        by_cases h0 : mk = 0
        · simp [h0]
        by_cases h1 : mk = 1
        · simp [h1, bpush]
        obtain ⟨T, s, n, -⟩ := M2 (by omega)
        rw [hp, show UInt64.ofNat mk - 2 = UInt64.ofNat (mk - 2) by
            apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega]
        simp only [h0, h1, ite_false]; exact t376_ok (by omega) Wd T (isSum_isM s) (by omega) o
      have E3 : (if p = 0 then o else t26 o 15) = o ++ (if mk ≠ 0 then [15] else []) := by
        simp only [pz]; by_cases h0 : mk = 0 <;> simp [h0, bpush]
      simp only [t212, r0, r1, r2, r3, r4, r6, r7, b1, a3, s5, s6, beq_self_eq_true, ite_true, E1]
      simp only [beq_iff_eq, E2, E3]
      simp only [done, want]
      by_cases ec : norm p1 = norm cn
      · simp only [beq_iff_eq, T, ec, ite_true, ne_eq, not_true_eq_false, and_false, ite_false]
        by_cases hl : ps1 = []
        · subst hl
          have : ¬ b + 2 < fe := by rw [UInt64.lt_iff_toNat_lt]; simp only [List.length_nil] at L3; omega
          simp only [this, ite_false, not_true_eq_false, ne_eq]
          have TT := fun h0 => (he'.get h0).same Wd hv
          have go := goes_same hu B7 (cu := v) (c' := res) S' hh' he' (.inr hv) i (fun _ _ _ h => ⟨h, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
          have bk : ({ (back ⟨env, ⟨.args [p1] res mk, e1, n1, l1⟩ :: stk, 0, c0, l⟩ ⟨.args [] res mk, e1, n1, l1⟩ stk) with c := res } : St) = ⟨env, stk, e1, res, l1⟩ := by
            simp [back, en]
          by_cases e0 : e1 = 0
          · have x0 := (he'.zero Wd).2 e0
            simp only [e0, x0, beq_self_eq_true, ite_true, ne_eq, not_true_eq_false, false_and, ite_false]
            rw [e0] at bk go; rw [x0] at go; rw [bk]; exact ⟨trivial, go⟩
          · have x0 : ex' ≠ 0 := fun h => e0 ((he'.zero Wd).1 h)
            by_cases er : norm e1 = norm res
            · simp only [x0, ite_false, TT e0, ite_true, ne_eq, er, not_true_eq_false, and_false]
              rw [bk]; exact ⟨trivial, go⟩
            · simp only [x0, ite_false, TT e0, ne_eq, e0, er, not_false_eq_true, and_self, ite_true]
              exact rej_same hu B7 _ _ _
        · have : b + 2 < fe := by
            rw [UInt64.lt_iff_toNat_lt]; have : 0 < ps1.length := List.length_pos_iff.2 hl; omega
          simp only [this, ite_true, ne_eq, hl, not_false_eq_true]
          refine ⟨trivial, ?_⟩
          have := goes_push (c := c0) hu B7 (k := .args ps1 res mk) (g := 8) (a := a) (b := b + 2) (p := p) ⟨rfl, hl, hp, q1, x1, k1, v, fs, fe, A1, hv, R3, M1, M2⟩ (by simp)
            (e' := 0) (ex := 0) (.inl ⟨rfl, rfl⟩) (fun _ => rfl) l i
          simpa [push, en] using this
      · simp only [beq_iff_eq, T, ite_false, ne_eq, p10, ec, not_false_eq_true, and_self, ite_true]
        split
        · exact rej_push (by omega) B7 _ _ _ _ _ _
        · have : (if ex' = 0 then (0 : UInt64) else if t276 ex' v = 1 then 0 else 0) = 0 := by
            split
            · rfl
            · split <;> rfl
          simp only [this]; exact rej_same hu B7 _ _ _
end TypSound

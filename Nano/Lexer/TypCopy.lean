/- Nano/Lexer/TypCopy: `let x := y ;` with a variable `y` that has fields (`TypSpec.whole`, `TypSpec.copy`; code `i28` to `i30`). -/
import Nano.Lexer.TypPar
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-- the splitting of field `x` (of type `c`) of the variable `p` -/
theorem fldspl {c : Nat} {x p : W} (hx : Nam x) : sub p (splitW ss c (dot x)) = fill (hole p (some x)) (splT ss c) := by
  obtain ⟨d1, d2⟩ := dot_hole hx
  have e : fill (hole p none) (hole (dot x) none) = hole p (some x) := by
    obtain ⟨m, rfl, h1, h2, h3⟩ := hx
    simp only [hole, d1, suf, List.append_nil, fill_app]
    rw [fill_id (T := (List.drop 1 (14 :: m)).dropLast) (fun w hw => h3 w (List.dropLast_subset _ (by simpa using hw)))]
    simp [fill, H]
  rw [splitW_eq, sub_eq, fill_fill, e]
/-- `i30`: the name of a field -/
theorem i30_eq (ht : Txt t) {i x : UInt64} {n s : W} (hn : ∃ m r, n = 14 :: m ∧ identTok (t.drop i.toNat) = some (m, r)) (h0 : x ≠ 0) (hx : Nm t x s) (o : W) :
    i30 t i x o = o ++ sub n (dot s) := by
  have v : sub n (dot s) = hole n (some s) ++ [0] := by
    have := fldval (ss := []) (c := 1) (p := n) (hx.nam ht)
    simp only [valW, valT, row, show (1 : Nat) < 5 by decide, ite_true] at this
    rw [this]; simp [fill, H]
  obtain ⟨m, r, rfl, N⟩ := hn
  rw [v]
  simp [i30, t204_eq ht.1 (s := some s) ⟨h0, hx⟩, t207_eq ht.1 16777216 i m r _ (by have := ht.1; omega) N, hole, bpush, List.dropLast_cons_of_ne_nil (ident_ne N)]
/-- `i29`: the fields -/
theorem i29_eq (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {x y : UInt64} {n n' : W} (hn : ∃ m r, n = 14 :: m ∧ identTok (t.drop x.toNat) = some (m, r))
    (hn' : ∃ m r, n' = 14 :: m ∧ identTok (t.drop y.toNat) = some (m, r)) : ∀ (l : List Fld) (k : Nat) (a b : UInt64) (o : W), l.length < k → Rows (FldR t ss P) u a b l →
    i29 k t u a b x y o = o ++ l.flatMap fun f => [2] ++ sub n (dot f.name) ++ [9] ++ sub n' f.val ++ [13] ++ sub n (splitW ss f.ty (dot f.name))
  | [], k + 1, a, b, o, _, H => by cases H; simp [i29]
  | _, 0, _, _, _, h, _ => by omega
  | f :: l, k + 1, a, b, o, hk, H => by
    have L := H.lt hu
    cases H with | cons h1 h2 h3 =>
    rename_i z c
    obtain ⟨h0, hx, hc, hv⟩ := h2
    obtain ⟨q, x', k', a', b', a0, a1, a2, a3, r1, -, -, -, r2, r2', -, r3, r4, r5⟩ := hc.trow Wd
    have hl : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp only [List.length_cons] at L; omega
    have w0 := h1.rd0 (by simp); have w1 := h1.rd hu 1 (by simp); have w7 := r1.rd hu 7 (by simp); have w8 := r1.rd hu 8 (by simp); have w9 := r1.rd hu 9 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w0 w1 w7 w8 w9
    simp only [i29, hl, ite_true, w0, w1, w7, w8, w9]
    have e : ∀ o', t208 16777216 t u a1 a2 y z o' = o' ++ sub n' f.val := fun o' => by
      rw [t208_eq ht.1 hu hn' (s := some f.name) ⟨h0, hx⟩ _ _ _ _ _ (by omega) r2 r3, hv, fldval (hx.nam ht)]
    have e' : ∀ o', t208 16777216 t u a2 a3 x z o' = o' ++ sub n (splitW ss f.ty (dot f.name)) := fun o' => by
      rw [t208_eq ht.1 hu hn (s := some f.name) ⟨h0, hx⟩ _ _ _ _ _ (by omega) r2' r4, fldspl (hx.nam ht)]
    rw [i30_eq ht hn h0 hx, e, e', i29_eq ht hu Wd hn hn' l k (a + 2) b _ (by simp at hk; omega) h3]
    simp [bpush]
theorem kd_e {c : Nat} : 2 < kd ss c ↔ isE ss c = true := by
  cases h : isM ss c with
  | true => rw [kd_gt h]; revert h; unfold isM isSum isE; cases row ss c <;> simp; intro h; simp [h]
  | false => rw [kd0.2 h]; revert h; unfold isM isE; cases row ss c <;> simp; intro h; simp [h]
/-- `i28`: is the value a variable with fields? -/
theorem i28_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432) {i : UInt64} :
    match whole ss env (t.drop i.toNat) with
    | none => i28 t u h i = 0
    | some (y, c, r) => TyR P c (i28 t u h i) ∧ 5 ≤ c ∧ isE ss c = false ∧ (∃ m r', y = 14 :: m ∧ identTok (t.drop (i + 1).toNat) = some (m, r')) ∧ r = t.drop (t0 t i + 1).toNat ∧
        i.toNat < (t0 t i + 1).toNat ∧ (t0 t i + 1).toNat ≤ t.length := by
  have L := ht.1
  by_cases h14 : bget t i = 14
  rotate_left
  · simp [whole, name_no h14, i28, h14]
  rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, h1, h2, h3, m, hn, hsl, hm⟩
  · simp [whole, hn, i28, h14, h0, ht.zero]
  by_cases k : bget t (t0 t i) = 13
  rotate_left
  · have : whole ss env (t.drop i.toNat) = none := by
      simp only [whole, hn, Option.bind_some]; split
      · rename_i e; exact absurd e (word_no k)
      · rfl
    rw [this]; simp [i28, h14, k]
  obtain ⟨w1, w2, w3⟩ := word_at k (by decide) L
  have e : whole ss env (t.drop i.toNat) = if (pieces m).length ≠ 1 then none else (env.lookup (14 :: m)).bind fun c => if c < 5 ∨ isE ss c = true then none else some (14 :: m, c, t.drop (t0 t i + 1).toNat) := by
    simp only [whole, hn, Option.bind_some]; rw [w3]; rfl
  rw [e]
  rcases ep : pieces m with _ | ⟨p, ps⟩
  · exact absurd ep (pieces_ne m)
  have S := scope_ok L hu (i := i + 1) (by omega) hm ep Sc hh
  simp only [i28, h14, k, beq_self_eq_true, ite_true, beq_iff_eq]
  generalize t202 16777216 t u (i + 1) h = l at S ⊢
  have none' : ∀ x : UInt64, x = 0 → (if x < 48 then (0 : UInt64) else if t311 u x < 3 then x else 0) = 0 := by rintro x rfl; rfl
  cases el : env.lookup p with
  | none =>
    have : (if ((p :: ps).length ≠ 1) then none else (env.lookup (14 :: m)).bind fun c => if c < 5 ∨ isE ss c = true then none else some (14 :: m, c, t.drop (t0 t i + 1).toNat)) = none := by
      by_cases hl : (p :: ps).length = 1
      · have := pieces_one hm (by rw [ep]; exact hl); rw [ep] at this; injection this with this _
        rw [← this, el]; simp
      · rw [ite_eq_left hl]
    rw [this]; simp only
    apply none'
    rw [el] at S; simp only at S
    split at S
    · obtain ⟨q, x, pt, S1, S2, -⟩ := S
      have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
      simp [S1, r2]
    · split at S
      · obtain ⟨S1, _, _, _, _, _, S2, -⟩ := S
        have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
        simp [S1, r2]
      · simp [S]
  | some c =>
    rw [el] at S; simp only at S; obtain ⟨-, q, x, pt, S1, S2, S3, S4⟩ := S
    have r1 := S2.rd hu 1 (by simp); have r2 := S2.rd hu 2 (by simp); have r3 := S2.rd hu 3 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r2 r3
    simp only [S1, ite_false, r1, r2, r3, ite_true]
    obtain ⟨j0, jl, ⟨j1, rfl⟩ | ⟨m', r', j1, j2, j3, rfl⟩⟩ := S4
    · have := pieces_one hm (by rw [ep]; rfl); rw [ep] at this; injection this with this _
      subst this
      have c48 : pt < 48 ↔ c < 5 := by rw [UInt64.lt_iff_toNat_lt]; exact (S3.pos Wd).2.2
      have c3 : t311 u pt < 3 ↔ ¬ isE ss c = true := by
        rw [t311_ok hu Wd (.inr S3), ← kd_e, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]; show _ < 3 ↔ ¬ 2 < _; omega
      simp only [List.length_singleton, ne_eq, not_true_eq_false, ite_false, el, Option.bind_some, j1, ite_true, c48, c3]
      by_cases a : c < 5
      · simp [a]
      by_cases b : isE ss c = true
      · simp [a, b]
      simp only [a, b, Bool.false_eq_true, or_self, ite_false, not_false_eq_true, ite_true]
      exact ⟨S3, by omega, by simpa using b, ⟨m, _, rfl, hm⟩, trivial, by omega, by omega⟩
    · have : (p :: pieces m').length ≠ 1 := by
        have := List.length_pos_iff.2 (pieces_ne m'); simp; exact pieces_ne m'
      simp only [this, ne_eq, not_false_eq_true, ite_true, j1, show ¬ ((1 : UInt64) = 0) by decide, ite_false]
      rfl
/-- the words of `let x := y ;` -/
theorem lets_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p x y : UInt64} {n n' : W} (hc : TyR P c p) (h5 : 5 ≤ c) (hE : isE ss c = false)
    (hn : ∃ m r, n = 14 :: m ∧ identTok (t.drop x.toNat) = some (m, r)) (hn' : ∃ m r, n' = 14 :: m ∧ identTok (t.drop y.toNat) = some (m, r)) (o : W) :
    i29 16777216 t u (bget u (p + 4)) (bget u (p + 5)) x y (if t311 u p = 0 then o else t26 (i30 t y (bget u (p + 1)) (t26 (i30 t x (bget u (p + 1)) (t26 o 2)) 9)) 13) = o ++ copy ss c n n' := by
  obtain ⟨q, z, k, a, b, a0, a1, a2, a3, r1, -, R, -⟩ := hc.trow Wd
  have w4 := r1.rd hu 4 (by simp); have w5 := r1.rd hu 5 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w4 w5
  rw [w4, w5, i29_eq ht hu Wd hn hn' _ _ _ _ _ (flds_len hu R) R]
  obtain ⟨s, hP, e, r, -⟩ := hc.en Wd h5
  obtain ⟨q, x', A, x0, N⟩ := Wd.nam _ _ _ hP e
  have x1 : bget u (p + 1) = x' := A.rd hu 1 (by simp)
  simp only [t311_ok hu Wd (.inr hc), kd0, copy, r, x1]
  cases hM : isM ss c with
  | false => simp
  | true => simp [i30_eq ht hn x0 N, i30_eq ht hn' x0 N, bpush]
/-! ### the state after a `let` -/
/-- the innermost part is an argument list -/
def topArg : List Fr → Bool | f :: _ => isArg f.k | [] => false
theorem inArgs_top (s : St) : inArgs s = topArg s.stk := by
  obtain ⟨env, stk, e, c, l⟩ := s
  rcases stk with _ | ⟨⟨k, _, _, _⟩, _⟩
  · rfl
  · cases k <;> rfl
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
/-- `t210` on a longer buffer -/
theorem goes_lift {w : W} (hw : w.length ≤ 10) (hu : (u ++ w).length < 33554000) {r env e l stk} (H : Stk t ss P ds (u ++ w) r env e l stk) {h ex cu i : UInt64} {s : St}
    (G : Goes t ss P ds (u ++ w) (t210 (u ++ w) r h ex cu i) s i) : Goes t ss P ds u (t210 (u ++ w) r h ex cu i) s i := by
  obtain ⟨q, g, a, b, p, h0, e0, c0, i0, A, -⟩ := H.top
  refine ⟨?_, G.2⟩
  rw [t210_eq hu A]; exact ⟨w ++ [q, g, a, b, p, h, ex, lb l, cu, i], by simp, by simp; omega⟩
theorem scope_cons (hu : u.length < 33554000) (h4 : 4 ≤ u.length) {h x p : UInt64} {n : W} {c : Nat} {env} (S : Scope t ss P ds u h env) (Nx : Nm t x n) (hc : codeOf ss n = none) (T : TyR P c p) :
    Scope t ss P ds (u ++ [h, x, 0, p]) (UInt64.ofNat u.length) ((n, c) :: env) := by
  have le := S.le h4
  have z : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
  obtain ⟨l, g, C, L, G⟩ := S.app [h, x, 0, p]
  refine ⟨(n, _) :: l, g, ?_, .cons (at_last z) T hc L, G⟩
  exact .cons (by omega) (by omega) (At.left (b := [0, p]) (at_last z)) Nx C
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
end TypSound

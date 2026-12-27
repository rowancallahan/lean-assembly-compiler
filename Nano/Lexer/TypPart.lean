/- Nano/Lexer/TypPart: the open parts of an expression in the types stage, and the steps all cases share: a field's value (`t214`),
`x :=` (`t213`), a new part (`t209`), a part again (`t210`), a complete operand (`t212` against `TypSpec.done`). -/
import Nano.Lexer.TypFld
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### values of variables and fields -/
theorem ident_last {l m r : W} (h : identTok l = some (m, r)) : m.dropLast ++ [0] = m := by
  induction l using identTok.induct generalizing m r with
  | case1 => simp [identTok] at h; rw [← h.1]; rfl
  | case2 b l ih =>
    rcases ident_cases h with ⟨_, h⟩ | ⟨b', l', m', h2, rfl, h3⟩
    · simp at h
    · injection h2 with _ h2; injection h2 with h2 h4; subst h2 h4
      rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (ident_ne h3), List.cons_append, List.cons_append, ih h3]
  | case3 l h1 h2 => unfold identTok at h; split at h <;> simp_all
theorem ident_mem {l m r : W} (h : identTok l = some (m, r)) : ∀ w ∈ m, w ∈ l := by
  induction l using identTok.induct generalizing m r with
  | case1 => simp [identTok] at h; rw [← h.1]; simp
  | case2 b l ih =>
    rcases ident_cases h with ⟨_, h⟩ | ⟨b', l', m', h2, rfl, h3⟩
    · simp at h
    · injection h2 with _ h2; injection h2 with h2 h4; subst h2 h4
      intro w hw; simp only [List.mem_cons] at hw ⊢; exact hw.imp id (·.imp id (ih h3 w))
  | case3 l h1 h2 => unfold identTok at h; split at h <;> simp_all
/-- every word of the text is a byte (256 is the code of a hole), and the first one is 0 -/
def Txt (t : Buf) : Prop := t.length < 16777216 ∧ (∀ w ∈ t, w.toNat < 256) ∧ t.getD 0 0 = 0

/-- a name with its 14 -/
def Nam (n : W) : Prop := ∃ m, n = 14 :: m ∧ m ≠ [] ∧ m.dropLast ++ [0] = m ∧ ∀ w ∈ m, w ≠ 256
theorem nam_of (ht : Txt t) {i : UInt64} {m r : W} (h : identTok (t.drop i.toNat) = some (m, r)) : Nam (14 :: m) :=
  ⟨m, rfl, ident_ne h, ident_last h, fun w hw e => by have := ht.2.1 w (List.mem_of_mem_drop (ident_mem h w hw)); rw [e] at this; exact absurd this (by decide)⟩
theorem Nm.nam (ht : Txt t) {x n} (h : Nm t x n) : Nam n := by obtain ⟨m, r, rfl, h, -⟩ := h; exact nam_of ht h

theorem fill_id {T : W} (h : ∀ w ∈ T, w ≠ 256) (w : W) : fill w T = T := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    have := ih fun w hw => h w (by simp [hw])
    simp only [fill] at this ⊢; rw [List.flatMap_cons, this, ite_eq_right (h a (by simp))]; rfl
theorem fill_app (w a b : W) : fill w (a ++ b) = fill w a ++ fill w b := by simp [fill]
theorem fill_fill (a b : W) (T : W) : fill a (fill b T) = fill (fill a b) T := by
  induction T with
  | nil => rfl
  | cons k T ih =>
    have e : ∀ w, fill w (k :: T) = fill w [k] ++ fill w T := fun w => fill_app w [k] T
    rw [e, fill_app, ih, e (fill a b)]; congr 1
    by_cases c : k = 256 <;> simp [fill, c]

theorem valW_eq {c : Nat} {n : W} (hn : Nam n) : valW ss c n = fill (hole n none) (valT ss c) := by
  unfold valW valT; cases row ss c with
  | some s => exact sub_eq _ _
  | none =>
    obtain ⟨m, rfl, h1, h2, h3⟩ := hn
    simp [fill, hole, suf, H, List.dropLast_cons_of_ne_nil h1, h2]
theorem splitW_eq (c : Nat) (n : W) : splitW ss c n = fill (hole n none) (splT ss c) := by
  unfold splitW splT; cases row ss c with
  | some s => exact sub_eq _ _
  | none => rfl
theorem dot_hole {x : W} (hx : Nam x) : (dot x).dropLast = [H] ++ suf (some x) ∧ (dot x).dropLast ++ [0] = dot x := by
  obtain ⟨m, rfl, h1, h2, h3⟩ := hx
  have e : (dot (14 :: m)).dropLast = [H, 1, 46] ++ m.dropLast := by
    simp [dot, List.dropLast_cons_of_ne_nil h1]
  refine ⟨by rw [e]; simp [suf], ?_⟩
  rw [e, List.append_assoc, h2]; simp [dot]
/-- the value of field `x` (of type `c`) of the variable `p`: its template with `p.x` in the holes -/
theorem fldval {c : Nat} {x p : W} (hx : Nam x) : sub p (valW ss c (dot x)) = fill (hole p (some x)) (valT ss c) := by
  obtain ⟨d1, d2⟩ := dot_hole hx
  have e : fill (hole p none) (hole (dot x) none) = hole p (some x) := by
    obtain ⟨m, rfl, h1, h2, h3⟩ := hx
    simp only [hole, d1, suf, List.append_nil, fill_app]
    rw [fill_id (T := (List.drop 1 (14 :: m)).dropLast) (fun w hw => h3 w (List.dropLast_subset _ (by simpa using hw)))]
    simp [fill, H]
  rw [sub_eq]
  unfold valW valT; cases row ss c with
  | some s => simp only; rw [sub_eq, fill_fill, e]
  | none =>
    simp only
    have : dot x = fill (hole (dot x) none) [H, 0] := by simp only [hole, suf, List.append_nil]; simp only [fill, H]; simpa using d2.symm
    rw [this, fill_fill, e]

/-- `t214`: the values of fields of the variable at `i` -/
theorem t214_eq (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {i : UInt64} {n : W} (hn : ∃ m r, n = 14 :: m ∧ identTok (t.drop i.toNat) = some (m, r))
    (z : UInt64) : ∀ (l : List Fld) (k : Nat) (a b : UInt64) (o : W), l.length < k → Rows (FldR t ss P) u a b l →
    t214 k t u a b i z o = o ++ l.flatMap fun f => if z = 1 then [15] ++ sub n f.val else sub n f.val ++ [15]
  | [], k + 1, a, b, o, _, H => by cases H; simp [t214]
  | _, 0, _, _, _, h, _ => by omega
  | f :: l, k + 1, a, b, o, hk, H => by
    have L := H.lt hu
    cases H with | cons h1 h2 h3 =>
    rename_i x c
    obtain ⟨h0, hx, hc, hv⟩ := h2
    obtain ⟨q, x', k', a', b', a0, a1, a2, a3, r1, -, -, -, r2, -, -, r3, r4, r5⟩ := hc.trow Wd
    have hl : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp only [List.length_cons] at L; omega
    have w0 := h1.rd0 (by simp); have w1 := h1.rd hu 1 (by simp); have w7 := r1.rd hu 7 (by simp); have w8 := r1.rd hu 8 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w0 w1 w7 w8
    simp only [t214, hl, ite_true, w0, w1, w7, w8]
    have e : ∀ o', t208 16777216 t u a1 a2 i x o' = o' ++ sub n f.val := fun o' => by
      rw [t208_eq ht.1 hu hn (s := some f.name) ⟨h0, hx⟩ _ _ _ _ _ (by omega) r2 r3, hv, fldval (hx.nam ht)]
    rw [e, t214_eq ht hu Wd hn z l k (a + 2) b _ (by simp at hk; omega) h3]
    by_cases hz : z = 1 <;> simp [hz, bpush]

/-! ### the open parts -/
/-- `a` is the row of the type `c`, `b` that of its field `i` -/
def CurF (t : Buf) (ss : List S) (P : List UInt64) (u : Buf) (c i : Nat) (a b : UInt64) : Prop := TyR P c a ∧ ∃ q x k v fs fe f y w,
  At u a.toNat [q, x, k, v, fs, fe] ∧ (flds ss c)[i]? = some f ∧ b.toNat = fs.toNat + 2 * i ∧ At u b.toNat [y, w] ∧ TyR P f.ty w ∧
  Rows (FldR t ss P) u (b + 2) fe ((flds ss c).drop (i + 1))
/-- the number of constructors -/
def nc (ss : List S) (c : Nat) : Nat := match row ss c with | some s => s.ctrs.length | none => 0
/-- the bits of `m` are the constructors `l` of an enum with `N` -/
def MaskR (m : UInt64) (l : List Nat) (N : Nat) : Prop := (∀ k, m.toNat.testBit k = l.contains k) ∧ ∀ k ∈ l, k < N
/-- what the row of the part `k` says -/
def KR (t : Buf) (ss : List S) (P : List UInt64) (u : Buf) : K → UInt64 → UInt64 → UInt64 → UInt64 → Prop
  | .body, g, _, _, _ => g = 1
  | .letv x m, g, a, b, _ => g = 2 ∧ Nm t a x ∧ codeOf ss x = none ∧ m ≤ 2 ∧ b = UInt64.ofNat m
  | .arm c seen ty, g, a, b, p => g = 12 ∧ TyR P c a ∧ isE ss c = true ∧ MaskR b seen (nc ss c) ∧ ExR P ty p
  | .letp x y, g, a, b, _ => g = 3 ∧ (Nm t a x ∧ codeOf ss x = none) ∧ Nm t b y ∧ codeOf ss y = none
  | .cond, g, _, _, _ => g = 4
  | .thn, g, _, _, _ => g = 5
  | .els c, g, a, _, _ => g = 6 ∧ TyR P c a
  | .par, g, _, _, _ => g = 7
  | .args ps res mk, g, a, b, p => g = 8 ∧ ps ≠ [] ∧ p = (if mk then 1 else 0) ∧
      ∃ q x k v fs fe, At u a.toNat [q, x, k, v, fs, fe] ∧ TyR P res v ∧ Rows (ParR P) u b fe ps
  | .anon c i, g, a, b, p => g = 9 ∧ p = 0 ∧ CurF t ss P u c i a b
  | .recd c i, g, a, b, p => g = 10 ∧ p = 0 ∧ CurF t ss P u c i a b
  | .wth c i q, g, a, b, p => g = 11 ∧ (∃ m r, q = 14 :: m ∧ identTok (t.drop p.toNat) = some (m, r)) ∧ CurF t ss P u c i a b
/-- the frame is an argument list -/
def isArg : K → Bool
  | .args .. => true
  | _ => false
def lb (l : Nat) : UInt64 := if l = 0 then 0 else if l = 1 then 1 else 2
/-- the open parts from the row `r` on; `env e l`: names, expected type and flag of the innermost one -/
inductive Stk (t : Buf) (ss : List S) (P : List UInt64) (ds : List D) (u : Buf) : UInt64 → List (W × Nat) → Nat → Nat → List Fr → Prop
  | body {r q a b p h ex cu i env e l f} : At u r.toNat [q, 1, a, b, p, h, ex, lb l, cu, i] → Scope t ss P ds u h env → h.toNat < 33554432 →
      ExR P e ex → f.k = .body → f.n ≤ env.length → Stk t ss P ds u r env e l [f]
  | part {r r' g a b p h ex cu i env e l f stk} : At u r.toNat [r', g, a, b, p, h, ex, lb l, cu, i] → KR t ss P u f.k g a b p →
      Scope t ss P ds u h env → h.toNat < 33554432 → ExR P e ex → f.n ≤ env.length → f.k ≠ .body → (isArg f.k = true → env.length = f.n ∧ e = 0) →
      Stk t ss P ds u r' (env.drop (env.length - f.n)) f.e f.l stk → Stk t ss P ds u r env e l (f :: stk)

theorem KR.app {k g a b p} (h : KR t ss P u k g a b p) (w : W) : KR t ss P (u ++ w) k g a b p := by
  have C : ∀ {c i a b}, CurF t ss P u c i a b → CurF t ss P (u ++ w) c i a b := by
    rintro c i a b ⟨h, q, x, k, v, fs, fe, f, y, z, h1, h2, h3, h4, h5, h6⟩
    exact ⟨h, q, x, k, v, fs, fe, f, y, z, h1.app w, h2, h3, h4.app w, h5, h6.app w⟩
  cases k <;> simp only [KR] at h ⊢ <;> first
    | exact h
    | exact ⟨h.1, h.2.1, C h.2.2⟩
    | (obtain ⟨h1, h2, h3, q, x, k, v, fs, fe, h4, h5, h6⟩ := h; exact ⟨h1, h2, h3, q, x, k, v, fs, fe, h4.app w, h5, h6.app w⟩)
theorem Stk.app {r env e l stk} (H : Stk t ss P ds u r env e l stk) (w : W) : Stk t ss P ds (u ++ w) r env e l stk := by
  induction H with
  | body a b c d e f => exact .body (a.app w) (b.app w) c d e f
  | part a b c d e f g ga _ ih => exact .part (a.app w) (b.app w) (c.app w) d e f g ga ih
/-- the row of the innermost part -/
theorem Stk.top {r env e l stk} (H : Stk t ss P ds u r env e l stk) : ∃ q g a b p h ex cu i,
    At u r.toNat [q, g, a, b, p, h, ex, lb l, cu, i] ∧ Scope t ss P ds u h env ∧ h.toNat < 33554432 ∧ ExR P e ex := by
  cases H with
  | body a b c d => exact ⟨_, _, _, _, _, _, _, _, _, a, b, c, d⟩
  | part a _ b c d => exact ⟨_, _, _, _, _, _, _, _, _, a, b, c, d⟩

/-- **the buffer `u` is the state `s`** of the rules, at the position `i` of the text (0: the code has rejected) -/
def Rep (t : Buf) (ss : List S) (P : List UInt64) (ds : List D) (u : Buf) (s : St) (i : UInt64) : Prop :=
  10 ≤ u.length ∧ ∃ r cu, r.toNat = u.length - 10 ∧ Stk t ss P ds u r s.env s.e s.l s.stk ∧ ExR P s.c cu ∧ At u (r.toNat + 8) [cu, i]
/-- what a step gives: more words in `u`, and unless its position is 0 the state `s` there -/
def Goes (t : Buf) (ss : List S) (P : List UInt64) (ds : List D) (u u' : Buf) (s : St) (i : UInt64) : Prop :=
  (∃ w, u' = u ++ w ∧ w.length ≤ 20) ∧ (∃ v, u' = v ++ [i]) ∧ (i ≠ 0 → Rep t ss P ds u' s i)

theorem t205_eq (u : Buf) (h x k c : UInt64) : t205 u h x k c = u ++ [h, x, k, c] := by simp [t205, bpush]
theorem ofn {u : Buf} (hu : u.length < 33554432) : (bsize u).toNat = u.length := by simp [bsize]; omega

/-- `t209`: a new part inside the one of the row `r` -/
theorem t209_eq (hu : u.length < 33554432) {r env e l stk} (H : Stk t ss P ds u r env e l stk) (g a b p ex cl i : UInt64) :
    ∃ h, Scope t ss P ds u h env ∧ h.toNat < 33554432 ∧ t209 u r g a b p ex cl i = u ++ [r, g, a, b, p, h, ex, cl, 0, i] := by
  obtain ⟨_, _, _, _, _, h, _, _, _, A, B, C, -⟩ := H.top
  have r5 := A.rd hu 5 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r5
  exact ⟨h, B, C, by simp [t209, t205_eq, r5, bpush]⟩
/-- `t210`: the part of the row `r` again -/
theorem t210_eq (hu : u.length < 33554000) {r : UInt64} {q g a b p h0 e0 l0 c0 i0 : UInt64} (A : At u r.toNat [q, g, a, b, p, h0, e0, l0, c0, i0])
    (h ex cu i : UInt64) : t210 u r h ex cu i = u ++ [q, g, a, b, p, h, ex, l0, cu, i] := by
  have r7 := A.rd (by omega) 7 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r7
  have r0 := A.rd (by omega) 0 (by simp);
  have r1 := A.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1
  have r2 := A.rd (by omega) 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
  have r3 := A.rd (by omega) 3 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r3
  have r4 := A.rd (by omega) 4 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r4
  have r0' : bget u r = q := by simpa using r0
  simp [t210, r7, r0', r1, r2, r3, r4, t205_eq, bpush]
end TypSound

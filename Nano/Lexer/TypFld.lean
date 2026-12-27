/- Nano/Lexer/TypFld: fields, paths, names that may be bound, and the words written for them (`t203` to `t216`, Typ.lean). -/
import Nano.Lexer.TypRep
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem Rows.lt {α} {R : α → UInt64 → UInt64 → Prop} {a b l} (hu : u.length < 33554432) (H : Rows R u a b l) :
    b.toNat = a.toNat + 2 * l.length ∧ (l ≠ [] → b.toNat ≤ u.length) := by
  induction H with
  | nil => simp
  | cons h1 h2 h3 ih =>
    rename_i l
    have := h1.lt; simp only [List.length_cons, List.length_nil] at this ⊢
    rw [toU (by simp; omega)] at ih; simp only [UInt64.reduceToNat] at ih
    refine ⟨by omega, fun _ => ?_⟩
    rcases l with _ | ⟨f, l⟩
    · simp at ih; omega
    · exact ih.2 (by simp)

theorem t200_ge (ht : t.length < 16777216) : ∀ (n : Nat) (i b : UInt64), t200 n t i b = 0 ∨ i.toNat ≤ (t200 n t i b).toNat
  | 0, _, _ => .inl rfl
  | n + 1, i, b => by
    simp only [t200]
    split
    · split
      · exact .inr (Nat.le_refl _)
      · split
        · exact .inr (Nat.le_refl _)
        · exact .inl rfl
    · split
      · exact .inl rfl
      · rename_i h; split
        · have hi : i.toNat < t.length := by
            rcases Nat.lt_or_ge i.toNat t.length with h' | h'
            · exact h'
            · rw [BufL.bget_eq_getD, getD_none h'] at h; simp at h
          have := t200_ge ht n (i + 2) (b + 2); rw [show (i + 2).toNat = i.toNat + 2 from add2 (by omega)] at this
          exact this.imp id (by omega)
        · exact .inl rfl

/-- `t203`: the row (a field, a constructor) named by the piece at `i` -/
theorem t203_gen {α : Type} {R : α → UInt64 → UInt64 → Prop} {key : α → W} (hR : ∀ f x p, R f x p → Nm t x (key f)) (ht : t.length < 16777216) (hu : u.length < 33554432) {i : UInt64} {m r p : W} {ps : List W} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (hp : pieces m = p :: ps) :
    ∀ (l : List α) (n : Nat) (a b : UInt64), l.length < n → 0 < a.toNat → Rows R u a b l →
      match l.findIdx? (fun f => key f == p) with
      | none => t203 n t u i a b = 0
      | some k => ∃ f x q, l[k]? = some f ∧ t203 n t u i a b ≠ 0 ∧ (t203 n t u i a b).toNat = a.toNat + 2 * k ∧ At u (t203 n t u i a b).toNat [x, q] ∧
          R f x q ∧ PathAt t (t200 16777216 t i x) ps
  | [], n + 1, a, b, _, _, H' => by cases H'; simp [t203]
  | _, 0, _, _, hn, _, _ => by omega
  | f :: l, n + 1, a, b, hn, ha, H' => by
    have L := H'.lt hu
    cases H' with | cons h1 h2 h3 =>
    rename_i x q
    have h4 := h2
    obtain ⟨mb, rb, N0, N1, N2⟩ := hR _ _ _ h2
    rw [N0] at N2
    have T := t200_ok ht 16777216 i x m r mb rb (by omega) hi H N1 N2
    have r0 := h1.rd0 (by simp); simp only [List.getD_cons_zero] at r0
    have hab : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp only [List.length_cons] at L; omega
    have a0 : a ≠ 0 := by intro e; rw [e] at ha; simp at ha
    simp only [t203, hab, ite_true, r0, beq_iff_eq, List.findIdx?_cons, N0]
    by_cases hz : t200 16777216 t i x = 0
    · rw [ite_eq_left hz] at T
      have ne : ¬ (14 :: mb = p) := by intro e; exact T ps (by rw [hp, e])
      simp only [hz, ite_true, ne, ite_false]
      have a2 : (a + 2).toNat = a.toNat + 2 := by
        have := h1.lt; simp only [List.length_cons, List.length_nil] at this; rw [toU (by simp; omega)]; rfl
      have IH := t203_gen hR ht hu hi H hp l n (a + 2) b (by simp at hn; omega) (by omega) h3
      cases e : l.findIdx? (fun f => key f == p) with
      | none => rw [e] at IH; simpa using IH
      | some k =>
        rw [e] at IH; obtain ⟨f', x', q', i1, i2, i3, i4⟩ := IH
        simp only [Option.map_some]
        exact ⟨f', x', q', by simpa using i1, i2, by omega, i4⟩
    · rw [ite_eq_right hz] at T
      obtain ⟨ps', T1, T2⟩ := T
      rw [hp] at T1; injection T1 with T1 T3; subst T1 T3
      simp only [hz, ite_false, ite_true]
      exact ⟨f, x, q, rfl, a0, by omega, h1, h4, T2⟩

/-- `t203`: the field named by the piece at `i` -/
theorem t203_ok (ht : t.length < 16777216) (hu : u.length < 33554432) {i : UInt64} {m r p : W} {ps : List W} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (hp : pieces m = p :: ps) (l : List Fld) (n : Nat) (a b : UInt64) (hn : l.length < n) (ha : 0 < a.toNat) (H' : Rows (FldR t ss P) u a b l) :
      match l.findIdx? (fun f => f.name == p) with
      | none => t203 n t u i a b = 0
      | some k => ∃ f x q, l[k]? = some f ∧ t203 n t u i a b ≠ 0 ∧ (t203 n t u i a b).toNat = a.toNat + 2 * k ∧ At u (t203 n t u i a b).toNat [x, q] ∧
          TyR P f.ty q ∧ PathAt t (t200 16777216 t i x) ps := by
  have T := t203_gen (key := Fld.name) (fun _ _ _ h => h.2.1) ht hu hi H hp l n a b hn ha H'
  split at T
  · exact T
  · obtain ⟨f, x, q, h1, h2, h3, h4, h5, h6⟩ := T; exact ⟨f, x, q, h1, h2, h3, h4, h5.2.2.1, h6⟩

theorem flds_len (hu : u.length < 33554432) {c a b} (H : Rows (FldR t ss P) u a b (flds ss c)) :
    (flds ss c).length < 16777216 := by
  have := H.lt hu
  by_cases h : flds ss c = []
  · rw [h]; simp
  · have := this.2 h; omega

theorem fld_eq {c : Nat} {x : W} : fld ss c x = ((flds ss c).findIdx? fun f => f.name == x).bind fun i => ((flds ss c)[i]?).map fun f => (i, f) := by
  unfold fld flds; cases row ss c <;> simp

/-- **a field of a type**, named by the piece at `i` -/
theorem fld_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {i : UInt64} {m r p : W} {ps : List W} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (hp : pieces m = p :: ps) {c cp} (hc : TyR P c cp) :
    let v := t203 16777216 t u i (bget u (cp + 4)) (bget u (cp + 5))
    match fld ss c p with
    | none => v = 0
    | some (k, f) => ∃ x q, (flds ss c)[k]? = some f ∧ v ≠ 0 ∧ v.toNat = (bget u (cp + 4)).toNat + 2 * k ∧ At u v.toNat [x, q] ∧ TyR P f.ty q ∧
        PathAt t (t200 16777216 t i x) ps := by
  obtain ⟨q, x, k, a, b, a0, a1, a2, a3, h1, ha, h2, -⟩ := hc.trow Wd
  have r4 := h1.rd hu 4 (by simp); have r5 := h1.rd hu 5 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r4 r5
  simp only [r4, r5, fld_eq]
  have F := flds_len hu h2
  have T := t203_ok ht hu hi H hp _ 16777216 a b F (by omega) h2
  split at T
  · rename_i e; simp only [e, Option.bind_none]; exact T
  · rename_i e; obtain ⟨f, x, q, T1, T2⟩ := T
    simp only [e, Option.bind_some, T1, Option.map_some]; exact ⟨x, q, trivial, T2⟩

/-- `t206`: the type of a path -/
theorem t206_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) : ∀ (n : Nat) (c : Nat) (cp j : UInt64) (ps : List W),
    t.length - j.toNat < n → TyR P c cp → PathAt t j ps →
    match path ss c ps with
    | none => t206 n t u cp j = 0
    | some c' => TyR P c' (t206 n t u cp j)
  | 0, _, _, _, _, hn, _, h => by have := h.2.1; omega
  | n + 1, c, cp, j, ps, hn, hc, ⟨j0, jl, h⟩ => by
    rcases h with ⟨h1, rfl⟩ | ⟨m, r, h1, h2, h3, rfl⟩
    · simp only [path, t206, h1, beq_self_eq_true, ite_true]; exact hc
    · have j2 : (j + 2).toNat = j.toNat + 2 := add2 (by omega)
      rcases e : pieces m with _ | ⟨p, ps⟩
      · exact absurd e (pieces_ne m)
      have F := fld_ok ht hu Wd (i := j + 2) (by omega) h3 e hc
      simp only [path, t206, h1, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
      simp only at F
      cases ef : fld ss c p with
      | none => rw [ef] at F; simp only at F; simp [F]
      | some kf =>
        obtain ⟨k, f⟩ := kf
        rw [ef] at F; simp only at F; obtain ⟨x, q, F1, F2, F3, F4, F5, F6⟩ := F
        generalize t203 16777216 t u (j + 2) (bget u (cp + 4)) (bget u (cp + 5)) = v at F2 F3 F4 ⊢
        have v0 := F4.rd0 (by simp); have v1 := F4.rd hu 1 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v0 v1
        simp only [beq_iff_eq, F2, ite_false, v0, v1, Option.bind_some]
        have mono := (t200_ge ht 16777216 (j + 2) x).resolve_left (by intro e; rw [e] at F6; exact absurd F6.1 (by simp))
        exact t206_ok ht hu Wd n f.ty q _ ps (by omega) F5 F6

/-- `t216`: the type of a name that starts with a local -/
theorem t216_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {i h : UInt64} {m r : W} {env} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432) :
    match local? ss env (14 :: m) with
    | some c => ∃ p, TyR P c p ∧ t216 t u h i = p + 1
    | none => (t216 t u h i = 1 ∧ ∀ p ps, pieces m = p :: ps → (env.lookup p).isSome = true) ∨ (t216 t u h i = 0 ∧ ∀ p ps, pieces m = p :: ps → env.lookup p = none) := by
  rcases e : pieces m with _ | ⟨p, ps⟩
  · exact absurd e (pieces_ne m)
  have S := scope_ok ht hu hi H e Sc hh
  simp only [local?, List.tail_cons, e, t216]
  generalize t202 16777216 t u i h = l at S ⊢
  cases el : env.lookup p with
  | some c =>
    rw [el] at S; simp only at S; obtain ⟨-, q, x, pt, S1, S2, S3, S4⟩ := S
    have r1 := S2.rd hu 1 (by simp); have r2 := S2.rd hu 2 (by simp); have r3 := S2.rd hu 3 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r2 r3
    simp only [beq_iff_eq, S1, ite_false, r1, r2, r3, ite_true, Option.bind_some]
    have T := t206_ok ht hu Wd 16777216 c pt _ ps (by have := S4.2.1; omega) S3 S4
    split at T
    · rename_i e; rw [e]; exact .inl ⟨by rw [T]; rfl, fun p' ps' h => by injection h with h; subst h; rw [el]; rfl⟩
    · rename_i e; rw [e]; exact ⟨_, T, rfl⟩
  | none =>
    rw [el] at S; simp only at S; simp only [Option.bind_none]
    right
    have r0 : (if (l == 0) = true then 0 else if (bget u (l + 2) == 0) = true then
        t206 16777216 t u (bget u (l + 3)) (t200 16777216 t i (bget u (l + 1))) + 1 else 0) = 0 := by
      split at S
      · obtain ⟨q, x, pt, S1, S2, -⟩ := S
        have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
        simp [S1, r2]
      · split at S
        · obtain ⟨S1, _, _, _, _, _, S2, -⟩ := S
          have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
          simp [S1, r2]
        · simp [S]
    exact ⟨r0, fun p' ps' h => by injection h with h; subst h; exact el⟩

/-- `t211`: the name may be bound -/
theorem t211_ok (ht : t.length < 16777216) (hu : u.length < 33554432) {i h : UInt64} {m r : W} {env} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432) :
    t211 t u h i = if okVar ss (14 :: m) then 1 else 0 := by
  rcases e : pieces m with _ | ⟨p, ps⟩
  · exact absurd e (pieces_ne m)
  have S := scope_ok ht hu hi H e Sc hh
  have T := t201_ok ht 16777216 i m r (by omega) H
  simp only [okVar, List.tail_cons, t211, T]
  by_cases h1 : (pieces m).length = 1
  · have ep := pieces_one H h1
    rw [ep] at e; injection e with e _; subst e
    simp only [h1, ite_true, beq_self_eq_true, Bool.and_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
    generalize t202 16777216 t u i h = l at S ⊢
    split at S
    · obtain ⟨S0, q, x, pt, S1, S2, -⟩ := S
      have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
      simp [S1, r2, S0]
    · split at S
      · rename_i e; obtain ⟨q, x, pt, S1, S2, -⟩ := S
        have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
        simp [S1, r2, e]
      · rename_i e; split at S
        · obtain ⟨S1, _, _, _, _, _, S2, -⟩ := S
          have r2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r2
          simp [S1, r2, e]
        · simp [S, e]
  · simp [h1]

/-! ### writing names and templates -/
theorem ident_ne {l m r : W} (h : identTok l = some (m, r)) : m ≠ [] := by
  rcases ident_cases h with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> simp
/-- `t207`: the characters of a name -/
theorem t207_eq (ht : t.length < 16777216) : ∀ (n : Nat) (i : UInt64) (m r o : W), t.length - i.toNat < n →
    identTok (t.drop i.toNat) = some (m, r) → t207 n t i o = o ++ m.dropLast
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, i, m, r, o, hn, H => by
    obtain ⟨li, C⟩ := name_cases ht H
    simp only [t207]
    rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
    · simp [i0]
    · have ne := ident_ne i5
      simp only [i1, i2, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
      rw [t207_eq ht n (i + 2) m' r _ (by omega) i5, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil ne]; simp [bpush]

/-- the words that fill a hole: the name at `i` with the field at `x`, if there is one -/
def suf : Option W → W
  | none => []
  | some x => [1, 46] ++ (x.drop 1).dropLast
def hole (n : W) (x : Option W) : W := n.dropLast ++ suf x
def Suf (t : Buf) (x : UInt64) (o : Option W) : Prop := match o with | none => x = 0 | some n => x ≠ 0 ∧ Nm t x n
theorem t204_eq (ht : t.length < 16777216) {x : UInt64} {s : Option W} (h : Suf t x s) (o : W) :
    t204 t x o = o ++ suf s := by
  cases s with
  | none => simp only [Suf] at h; simp [h, t204, suf]
  | some n =>
    obtain ⟨h0, m, r, rfl, h, -⟩ := h
    simp [t204, h0, t207_eq ht 16777216 x m r _ (by omega) h, bpush, suf]

/-- a template whose holes are filled with `w` -/
def fill (w T : W) : W := T.flatMap fun k => if k = 256 then w else [k]
theorem at_tail {u : Buf} {a : UInt64} {w : UInt64} {T : W} (h : At u a.toNat (w :: T)) (hu : u.length < 33554432) :
    (a + 1).toNat = a.toNat + 1 ∧ At u (a + 1).toNat T ∧ bget u a = w := by
  have := h.lt; simp only [List.length_cons] at this
  have e : (a + 1).toNat = a.toNat + 1 := by rw [toU (by simp; omega)]; rfl
  exact ⟨e, by rw [e]; exact At.right (a := [w]) h, by simpa using h.rd0 (by simp)⟩
/-- `t208`: a template for a variable, or for a field of it -/
theorem t208_eq (ht : t.length < 16777216) (hu : u.length < 33554432) {i x : UInt64} {n : W} {s : Option W} (hn : ∃ m r, n = 14 :: m ∧ identTok (t.drop i.toNat) = some (m, r))
    (hs : Suf t x s) : ∀ (T : W) (k : Nat) (a b : UInt64) (o : W), T.length < k → At u a.toNat T → b.toNat = a.toNat + T.length →
    t208 k t u a b i x o = o ++ fill (hole n s) T
  | [], k + 1, a, b, o, _, _, h => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega
    simp [t208, this, fill]
  | _, 0, _, _, _, h, _, _ => by omega
  | w :: T, k + 1, a, b, o, hk, A, h => by
    obtain ⟨e1, A', r0⟩ := at_tail A hu
    simp only [List.length_cons] at h hk
    have hl : a < b := UInt64.lt_iff_toNat_lt.2 (by omega)
    simp only [t208, hl, ite_true, r0]
    rw [t208_eq ht hu hn hs T k (a + 1) b _ (by omega) A' (by omega)]
    obtain ⟨m, r, rfl, N⟩ := hn
    by_cases c : w = 256
    · subst c
      simp [t204_eq ht hs, t207_eq ht 16777216 i m r _ (by omega) N, fill, hole, bpush, List.dropLast_cons_of_ne_nil (ident_ne N)]
    · simp [c, fill, bpush]
/-- `t244`: a template again, with a field in its holes -/
theorem t244_eq (ht : t.length < 16777216) {x : UInt64} {s : Option W} (hs : Suf t x s) : ∀ (T : W) (k : Nat) (u : Buf) (a b : UInt64), T.length < k →
    At u a.toNat T → b.toNat = a.toNat + T.length → (∀ T' w, T = T' ++ w → (u ++ fill (hole [H, 0] s) T').length < 33554432) →
    t244 k t a b x u = u ++ fill (hole [H, 0] s) T
  | [], k + 1, u, a, b, _, _, h, _ => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega
    simp [t244, this, fill]
  | _, 0, _, _, _, h, _, _, _ => by omega
  | w :: T, k + 1, u, a, b, hk, A, h, hu => by
    obtain ⟨e1, A', r0⟩ := at_tail A (by simpa [fill] using hu [] _ rfl)
    simp only [List.length_cons] at h hk
    have hl : a < b := UInt64.lt_iff_toNat_lt.2 (by omega)
    simp only [t244, hl, ite_true, r0]
    have e : (if (w == 256) = true then t204 t x (bpush u 256) else bpush u w) = u ++ fill (hole [H, 0] s) [w] := by
      by_cases c : w = 256
      · subst c; simp [t204_eq ht hs, fill, hole, bpush, H]
      · simp [c, fill, bpush]
    rw [e, t244_eq ht hs T k _ (a + 1) b (by omega) (A'.app _) (by omega) ?_]
    · simp [fill]
    · intro T' w' e; have := hu (w :: T') w' (by rw [e]; rfl); simpa [fill] using this
theorem sub_eq (n T : W) : sub n T = fill (hole n none) T := by simp only [sub, fill, hole, suf, List.append_nil]; rfl
end TypSound

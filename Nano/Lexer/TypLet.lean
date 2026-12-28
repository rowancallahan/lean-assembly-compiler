/- Nano/Lexer/TypLet: `let` where an operand must come (`t215`), types (`t231` to `t233`). -/
import Nano.Lexer.TypPar
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### types -/
/-- `t231`: the words of a type without a structure -/
theorem t231_ok (ht : t.length < 16777216) : ∀ (n : Nat) (i d : UInt64) (dn : Nat), t.length - i.toNat < n → i.toNat ≤ t.length → d.toNat = dn → dn ≤ i.toNat →
    i.toNat ≤ (t231 n t i d).toNat ∧ (t231 n t i d).toNat ≤ t.length ∧ plainTy dn (t.drop i.toNat) = (slice t i.toNat (t231 n t i d).toNat, t.drop (t231 n t i d).toNat)
  | 0, _, _, _, hn, _, _, _ => by omega
  | n + 1, i, d, dn, hn, hi, hd, hb => by
    have stop : ∀ r, r = i → plainTy dn (t.drop i.toNat) = ([], t.drop i.toNat) →
        i.toNat ≤ r.toNat ∧ r.toNat ≤ t.length ∧ plainTy dn (t.drop i.toNat) = (slice t i.toNat r.toNat, t.drop r.toNat) := by
      rintro r rfl h; exact ⟨Nat.le_refl _, hi, by rw [h]; simp [slice]⟩
    rcases Nat.lt_or_ge i.toNat t.length with hl | hl
    · have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
      have D : t.drop i.toNat = bget t i :: t.drop (i + 1).toNat := by rw [e1, drop_cons' hl, BufL.bget_eq_getD]
      have go : ∀ (d' : UInt64) (dn' : Nat), d'.toNat = dn' → dn' ≤ i.toNat + 1 →
          plainTy dn (t.drop i.toNat) = (bget t i :: (plainTy dn' (t.drop (i + 1).toNat)).1, (plainTy dn' (t.drop (i + 1).toNat)).2) →
          i.toNat ≤ (t231 n t (i + 1) d').toNat ∧ (t231 n t (i + 1) d').toNat ≤ t.length ∧
          plainTy dn (t.drop i.toNat) = (slice t i.toNat (t231 n t (i + 1) d').toNat, t.drop (t231 n t (i + 1) d').toNat) := by
        intro d' dn' h1 h2 h3
        obtain ⟨a1, a2, a3⟩ := t231_ok ht n (i + 1) d' dn' (by omega) (by omega) h1 (by omega)
        refine ⟨by omega, a2, ?_⟩
        rw [h3, a3]; simp only [slice, Prod.mk.injEq, and_true]
        rw [D, show (t231 n t (i + 1) d').toNat - i.toNat = ((t231 n t (i + 1) d').toNat - (i + 1).toNat) + 1 by omega, List.take_succ_cons]
      simp only [t231]
      have P0 : plainTy dn (t.drop i.toNat) = if bget t i = 7 ∧ dn = 0 then ([], t.drop i.toNat)
          else if bget t i = 3 ∨ bget t i = 6 ∨ bget t i = 7 ∨ bget t i = 16 ∨ (35 ≤ bget t i ∧ bget t i ≤ 38) then
            (bget t i :: (plainTy (if bget t i = 6 then dn + 1 else if bget t i = 7 then dn - 1 else dn) (t.drop (i + 1).toNat)).1,
              (plainTy (if bget t i = 6 then dn + 1 else if bget t i = 7 then dn - 1 else dn) (t.drop (i + 1).toNat)).2)
          else ([], t.drop i.toNat) := by rw [D]; rfl
      generalize bget t i = q at *
      by_cases h7 : q = 7
      · subst h7
        by_cases hz : dn = 0
        · have : d = 0 := UInt64.toNat_inj.1 (by simpa [hz] using hd)
          simp only [beq_self_eq_true, ite_true, this]; exact stop _ rfl (by rw [P0]; simp [hz])
        · have : d ≠ 0 := fun h => hz (by rw [← hd, h]; rfl)
          simp only [beq_self_eq_true, ite_true, beq_iff_eq, this, ite_false]
          refine go (d - 1) (dn - 1) ?_ (by omega) (by rw [P0]; simp [hz])
          have : (1 : UInt64) ≤ d := by rw [UInt64.le_iff_toNat_le]; simp; omega
          rw [UInt64.toNat_sub_of_le _ _ this, hd]; rfl
      by_cases h6 : q = 6
      · subst h6
        simp only [beq_iff_eq, h7, ite_false, ite_true]
        exact go (d + 1) (dn + 1) (by rw [toU (by simp; omega), hd]; rfl) (by omega) (by rw [P0]; simp)
      have t1 : ∀ n : UInt64, q ≠ n → q.toNat ≠ n.toNat := fun n h e => h (UInt64.toNat_inj.1 e)
      by_cases h3 : q = 3
      · subst h3; simp only [beq_iff_eq, h7, h6, ite_false, ite_true]; exact go d dn hd (by omega) (by rw [P0]; simp)
      by_cases h16 : q = 16
      · subst h16; simp only [beq_iff_eq, h7, h6, ite_false, ite_true, h3]; exact go d dn hd (by omega) (by rw [P0]; simp)
      simp only [beq_iff_eq, h7, h6, h3, h16, ite_false]
      by_cases h35 : q < 35
      · simp only [h35, ite_true]
        exact stop _ rfl (by rw [P0]; simp [h7, h6, h3, h16, UInt64.not_le.2 h35])
      · by_cases h39 : q < 39
        · simp only [h35, ite_false, h39, ite_true]
          have a : 35 ≤ q := UInt64.not_lt.1 h35
          have b : q ≤ 38 := by rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at h39; simp at *; omega
          exact go d dn hd (by omega) (by rw [P0]; simp [h7, h6, a, b])
        · simp only [h35, ite_false, h39]
          have b : ¬ q ≤ 38 := by rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at h39; simp at *; omega
          exact stop _ rfl (by rw [P0]; simp [h7, h6, h3, h16, b])
    · have D : t.drop i.toNat = [] := List.drop_eq_nil_of_le hl
      have b0 : bget t i = 0 := by rw [BufL.bget_eq_getD, getD_none hl]
      have : t231 (n + 1) t i d = i := by simp [t231, b0, show (0 : UInt64) < 35 by decide]
      rw [this]; exact stop _ rfl (by rw [D]; rfl)

theorem codeOf_dot (Wd : World t ss P u) {n : W} {c : Nat} (h : codeOf ss n = some c) : (pieces n.tail).length = 1 := by
  simp only [codeOf, Option.map_eq_some_iff] at h
  obtain ⟨k, h, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  have := Wd.dot k ss[k] (List.getElem?_eq_getElem h1)
  rwa [eq_of_beq h2] at this
/-- `t232`: a type at `i` -/
theorem t232_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {i h : UInt64} {env : List (W × Nat)} (S : Scope t ss P ds u h env)
    (hh : h.toNat < 33554432) (hi : i.toNat ≤ t.length) :
    match ty ss (t.drop i.toNat) with
    | none => (t232 t u h i).1 = 0
    | some (c, w, r) => TyR P c (t232 t u h i).2 ∧ i.toNat < (t232 t u h i).1.toNat ∧ (t232 t u h i).1.toNat ≤ t.length ∧ r = t.drop (t232 t u h i).1.toNat ∧
        (c < 2 → c = 1 ∧ w = slice t i.toNat (t232 t u h i).1.toNat) ∧ (2 ≤ c → w = tyW ss c) := by
  have L := ht.1
  by_cases h14 : bget t i = 14
  · simp only [t232, h14, beq_self_eq_true, ite_true]
    rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, h1, h2, h3, m, hn, hsl, hm⟩
    · have : ty ss (t.drop i.toNat) = none := by
        obtain ⟨_, _, D⟩ := word_at h14 (by decide) L
        simp only [ty, hn]; rw [D]; simp [plainTy]
      rw [this, h0]
      simp only
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    · simp only [ty, hn]
      have T3 := t201_ok L 16777216 (i + 1) m _ (by omega) hm
      by_cases hp : (pieces m).length = 1
      · have SC := scope_ok L hu (i := i + 1) (by omega) hm (pieces_one hm hp) S hh
        simp only [T3, hp, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
        generalize t202 16777216 t u (i + 1) h = d at SC ⊢
        have kind : ∀ {q x k p : UInt64}, At u d.toNat [q, x, k, p] → bget u (d + 2) = k := fun H => H.rd hu 2 (by simp)
        split at SC
        · obtain ⟨S0, q, x, pt, S1, S2, -⟩ := SC
          simp [S0, S1, kind S2]
        · split at SC
          · rename_i c e; obtain ⟨q, x, pt, S1, S2, S3, S4, -⟩ := SC
            simp only [e, Option.map_some, beq_iff_eq, S1, ite_false, kind S2, ite_true]
            exact ⟨S3, by omega, h2, trivial, fun h => by omega, fun _ => trivial⟩
          · rename_i e; simp only [e, Option.map_none]
            split at SC
            · obtain ⟨S1, _, _, _, _, _, S2, -⟩ := SC
              simp [S1, kind (At.left (b := [_, _]) S2)]
            · simp [SC]
      · have : codeOf ss (14 :: m) = none := by
          cases e : codeOf ss (14 :: m) with
          | none => rfl
          | some c => exact absurd (codeOf_dot Wd e) hp
        simp [T3, hp, this]
  · obtain ⟨a1, a2, a3⟩ := t231_ok L 16777216 i 0 0 (by omega) hi rfl (by omega)
    simp only [t232, beq_iff_eq, h14, ite_false, ty, name_no h14, a3]
    by_cases e : t231 16777216 t i 0 = i
    · simp [e, slice]
    · have lt : i.toNat < (t231 16777216 t i 0).toNat := by
        rcases Nat.lt_or_ge i.toNat (t231 16777216 t i 0).toNat with h | h
        · exact h
        · exact absurd (UInt64.toNat_inj.1 (by omega)) e
      have ne : slice t i.toNat (t231 16777216 t i 0).toNat ≠ [] := by
        intro h; have := slice_len (t := t) a1 a2; rw [h] at this; simp at this; omega
      simp only [e, ite_false, ne]
      exact ⟨.inl ⟨rfl, rfl⟩, lt, a2, trivial, fun _ => ⟨trivial, trivial⟩, fun h => by omega⟩

/-! ### `let` -/
theorem slice_split {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : slice t a c = slice t a b ++ slice t b c := by
  simp only [slice]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop, show a + (b - a) = b by omega]
theorem head_drop {i : UInt64} {k : UInt64} (h0 : k ≠ 0) : (t.drop i.toNat).head? = some k ↔ bget t i = k := by
  rcases Nat.lt_or_ge i.toNat t.length with h | h
  · rw [drop_cons' h, ← BufL.bget_eq_getD]; simp
  · rw [List.drop_eq_nil_of_le h, BufL.bget_eq_getD, getD_none h]; simp [Ne.symm h0]
/-- the name at `g` is `$` -/
theorem mu_ok (ht : t.length < 16777216) {g x : UInt64} {m r : W} (hg : (g + 1).toNat = g.toNat + 1) (h1 : (g + 1).toNat < x.toNat) (h2 : x.toNat ≤ t.length) (hs : slice t g.toNat x.toNat = 14 :: m)
    (hm : identTok (t.drop (g + 1).toNat) = some (m, r)) : 14 :: m = MUW ↔ bget t (g + 2) = 36 ∧ x = g + 4 := by
  have l := slice_len (t := t) (show g.toNat ≤ x.toNat by omega) h2
  rw [hs] at l; simp only [List.length_cons] at l
  have x4 : x = g + 4 ↔ m.length = 3 := by
    rw [← UInt64.toNat_inj, toU (by simp; omega)]; simp; omega
  have g2 : g + 1 + 1 = g + 2 := by rw [UInt64.add_assoc]; rfl
  obtain ⟨-, C⟩ := name_cases ht hm
  rw [g2] at C
  rw [x4]
  rcases C with ⟨_, rfl⟩ | ⟨b, m', i1, i2, rfl, i3, i4, i5⟩
  · simp [MUW]
  · rw [i2]
    rcases ident_cases i5 with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> simp [MUW]
/-- `t324` finds the first word that is no `(` -/
theorem t324_ok (L : t.length < 16777216) : ∀ (n : Nat) (i : UInt64), t.length < n + i.toNat + 1 → ((opens (t.drop i.toNat)).head? = some 14 ↔ bget t (t324 n t i) = 14)
  | 0, i, h => by
    rw [t324, List.drop_eq_nil_of_le (by omega), BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp [opens]
  | n + 1, i, h => by
    unfold t324
    by_cases h6 : bget t i = 6
    · obtain ⟨i1, i2, i3⟩ := word_at h6 (by decide) L
      rw [ite_eq_left (by simpa using h6), i3, ← t324_ok L n (i + 1) (by omega)]; simp [opens]
    · rw [ite_eq_right (by simpa using h6), ← head_drop (t := t) (i := i) (k := 14) (by decide)]
      have : opens (t.drop i.toNat) = t.drop i.toNat := by
        have e := headD_drop (t := t) i
        cases hd : t.drop i.toNat with
        | nil => rfl
        | cons a l => rw [hd] at e; simp only [List.headD_cons] at e; subst e; exact List.dropWhile_cons_of_neg (by simpa using h6)
      rw [this]

/-- `t215` -/
theorem t215_ok (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {i : UInt64} (h2 : bget t i = 2) (hia : inArgs s = false) (hl : ¬ 1 < s.l) (o : W) :
    StepOk t ss P ds u o i (opnd ss ds s (t.drop i.toNat)) (t215 t u r i o) := by
  have L := ht.1
  obtain ⟨q, g, a, b, p, h, ex, cu, i0, A, S, hh, -⟩ := H.look hu
  have r5 := A.rd (by omega) 5 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r5
  obtain ⟨i1, i2, i3⟩ := word_at h2 (by decide) L
  -- a name at `x`, for the binder
  have okv : ∀ {x : UInt64} {m r : W}, 0 < x.toNat → identTok (t.drop x.toNat) = some (m, r) → t211 t u h x = if okVar ss (14 :: m) then 1 else 0 :=
    fun h0 H => t211_ok L (by omega) h0 H S hh
  have d2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  -- copying up to a name, and the words after it
  have cp : ∀ {j : UInt64} (o : W), i.toNat ≤ j.toNat → j.toNat ≤ t.length → t6 16777216 t i j o = o ++ slice t i.toNat j.toNat := fun o h1 h2 => copy_ok ht h1 h2 o
  have O0 : opnd ss ds s (t.drop i.toNat) = opnd ss ds s (2 :: t.drop (i + 1).toNat) := by rw [i3]
  have ST : splitTok (2 :: t.drop (i + 1).toNat) = some ([2], t.drop (i + 1).toNat) := by
    simp only [splitTok, show ¬ ((2 : UInt64) = 5) by decide, show ¬ ((2 : UInt64) = 14) by decide, ite_false]
  rw [O0]
  simp only [opnd, ST, Option.bind_some, ite_true, hia, hl, or_self, Bool.false_eq_true, ite_false, t215, show k0 = 0 from rfl, r5]
  by_cases h6 : bget t (i + 1) = 6
  · -- `let ( x , y ) :=`
    obtain ⟨j1, j2, j3⟩ := word_at h6 (by decide) L
    rw [d2] at j2 j3
    have ne : i + 2 ≠ i + 1 := fun e => by rw [e] at j2; omega
    rw [j3]
    simp only [h6, beq_self_eq_true, ite_true]
    by_cases h14 : bget t (i + 2) = 14
    · rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, h1, h2', h3, m, hn, hsl, hm⟩
      · simp only [hn, Option.bind_none]
        split
        · exact rej0 _
        · simp only [h14, ite_true, h0, ht.zero, show ¬ ((0 : UInt64) = 15) by decide, beq_iff_eq, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
          exact t209_rej _ _ _ _ _ _ _ _
      · simp only [hn, Option.bind_some, okv (by omega) hm]
        by_cases ox : okVar ss (14 :: m) = true
        · simp only [ox, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, h14, beq_self_eq_true]
          generalize ex : t0 t (i + 2) = x at *
          by_cases k15 : bget t x = 15
          · obtain ⟨x1, x2, x3⟩ := word_at k15 (by decide) L
            rw [x3]
            by_cases y14 : bget t (x + 1) = 14
            · rcases name_ok ht y14 with ⟨y0, yn⟩ | ⟨y0, y1, y2, y3, m', yn, ysl, ym⟩
              · simp only [yn, Option.bind_none, k15, y14, beq_self_eq_true, ite_true, y0, ht.zero, show ((0 : UInt64) == 7) = false from rfl, Bool.false_eq_true, ite_false,
                  show ((0 : UInt64) == 1) = false from rfl]
                exact t209_rej _ _ _ _ _ _ _ _
              · have xx : x + 1 + 1 = x + 2 := by rw [UInt64.add_assoc]; rfl
                rw [xx] at ym y3
                simp only [yn, Option.bind_some, k15, y14, beq_self_eq_true, ite_true, okv (x := x + 2) (by omega) ym]
                generalize ey : t0 t (x + 1) = y at *
                by_cases k7 : bget t y = 7
                · obtain ⟨z1, z2, z3⟩ := word_at k7 (by decide) L
                  by_cases k9 : bget t (y + 1) = 9
                  · obtain ⟨v1, v2, v3⟩ := word_at k9 (by decide) L
                    have yy : y + 1 + 1 = y + 2 := by rw [UInt64.add_assoc]; rfl
                    rw [yy] at v2 v3
                    rw [z3, v3]
                    simp only [k7, k9, beq_self_eq_true, ite_true, ox, Bool.not_true, Bool.false_or]
                    by_cases oy : okVar ss (14 :: m') = true
                    · simp only [oy, ite_true, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
                      refine .inr ⟨?_, y + 2, ?_, by omega, by omega, rfl⟩
                      · rw [cp _ (by omega) (by omega)]; congr 1
                        rw [slice_split (b := (i + 2).toNat) (by omega) (by omega), slice_split (a := (i + 2).toNat) (b := x.toNat) (by omega) (by omega),
                          slice_split (a := x.toNat) (b := (x + 1).toNat) (by omega) (by omega), slice_split (a := (x + 1).toNat) (b := y.toNat) (by omega) (by omega), hsl, ysl]
                        have a1 : slice t i.toNat (i + 2).toNat = [2, 6] := by
                          simp only [slice, i3, j3, show (i + 2).toNat - i.toNat = 2 by omega]; rfl
                        have a2 : slice t x.toNat (x + 1).toNat = [15] := by simp only [slice, x3, show (x + 1).toNat - x.toNat = 1 by omega]; rfl
                        have a3 : slice t y.toNat (y + 2).toNat = [7, 9] := by simp only [slice, z3, v3, show (y + 2).toNat - y.toNat = 2 by omega]; rfl
                        rw [a1, a2, a3]; simp
                      · exact goes_push hu H (k := .letp _ _) ⟨rfl, ⟨⟨m, _, rfl, by simpa [UInt64.add_assoc] using hm, pieces_one hm (by simpa [okVar] using (Bool.and_eq_true_iff.1 ox).2)⟩, by simpa [okVar] using (Bool.and_eq_true_iff.1 ox).1⟩,
                          ⟨m', _, rfl, ym, pieces_one ym (by simpa [okVar] using (Bool.and_eq_true_iff.1 oy).2)⟩, by simpa [okVar] using (Bool.and_eq_true_iff.1 oy).1⟩ (by simp) (.inr (.inl ⟨rfl, rfl⟩)) (by simp [isArg]) 1 _
                    · simp only [Bool.not_eq_true] at oy
                      simp only [oy, Bool.false_eq_true, ite_false, show ((0 : UInt64) == 1) = false from rfl, Bool.not_false, ite_true]
                      exact t209_rej _ _ _ _ _ _ _ _
                  · rw [z3]
                    have : ∀ (r5 : W), 7 :: t.drop (y + 1).toNat ≠ 7 :: 9 :: r5 := fun r5 e => by injection e with _ e; exact word_no k9 e
                    split
                    · rename_i r5 e; exact absurd e (this r5)
                    · simp only [k7, k9, beq_self_eq_true, ite_true, beq_iff_eq, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact t209_rej _ _ _ _ _ _ _ _
                · split
                  · rename_i r5 e; exact absurd e (word_no k7)
                  · simp only [k7, beq_iff_eq, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact t209_rej _ _ _ _ _ _ _ _
            · simp only [name_no y14, Option.bind_none, k15, beq_iff_eq, y14, ite_false, ite_true, show ¬ ((0 : UInt64) = 1) by decide]
              exact t209_rej _ _ _ _ _ _ _ _
          · split
            · rename_i r5 e; exact absurd e (word_no k15)
            · simp only [k15, beq_iff_eq, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact t209_rej _ _ _ _ _ _ _ _
        · simp only [ox, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]; exact step_rej (rej0 _)
    · simp only [name_no h14, Option.bind_none]
      split
      · exact rej0 _
      · simp only [beq_iff_eq, h14, ite_false]; exact rej0 _
  · -- `let x :=`, `let x : T :=`
    have ne : ¬ (i + 1 = i + 2) := fun e => by
      have := congrArg UInt64.toNat e; rw [i2, add2 (by omega)] at this; omega
    split
    · rename_i r1 e; exact absurd e (word_no h6)
    simp only [h6, beq_iff_eq, ite_false, ne, d2]
    by_cases h14 : bget t (i + 1) = 14
    · rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, h1, h2', h3, m, hn, hsl, hm⟩
      · simp only [hn, Option.bind_none]
        split
        · exact rej0 _
        · simp only [h14, ite_true, h0, ht.zero, show ¬ ((0 : UInt64) = 8) by decide, ite_false, show ¬ ((0 : UInt64) = 10) by decide, show ¬ ((0 : UInt64) = 9) by decide]
          exact t209_rej _ _ _ _ _ _ _ _
      · rw [d2] at hm h3
        simp only [hn, Option.bind_some, okv (by omega) hm]
        by_cases ox : okVar ss (14 :: m) = true
        · simp only [ox, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false, h14, Bool.not_true, Bool.false_eq_true]
          have Cx : codeOf ss (14 :: m) = none := by simpa [okVar] using (Bool.and_eq_true_iff.1 ox).1
          have Nx : Nm t (i + 2) (14 :: m) := ⟨m, _, rfl, hm, pieces_one hm (by simpa [okVar] using (Bool.and_eq_true_iff.1 ox).2)⟩
          generalize ex : t0 t (i + 1) = x at *
          have em : ∀ o : W, bpush (t6 16777216 t i x o) 9 = o ++ ([2] ++ 14 :: m ++ [9]) := fun o => by
            rw [cp _ (by omega) (by omega), slice_split (b := (i + 1).toNat) (by omega) (by omega), hsl]
            have a1 : slice t i.toNat (i + 1).toNat = [2] := by simp only [slice, i3, show (i + 1).toNat - i.toNat = 1 by omega]; rfl
            rw [a1]; simp [bpush]
          rw [em]
          by_cases k9 : bget t x = 9
          · obtain ⟨x1, x2, x3⟩ := word_at k9 (by decide) L
            rw [x3]
            simp only [k9, show ¬ ((9 : UInt64) = 8) by decide, ite_false, show ¬ ((0 : UInt64) = 10) by decide, ite_true]
            have O4 := t324_ok (t := t) L 16777216 (x + 1) (by omega)
            generalize t324 16777216 t (x + 1) = x4 at O4 ⊢
            have B : (if bget t (i + 1 + 2) = 36 then if x = i + 1 + 4 then if bget t x4 = 14 then (0 : UInt64) else 2 else 0 else 0) =
                UInt64.ofNat (if 14 :: m = MUW ∧ (opens (t.drop (x + 1).toNat)).head? ≠ some 14 then 2 else 0) := by
              have M := mu_ok L (g := i + 1) (by rw [d2]; exact h3) (by rw [d2]; omega) h2' hsl (by rw [d2]; exact hm)
              simp only [M, ne_eq, O4]
              by_cases a1 : bget t (i + 1 + 2) = 36 <;> by_cases a2 : x = i + 1 + 4 <;> by_cases a3 : bget t x4 = 14 <;> first | (simp [a1, eq_true a2, a3]; done) | simp [a1, a2, a3]
            simp only [show ¬ ((0 : UInt64) = 1) by decide, ite_false]
            have hle : (if 14 :: m = MUW ∧ (opens (t.drop (x + 1).toNat)).head? ≠ some 14 then 2 else 0) ≤ 2 := by split <;> omega
            generalize (if 14 :: m = MUW ∧ (opens (t.drop (x + 1).toNat)).head? ≠ some 14 then 2 else 0) = m2 at B hle ⊢
            refine .inr ⟨rfl, x + 1, goes_push hu H (k := .letv _ m2) ⟨rfl, Nx, Cx, by omega, B⟩ (by simp) (.inl ⟨rfl, rfl⟩) (by simp [isArg]) 1 _, by omega, by omega, rfl⟩
          by_cases k8 : bget t x = 8
          · obtain ⟨x1, x2, x3⟩ := word_at k8 (by decide) L
            rw [x3]
            simp only [k8, ite_true]
            have T := t232_ok ht (by omega) Wd (i := x + 1) S hh (by omega)
            generalize t232 t u h (x + 1) = yc at T ⊢
            obtain ⟨y, c⟩ := yc
            simp only [ty] at T
            cases en : name (t.drop (x + 1).toNat) with
            | none =>
              rw [en] at T; simp only at T
              simp only [Option.bind_none]
              by_cases ew : (plainTy 0 (t.drop (x + 1).toNat)).1 = []
              · simp only [ew, ite_true] at T; subst T
                simp only [ht.zero, ite_self, show ¬ ((0 : UInt64) = 9) by decide, ite_false]; exact t209_rej _ _ _ _ _ _ _ _
              · simp only [ew, ite_false] at T
                have c10 : c = 10 := by
                  rcases T.1 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h
                  · omega
                simp only [c10, ite_true, show ¬ ((0 : UInt64) = 9) by decide, ite_false]; exact t209_rej _ _ _ _ _ _ _ _
            | some nr =>
              obtain ⟨T', r3⟩ := nr
              rw [en] at T; simp only at T
              simp only [Option.bind_some]
              cases ec : codeOf ss T' with
              | none =>
                rw [ec] at T; simp only [Option.map_none] at T; subst T
                simp only [ht.zero, ite_self, show ¬ ((0 : UInt64) = 9) by decide, ite_false, Option.bind_none]; exact t209_rej _ _ _ _ _ _ _ _
              | some cn =>
                rw [ec] at T; simp only [Option.map_some] at T
                obtain ⟨T1, T2, T3, T4, -, -⟩ := T
                have c2 := (codeOf_row ec).1
                have c10 : c ≠ 10 := fun h => by subst h; have := (T1.pos Wd).2.2; simp at this; omega
                simp only [c10, ite_false, Option.bind_some]
                by_cases y9 : bget t y = 9
                · obtain ⟨z1, z2, z3⟩ := word_at y9 (by decide) L
                  rw [T4, z3]
                  have c0 : ¬ c = 0 := fun h => by have := (T1.pos Wd).2.1; rw [h] at this; simp at this
                  have IE := t311_ok (by omega) Wd (.inr T1)
                  simp only [y9, ite_true, c0, ite_false, IE]
                  by_cases hE : isE ss cn = true
                  · have pk : ∀ o : W, t260 5 412333638158 o = o ++ (UID ++ [6]) := fun o => by simp [t260, bpush]; decide
                    simp only [hE, ite_true, pk]
                    exact .inr ⟨by simp, y + 1, goes_push hu H (k := .letv _ 1) ⟨rfl, Nx, Cx, by omega, rfl⟩ (by simp) (.inr T1) (by simp [isArg]) 0 _, by omega, by omega, rfl⟩
                  · simp only [hE, Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
                    exact .inr ⟨rfl, y + 1, goes_push hu H (k := .letv _ 0) ⟨rfl, Nx, Cx, by omega, rfl⟩ (by simp) (.inr T1) (by simp [isArg]) 1 _, by omega, by omega, rfl⟩
                · rw [T4]; split
                  · rename_i r4 e; exact absurd e (word_no y9)
                  · simp only [y9, ite_false]; exact t209_rej _ _ _ _ _ _ _ _
          · split
            · rename_i r2 e; exact absurd e (word_no k9)
            · rename_i r2 e; exact absurd e (word_no k8)
            · simp only [k8, ite_false, show ¬ ((0 : UInt64) = 10) by decide, k9]; exact t209_rej _ _ _ _ _ _ _ _
        · simp only [ox, Bool.false_eq_true, ite_false, ite_true]; exact step_rej (rej0 _)
    · simp only [name_no h14, Option.bind_none]
      split
      · exact rej0 _
      · exact rej0 _
end TypSound

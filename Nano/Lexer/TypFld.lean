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

theorem At.rdo {u : Buf} {p k : UInt64} {ws : W} (h : At u (p.toNat + k.toNat) ws) (hu : u.length < 33554432) (hw : 0 < ws.length) : bget u (p + k) = ws.getD 0 0 := by
  have := h.lt
  rw [BufL.bget_eq_getD, toU (by omega)]; exact h.get 0 hw
theorem TyR.en (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hc : 6 ≤ c) : ∃ s, P[c - 6]? = some p ∧ ss[c - 6]? = some s ∧ row ss c = some s ∧ EnR t u p s := by
  rcases h with h | ⟨_, h⟩
  · have := h.lt; omega
  · have : c - 6 < P.length := (List.getElem?_eq_some_iff.1 h).1
    rw [Wd.len] at this
    have e : ss[c - 6]? = some ss[c - 6] := List.getElem?_eq_getElem this
    exact ⟨_, h, e, by simp [row, show ¬ c < 6 by omega, e], Wd.en _ _ _ h e⟩
/-- the kind of a type code -/
def kd (ss : List S) (c : Nat) : UInt64 := match row ss c with | some s => knd s | none => 0
theorem t311_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : t311 u p = kd ss c := by
  have small : c < 6 → kd ss c = 0 := fun h => by simp [kd, row, h]
  rcases h with ⟨rfl, rfl⟩ | h
  · rw [small (by omega)]; rfl
  · have q := (h.pos Wd).2.2
    unfold t311
    by_cases h4 : c < 6
    · rw [small h4, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt]; exact q.2 h4)]
    · obtain ⟨s, -, -, r, a, a0, f, e, -, -, h1, -⟩ := h.en Wd (by omega)
      rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; exact fun h => h4 (q.1 h))]
      simp only [kd, r]; exact (At.right (a := [f, e]) h1).rdo (k := 12) hu (by simp)
theorem knd0 {s : S} : knd s = 0 ↔ s.ctrs = [] := by
  unfold knd; by_cases h : s.ctrs = []
  · simp [h]
  · simp only [h, ite_false, iff_false]; split <;> split <;> decide
theorem kd0 {c : Nat} : kd ss c = 0 ↔ isM ss c = false := by
  unfold kd isM; cases row ss c with
  | none => simp
  | some s => simp [knd0]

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
  unfold fld flds; cases row ss c <;> rfl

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

/-- the row of the field `k` -/
theorem Rows.at {α} {R : α → UInt64 → UInt64 → Prop} (hu : u.length < 33554432) : ∀ {l : List α} {a b : UInt64} {k : Nat} {f : α}, Rows R u a b l → l[k]? = some f →
    ∀ v : UInt64, v.toNat = a.toNat + 2 * k → ∃ x q, At u v.toNat [x, q] ∧ R f x q ∧ Rows R u (v + 2) b (l.drop (k + 1))
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | g :: l, a, b, k, f, H, h, v, hv => by
    cases H with | cons h1 h2 h3 =>
    cases k with
    | zero =>
      have : v = a := UInt64.toNat_inj.1 (by omega)
      subst this; simp at h; subst h; exact ⟨_, _, h1, h2, h3⟩
    | succ k =>
      have := h1.lt; simp only [List.length_cons, List.length_nil] at this
      exact Rows.at hu h3 (by simpa using h) v (by rw [toU (by simp; omega)]; simp; omega)

/-- `t263`: the end of a piece -/
theorem t263_ok (ht : t.length < 16777216) : ∀ (n : Nat) (i : UInt64) (m r p : W) (ps : List W), t.length - i.toNat < n → 0 < i.toNat →
    identTok (t.drop i.toNat) = some (m, r) → pieces m = p :: ps →
    PathAt t (t263 n t i) ps ∧ i.toNat ≤ (t263 n t i).toNat ∧ p = 14 :: slice t i.toNat (t263 n t i).toNat ++ [0]
  | 0, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, i, m, r, p, ps, hn, hi, H, hp => by
    obtain ⟨li, C⟩ := name_cases ht H
    simp only [t263]
    have e0 : ∀ i : UInt64, slice t i.toNat i.toNat = [] := fun i => by simp [slice]
    rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
    · rw [pieces_end] at hp; injection hp with h1 h2; subst h1 h2
      simp only [i0, beq_self_eq_true, ite_true, e0]; exact ⟨⟨hi, li, .inl ⟨i0, rfl⟩⟩, Nat.le_refl _, rfl⟩
    · simp only [i1, i2, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, beq_iff_eq]
      by_cases hc : c = 46
      · subst hc; rw [pieces_dot] at hp; injection hp with h1 h2; subst h1 h2
        simp only [ite_true, e0]; exact ⟨⟨hi, li, .inr ⟨m', r, i1, i2, i5, rfl⟩⟩, Nat.le_refl _, rfl⟩
      · obtain ⟨p', ps', e1, e2⟩ := pieces_ch hc m'
        rw [e2] at hp; injection hp with h1 h2; subst h1 h2
        obtain ⟨A, B, C⟩ := t263_ok ht n (i + 2) m' r p' ps' (by omega) (by omega) i5 e1
        simp only [hc, ite_false]
        refine ⟨A, by omega, ?_⟩
        have L := A.2.1
        rw [C, i3]
        generalize (t263 n t (i + 2)).toNat = j at *
        have w1 : t.drop i.toNat = 1 :: t.drop (i.toNat + 1) := by rw [drop_cons' li, ← BufL.bget_eq_getD, i1]
        have w2 : t.drop (i.toNat + 1) = c :: t.drop (i.toNat + 2) := by
          rw [drop_cons' (by omega)]; congr 1; rw [← i2, getU 1 (by simp; omega)]; rfl
        have : slice t i.toNat j = 1 :: c :: slice t (i.toNat + 2) j := by
          unfold slice; rw [w1, w2, show j - i.toNat = (j - (i.toNat + 2)) + 2 by omega]; rfl
        rw [this]; simp

/-- `t264`: the field of `.x` or `.1` -/
theorem t264_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {i : UInt64} {m r p : W} {ps : List W} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (hp : pieces m = p :: ps) {c cp} (hc : TyR P c cp) :
    match proj ss c p with
    | none => t264 t u cp i = 0
    | some f => ∃ x q, t264 t u cp i ≠ 0 ∧ At u (t264 t u cp i).toNat [x, q] ∧ TyR P f.ty q ∧ x ≠ 0 ∧ Nm t x f.name := by
  obtain ⟨E1, E2, E3⟩ := t263_ok ht 16777216 i m r p ps (by omega) hi H hp
  obtain ⟨li, C⟩ := name_cases ht H
  obtain ⟨q, x, k, a, b, a0, a1, a2, a3, h1, ha, h2, -⟩ := hc.trow Wd
  have r4 := h1.rd hu 4 (by simp); have r5 := h1.rd hu 5 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r4 r5
  have FL := flds_len hu h2
  have at_ : ∀ {k : Nat} {f : Fld} {v : UInt64}, (flds ss c)[k]? = some f → v.toNat = a.toNat + 2 * k →
      ∃ x q, At u v.toNat [x, q] ∧ TyR P f.ty q ∧ x ≠ 0 ∧ Nm t x f.name := fun h hv => by
    obtain ⟨x, q, g1, g2, -⟩ := h2.at hu h _ hv; exact ⟨x, q, g1, g2.2.2.1, g2.1, g2.2.1⟩
  -- the digit
  have D : if ((if (t263 16777216 t i == i + 2) = true then t267 (bget t (i + 1)) else if (t263 16777216 t i == i + 4) = true then (if (bget t (i + 3) == 36) = true then t267 (bget t (i + 1)) else 0) else 0) == 1) = true then
      digit p + lastd p = (bget t (i + 1)).toNat - 48 ∧ 49 ≤ (bget t (i + 1)).toNat ∧ (bget t (i + 1)).toNat < 58 ∧ (digit p = 0 ↔ t263 16777216 t i ≠ i + 2) else digit p + lastd p = 0 := by
    simp only [beq_iff_eq, t267]
    have i24 : ¬ i + 4 = i + 2 := fun e => by have := congrArg UInt64.toNat e; rw [add2 (by omega), addU (by omega) (by decide)] at this; simp at this
    rcases C with ⟨i0, rfl⟩ | ⟨c', m', i1, i2, rfl, i3, i4, i5⟩
    · have : t263 16777216 t i = i := by rw [show (16777216 : Nat) = 16777215 + 1 from rfl, t263]; simp [i0]
      have ne : ¬ i = i + 2 := fun e => by have := congrArg UInt64.toNat e; rw [add2 (by omega)] at this; omega
      have ne4 : ¬ i = i + 4 := fun e => by have := congrArg UInt64.toNat e; rw [addU (by omega) (by decide)] at this; simp at this
      rw [this] at E3; simp only [this, ne, ne4, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
      rw [E3]; simp [slice, digit, lastd]
    · rw [i2]
      have w1 : t.drop i.toNat = 1 :: t.drop (i.toNat + 1) := by rw [drop_cons' li, ← BufL.bget_eq_getD, i1]
      have w2 : t.drop (i.toNat + 1) = c' :: t.drop (i.toNat + 2) := by
        rw [drop_cons' (by omega)]; congr 1; rw [← i2, getU 1 (by simp; omega)]; rfl
      have l1 : c' < 49 ↔ c'.toNat < 49 := UInt64.lt_iff_toNat_lt
      have l2 : c' < 58 ↔ c'.toNat < 58 := UInt64.lt_iff_toNat_lt
      have l3 : (49 ≤ c' ∧ c' ≤ 57) ↔ (49 ≤ c'.toNat ∧ c'.toNat ≤ 57) := by rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; rfl
      have e4 : (i + 4).toNat = i.toNat + 4 := addU (by omega) (by decide)
      have R := E1.2.1
      by_cases e : t263 16777216 t i = i + 2
      · have : p = [14, 1, c', 0] := by
          rw [E3, e, i3]; unfold slice; rw [w1, w2, show i.toNat + 2 - i.toNat = 2 by omega]; rfl
        rw [this]
        simp only [e, ite_true, digit, show lastd [14, 1, c', 0] = 0 from rfl, Nat.add_zero, l1, l2, l3, ne_eq, not_true_eq_false, iff_false]
        by_cases a1 : c'.toNat < 49
        · simp only [a1, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; rw [ite_eq_right (by omega)]
        · by_cases a2 : c'.toNat < 58
          · simp only [a1, a2, ite_true, ite_false]; exact ⟨by rw [ite_eq_left (by omega)], by omega, trivial, by rw [ite_eq_left (by omega)]; omega⟩
          · simp only [a1, a2, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; rw [ite_eq_right (by omega)]
      · have hl := slice_len (t := t) E2 (Nat.le_of_lt R)
        have d0 : digit p = 0 := by
          rw [E3]; unfold digit; split
          · rename_i d h; exfalso
            have hh := congrArg List.length h; simp only [List.length_append, List.length_cons, List.length_nil, hl] at hh
            exact e (UInt64.toNat_inj.1 (by rw [i3]; omega))
          · rfl
        simp only [e, ite_false, d0, Nat.zero_add, ne_eq, not_false_eq_true, iff_self, and_true]
        by_cases f : t263 16777216 t i = i + 4
        · rw [f, e4] at R E3 hl
          have w3 : t.drop (i.toNat + 2) = bget t (i + 2) :: bget t (i + 3) :: t.drop (i.toNat + 4) := by
            rw [drop_cons' (by omega), drop_cons' (by omega), getU 2 (by simp; omega), getU 3 (by simp; omega)]; rfl
          have pe : p = [14, 1, c', bget t (i + 2), bget t (i + 3), 0] := by
            rw [E3]; unfold slice; rw [w1, w2, w3, show i.toNat + 4 - i.toNat = 4 by omega]; rfl
          -- the next character starts with a 1
          have b1 : bget t (i + 2) = 1 := by
            obtain ⟨-, B⟩ := name_cases ht i5
            rcases B with ⟨b0, -⟩ | ⟨_, _, b0, -⟩
            · exfalso
              have : t263 16777216 t i = i ∨ t263 16777216 t i = i + 2 := by
                rw [show (16777216 : Nat) = 16777214 + 1 + 1 from rfl, t263, t263]; simp only [i1, b0]
                by_cases hh : bget t (i + 1) = 46 <;> simp [hh]
              rcases this with h | h
              · rw [h] at f; have := congrArg UInt64.toNat f; rw [e4] at this; omega
              · exact e h
            · exact b0
          rw [pe, b1]
          simp only [f, ite_true, l1, l2]
          by_cases g : bget t (i + 3) = 36
          · simp only [g, ite_true, lastd, l3]
            by_cases a1 : c'.toNat < 49
            · simp only [a1, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; rw [ite_eq_right (by omega)]
            · by_cases a2 : c'.toNat < 58
              · simp only [a1, a2, ite_true, ite_false]; exact ⟨by rw [ite_eq_left (by omega)], by simp; omega⟩
              · simp only [a1, a2, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; rw [ite_eq_right (by omega)]
          · simp only [g, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
            unfold lastd; split
            · rename_i h; simp at h; exact absurd h.2 g
            · rfl
        · simp only [f, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
          rw [E3]; unfold lastd; split
          · rename_i d h; exfalso
            have hh := congrArg List.length h; simp only [List.length_append, List.length_cons, List.length_nil, hl] at hh
            exact f (UInt64.toNat_inj.1 (by rw [e4]; omega))
          · rfl
  have E : t264 t u cp i = if ((if (t263 16777216 t i == i + 2) = true then t267 (bget t (i + 1)) else if (t263 16777216 t i == i + 4) = true then (if (bget t (i + 3) == 36) = true then t267 (bget t (i + 1)) else 0) else 0) == 1) = true then
      (if a + (bget t (i + 1) - 49) * 2 < (if (if t311 u cp == 0 then 0 else 1) == 1 then 0 else if (t263 16777216 t i == i + 2) = true then b else if (a + (bget t (i + 1) - 49) * 2 + 2 == b) = true then b else 0) then
        (if t263 16777216 t (bget u (a + (bget t (i + 1) - 49) * 2)) - bget u (a + (bget t (i + 1) - 49) * 2) < 254 then
        a + (bget t (i + 1) - 49) * 2 else 0) else 0) else t203 16777216 t u i a b := by rw [← r4, ← r5]; rfl
  rw [E, t311_ok hu Wd (.inr hc)]; simp only [proj]
  by_cases hd : ((if (t263 16777216 t i == i + 2) = true then t267 (bget t (i + 1)) else if (t263 16777216 t i == i + 4) = true then (if (bget t (i + 3) == 36) = true then t267 (bget t (i + 1)) else 0) else 0) == 1) = true
  · rw [ite_eq_left hd] at D
    obtain ⟨D1, D2, D3, D4⟩ := D
    rw [ite_eq_left hd]
    rw [ite_eq_right (by omega)]
    by_cases hM : kd ss c = 0
    rotate_left
    · have : (row ss c).bind (fun s => if s.ctrs ≠ [] then none else if digit p = 0 ∧ lastd p ≠ s.flds.length then none else s.flds[digit p + lastd p - 1]?) = none := by
        unfold kd at hM; cases r : row ss c with
        | none => rfl
        | some s => simp only [r, knd0] at hM; simp [hM]
      rw [this]; simp [hM]
    have noM : ∀ s, row ss c = some s → s.ctrs = [] := fun s r => by simpa [kd, r, knd0] using hM
    rw [show (row ss c).bind (fun s => if s.ctrs ≠ [] then none else if digit p = 0 ∧ lastd p ≠ s.flds.length then none else s.flds[digit p + lastd p - 1]?) =
      if digit p = 0 ∧ lastd p ≠ (flds ss c).length then none else (flds ss c)[digit p + lastd p - 1]? by
        unfold flds; cases r : row ss c with
        | none => simp
        | some s => simp [noM s r]]
    simp only [hM, beq_self_eq_true, ite_true, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    generalize bget t (i + 1) = d at *
    have LL := h2.lt hu
    have ad : a.toNat < 33554432 := by
      by_cases hf : flds ss c = []
      · rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨c2, hP⟩
        · have g := Wd.base.get 14 (by simp)
          rw [← r4, BufL.bget_eq_getD, show ((10 : UInt64) + 4).toNat = 14 by decide, g]; exact (show (10 : UInt64).toNat < 33554432 by decide)
        · have g := Wd.base.get 31 (by simp)
          rw [← r4, BufL.bget_eq_getD, show ((27 : UInt64) + 4).toNat = 31 by decide, g]; exact (show (10 : UInt64).toNat < 33554432 by decide)
        · have g := Wd.base.get 41 (by simp)
          rw [← r4, BufL.bget_eq_getD, show ((37 : UInt64) + 4).toNat = 41 by decide, g]; exact (show (10 : UInt64).toNat < 33554432 by decide)
        · have g := Wd.base.get 51 (by simp)
          rw [← r4, BufL.bget_eq_getD, show ((47 : UInt64) + 4).toNat = 51 by decide, g]; exact (show (10 : UInt64).toNat < 33554432 by decide)
        · have g := Wd.base.get 64 (by simp)
          rw [← r4, BufL.bget_eq_getD, show ((60 : UInt64) + 4).toNat = 64 by decide, g]; exact (show (10 : UInt64).toNat < 33554432 by decide)
        · obtain ⟨s, -, -, r, a, a0, f, e, -, -, -, -, -, -, h, -⟩ := TyR.en Wd (.inr ⟨c2, hP⟩) c2
          have := noM s r
          have hf' : s.flds = [] := by simpa [flds, r, this] using hf
          rw [ite_eq_left hf'] at h; exact absurd this h.1
      · have := LL.2 hf; omega
    have ev : (a + (d - 49) * 2).toNat = a.toNat + 2 * (digit p + lastd p - 1) := by
      have : (d - 49).toNat = d.toNat - 49 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using D2))
      rw [UInt64.toNat_add, UInt64.toNat_mul, this]; simp; omega
    have B : a + (d - 49) * 2 < (if (t263 16777216 t i == i + 2) = true then b else if (a + (d - 49) * 2 + 2 == b) = true then b else 0) ↔
        (a + (d - 49) * 2 < b ∧ ¬ (digit p = 0 ∧ lastd p ≠ (flds ss c).length)) := by
      simp only [beq_iff_eq, UInt64.lt_iff_toNat_lt, D4]
      have e2 : (a + (d - 49) * 2 + 2).toNat = (a + (d - 49) * 2).toNat + 2 := toU (by rw [ev]; simp; omega)
      by_cases h : t263 16777216 t i = i + 2
      · simp [h]
      · simp only [h, ite_false, ne_eq, not_false_eq_true, true_and, Classical.not_not, ← UInt64.toNat_inj, e2]
        have d0 := D4.2 h
        split
        · constructor
          · intro h; exact ⟨h, by omega⟩
          · exact fun h => h.1
        · constructor
          · intro h; simp at h
          · intro h; exfalso; omega
    rw [show ∀ x y : UInt64, (if a + (d - 49) * 2 < (if (t263 16777216 t i == i + 2) = true then b else if (a + (d - 49) * 2 + 2 == b) = true then b else 0) then x else y) =
      if a + (d - 49) * 2 < b ∧ ¬ (digit p = 0 ∧ lastd p ≠ (flds ss c).length) then x else y from fun x y => by simp only [B]]
    by_cases hz : digit p = 0 ∧ lastd p ≠ (flds ss c).length
    · rw [ite_eq_left hz, ite_eq_right (fun h => h.2 hz)]; rfl
    rw [ite_eq_right hz]
    simp only [show ∀ q : Prop, (q ∧ ¬ (digit p = 0 ∧ lastd p ≠ (flds ss c).length)) ↔ q from fun q => ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩]
    cases ef : (flds ss c)[digit p + lastd p - 1]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 ef
      have nl : ¬ a + (d - 49) * 2 < b := by rw [UInt64.lt_iff_toNat_lt]; omega
      simp [nl]
    | some f =>
      have kl := (List.getElem?_eq_some_iff.1 ef).1
      have hl : a + (d - 49) * 2 < b := by rw [UInt64.lt_iff_toNat_lt]; omega
      obtain ⟨x', q', g1, g2, g3, mb, rb, g4, g5, g6⟩ := at_ ef ev
      have v0 := g1.rd0 (by simp); simp only [List.getD_cons_zero] at v0
      have x0 : 0 < x'.toNat := by have : x'.toNat ≠ 0 := fun h => g3 (UInt64.toNat_inj.1 h); omega
      obtain ⟨F1, F2, F3⟩ := t263_ok ht 16777216 x' mb rb _ [] (by omega) x0 g5 g6
      have nl : f.name.length = (t263 16777216 t x').toNat - x'.toNat + 2 := by
        rw [F3]; simp [slice_len F2 (Nat.le_of_lt F1.2.1)]
      have lt : t263 16777216 t x' - x' < 254 ↔ f.name.length ≤ 255 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 F2), nl]; simp; omega
      simp only [hl, ite_true, v0, lt, Option.filter]
      by_cases h : f.name.length ≤ 255
      · simp only [h, decide_true, ite_true]
        exact ⟨x', q', fun e => by rw [e] at ev; simp at ev; omega, g1, g2, g3, mb, rb, g4, g5, g6⟩
      · simp [h]
  · rw [ite_eq_right hd] at D
    simp only [ite_eq_right hd, D, ite_true]
    have F := fld_ok ht hu Wd hi H hp hc
    simp only [r4, r5] at F
    cases ef : fld ss c p with
    | none => rw [ef] at F; simpa using F
    | some kf =>
      obtain ⟨k, f⟩ := kf
      rw [ef] at F; simp only at F; obtain ⟨_, _, F1, F2, F3, -⟩ := F
      obtain ⟨x', q', g⟩ := at_ F1 F3
      exact ⟨x', q', F2, g⟩

/-- `t206`: the type of a path -/
theorem t206_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) : ∀ (n : Nat) (c : Nat) (cp j : UInt64) (ps : List W),
    t.length - j.toNat < n → TyR P c cp → PathAt t j ps →
    match path ss c ps with
    | none => t206 n t u cp j = 0
    | some (c', _) => TyR P c' (t206 n t u cp j)
  | 0, _, _, _, _, hn, _, h => by have := h.2.1; omega
  | n + 1, c, cp, j, ps, hn, hc, ⟨j0, jl, h⟩ => by
    rcases h with ⟨h1, rfl⟩ | ⟨m, r, h1, h2, h3, rfl⟩
    · simp only [path, t206, h1, beq_self_eq_true, ite_true]; exact hc
    · have j2 : (j + 2).toNat = j.toNat + 2 := add2 (by omega)
      rcases e : pieces m with _ | ⟨p, ps⟩
      · exact absurd e (pieces_ne m)
      have F := t264_ok ht hu Wd (i := j + 2) (by omega) h3 e hc
      obtain ⟨E1, E2, -⟩ := t263_ok ht 16777216 (j + 2) m r p ps (by omega) (by omega) h3 e
      simp only [path, t206, h1, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
      cases ef : proj ss c p with
      | none => rw [ef] at F; simp only at F; simp [F]
      | some f =>
        rw [ef] at F; simp only at F; obtain ⟨x, q, F2, F4, F5, -⟩ := F
        generalize t264 t u cp (j + 2) = v at F2 F4 ⊢
        have v1 := F4.rd hu 1 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v1
        simp only [beq_iff_eq, F2, ite_false, v1, Option.bind_some]
        have IH := t206_ok ht hu Wd n f.ty q _ ps (by omega) F5 E1
        cases ep : path ss f.ty ps with
        | none => rw [ep] at IH; exact IH
        | some w => rw [ep] at IH; exact IH

/-- `t216`: the type of a name that starts with a local -/
theorem t216_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {i h : UInt64} {m r : W} {env} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432) :
    match local? ss env (14 :: m) with
    | some (c, _) => ∃ p, TyR P c p ∧ t216 t u h i = p + 1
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
    · rename_i e; rw [e]; simp only [Option.map_some]; exact ⟨_, T, rfl⟩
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
    have e : (if (w == 256) = true then t204 t x (t26 u 256) else t26 u w) = u ++ fill (hole [H, 0] s) [w] := by
      by_cases c : w = 256
      · subst c; simp [t204_eq ht hs, fill, hole, bpush, H]
      · simp [c, fill, bpush]
    rw [e, t244_eq ht hs T k _ (a + 1) b (by omega) (A'.app _) (by omega) ?_]
    · simp [fill]
    · intro T' w' e; have := hu (w :: T') w' (by rw [e]; rfl); simpa [fill] using this
theorem sub_eq (n T : W) : sub n T = fill (hole n none) T := by simp only [sub, fill, hole, suf, List.append_nil]; rfl

theorem ident_mem {l m r : W} (h : identTok l = some (m, r)) : ∀ w ∈ m, w ∈ l := by
  induction l using identTok.induct generalizing m r with
  | case1 => simp [identTok] at h; rw [← h.1]; simp
  | case2 b l ih =>
    rcases ident_cases h with ⟨_, h⟩ | ⟨b', l', m', h2, rfl, h3⟩
    · simp at h
    · injection h2 with _ h2; injection h2 with h2 h4; subst h2 h4
      intro w hw; simp only [List.mem_cons] at hw ⊢; exact hw.imp id (·.imp id (ih h3 w))
  | case3 l h1 h2 => unfold identTok at h; split at h <;> simp_all
/-- `t265`: the words of a path -/
theorem t265_ok (ht : t.length < 16777216) (hb : ∀ k ∈ t, k ≠ 256) (hu : u.length < 33554432) (Wd : World t ss P u) : ∀ (n : Nat) (c : Nat) (cp j : UInt64) (ps : List W) (c' : Nat) (w o : W),
    t.length - j.toNat < n → TyR P c cp → PathAt t j ps → path ss c ps = some (c', w) →
    t265 n t u cp j o = o ++ w.dropLast ∧ w.dropLast ++ [0] = w ∧ ∀ k ∈ w, k ≠ 256
  | 0, _, _, _, _, _, _, _, hn, _, h, _ => by have := h.2.1; omega
  | n + 1, c, cp, j, ps, c', w, o, hn, hc, ⟨j0, jl, h⟩, hw => by
    rcases h with ⟨h1, rfl⟩ | ⟨m, r, h1, h2, h3, rfl⟩
    · simp only [path, Option.some.injEq, Prod.mk.injEq] at hw; obtain ⟨-, rfl⟩ := hw
      simp [t265, h1]
    · have j2 : (j + 2).toNat = j.toNat + 2 := add2 (by omega)
      rcases e : pieces m with _ | ⟨p, ps⟩
      · exact absurd e (pieces_ne m)
      have F := t264_ok ht hu Wd (i := j + 2) (by omega) h3 e hc
      obtain ⟨E1, E2, -⟩ := t263_ok ht 16777216 (j + 2) m r p ps (by omega) (by omega) h3 e
      rw [e] at hw
      simp only [path, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hw
      obtain ⟨f, ef, c2, w2, ep, rfl, rfl⟩ := hw
      rw [ef] at F; simp only at F; obtain ⟨x, q, F2, F4, F5, F6, F7⟩ := F
      simp only [t265, h1, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
      generalize t264 t u cp (j + 2) = v at F2 F4 ⊢
      have v0 := F4.rd0 (by simp); have v1 := F4.rd hu 1 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v0 v1
      simp only [beq_iff_eq, F2, ite_false, v0, v1]
      obtain ⟨G1, G2, G3⟩ := t265_ok ht hb hu Wd n f.ty q _ ps c2 w2 (t204 t x o) (by omega) F5 E1 ep
      have w0 : w2 ≠ [] := by intro h; rw [h] at G2; simp at G2
      rw [G1, t204_eq ht (s := some f.name) ⟨F6, F7⟩]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.dropLast_append_of_ne_nil w0]; simp [suf]
      · rw [List.dropLast_append_of_ne_nil w0, List.append_assoc, G2]
      · intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with ((rfl | rfl) | hk) | hk
        · decide
        · decide
        · obtain ⟨mb, rb, g1, g2, -⟩ := F7
          rw [g1] at hk; exact hb k (List.mem_of_mem_drop (ident_mem g2 k (List.dropLast_subset _ (by simpa using hk))))
        · exact G3 k hk
/-- `t266`: a template with `w` in its holes -/
theorem t266_eq (hu : u.length < 33554432) {c i j : UInt64} {w : W} (hw : ∀ o, t265 16777216 t u c j (t6 16777216 t i j o) = o ++ w) :
    ∀ (T : W) (k : Nat) (a b : UInt64) (o : W), T.length < k → At u a.toNat T → b.toNat = a.toNat + T.length → t266 k t u a b c i j o = o ++ fill w T
  | [], k + 1, a, b, o, _, _, h => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega
    simp [t266, this, fill]
  | _, 0, _, _, _, h, _, _ => by omega
  | v :: T, k + 1, a, b, o, hk, A, h => by
    obtain ⟨e1, A', r0⟩ := at_tail A hu
    simp only [List.length_cons] at h hk
    have hl : a < b := UInt64.lt_iff_toNat_lt.2 (by omega)
    simp only [t266, hl, ite_true, r0]
    rw [t266_eq hu hw T k (a + 1) b _ (by omega) A' (by omega)]
    by_cases c : v = 256
    · subst c; simp [hw, fill]
    · simp [c, fill, bpush]
end TypSound

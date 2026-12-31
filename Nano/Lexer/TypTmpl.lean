/- Nano/Lexer/TypTmpl: the templates of a new structure (`t243`, `t247` to `t250`) against `TypSpec.mkS`. Here `u` can be longer than
anywhere else: its size is checked only at the next declaration. -/
import Nano.Lexer.TypClause
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem At.rdb {u : Buf} {r : UInt64} {ws : W} (h : At u r.toNat ws) (hu : u.length < 2 ^ 62) (k : UInt64) (hk : k.toNat < ws.length) :
    bget u (r + k) = ws.getD k.toNat 0 := by have := h.lt; rw [getU k (by omega)]; exact h.get _ hk
theorem at_tailb {u : Buf} {a : UInt64} {w : UInt64} {T : W} (h : At u a.toNat (w :: T)) (hu : u.length < 2 ^ 62) :
    (a + 1).toNat = a.toNat + 1 ∧ At u (a + 1).toNat T ∧ bget u a = w := by
  have := h.lt; simp only [List.length_cons] at this
  have e : (a + 1).toNat = a.toNat + 1 := by rw [toU (by simp; omega)]; rfl
  exact ⟨e, by rw [e]; exact At.right (a := [w]) h, by simpa using h.rd0 (by simp)⟩
theorem fill_len {w : W} (hw : 1 ≤ w.length) (T : W) : (fill w T).length ≤ T.length * w.length := by
  induction T with
  | nil => simp [fill]
  | cons k T ih =>
    have : (fill w (k :: T)).length = (if k = 256 then w else [k]).length + (fill w T).length := by simp [fill]
    rw [this, List.length_cons, Nat.add_mul]
    split <;> simp <;> omega
/-- `t244` in a long buffer -/
theorem t244_big (ht : t.length < 16777216) {x : UInt64} {s : Option W} (hs : Suf t x s) (h1 : 1 ≤ (hole [H, 0] s).length) : ∀ (T : W) (k : Nat) (u : Buf) (a b : UInt64), T.length < k →
    At u a.toNat T → b.toNat = a.toNat + T.length → u.length + T.length * (hole [H, 0] s).length < 2 ^ 62 →
    t244 k t a b x u = u ++ fill (hole [H, 0] s) T
  | [], k + 1, u, a, b, _, _, h, _ => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega
    simp [t244, this, fill]
  | _, 0, _, _, _, h, _, _, _ => by omega
  | w :: T, k + 1, u, a, b, hk, A, h, hu => by
    simp only [List.length_cons, Nat.add_mul] at h hk hu
    obtain ⟨e1, A', r0⟩ := at_tailb A (by omega)
    have hl : a < b := UInt64.lt_iff_toNat_lt.2 (by omega)
    simp only [t244, hl, ite_true, r0]
    have e : (if (w == 256) = true then t204 t x (t26 u 256) else t26 u w) = u ++ fill (hole [H, 0] s) [w] := by
      by_cases c : w = 256
      · subst c; simp [t204_eq ht hs, fill, hole, bpush, H]
      · simp [c, fill, bpush]
    have l1 := fill_len h1 [w]
    simp only [List.length_cons, List.length_nil] at l1
    rw [e, t244_big ht hs h1 T k _ (a + 1) b (by omega) (A'.app _) (by omega) (by rw [List.length_append]; omega)]
    simp [fill]

theorem hole_len {x : W} (hx : Nam x) : (hole [H, 0] (some x)).length = x.length + 1 := by
  obtain ⟨m, rfl, h1, -, -⟩ := hx
  have := List.length_pos_iff.2 h1
  simp [hole, suf]; omega
theorem dot_eq {x : W} (hx : Nam x) : (dot x).dropLast = hole [H, 0] (some x) := (dot_hole hx).1
theorem valW_dot {c : Nat} {x : W} (hx : Nam x) : valW ss c (dot x) = fill (hole [H, 0] (some x)) (valT ss c) := by
  have e := dot_eq hx
  unfold valW valT; cases row ss c with
  | some s => simp only [sub_eq, hole, suf, List.append_nil] at e ⊢; rw [e]
  | none => simp only; rw [← (dot_hole hx).2, e]; simp [fill, H]
theorem splitW_dot {c : Nat} {x : W} (hx : Nam x) : splitW ss c (dot x) = fill (hole [H, 0] (some x)) (splT ss c) := by
  have e := dot_eq hx
  unfold splitW splT; cases row ss c with
  | some s => simp only [sub_eq, hole, suf, List.append_nil] at e ⊢; rw [e]
  | none => rfl
-- Lean 4.37 would decide `∀ c ∈ list` over all 2^64 numbers (`UInt64.instDecidableForall`): the list's elements first
attribute [local instance 2000] List.decidableBAll

theorem tyW_noH (Wd : World t ss P u) (c : Nat) : ∀ w ∈ tyW ss c, w ≠ 256 := by
  unfold tyW; cases e : row ss c with
  | none =>
    have : ∀ l ∈ ([[36], [37, 38], [35], [3]] : List W), ∀ w ∈ l, w ≠ 256 := by decide
    intro w hw; simp only at hw
    split at hw
    · exact this [36] (by simp) w hw
    · split at hw
      · exact this [37, 38] (by simp) w hw
      · split at hw
        · exact this [35] (by simp) w hw
        · exact this [3] (by simp) w hw
  | some s =>
    unfold row at e; split at e
    · cases e
    · exact Wd.th _ _ e

/-- what the names of the fields cost at most -/
def cost (l : List Fld) : Nat := (l.map fun f => f.name.length + 2).sum
theorem t247_ok (ht : Txt t) (z : UInt64) (hz : z = 0 ∨ z = 1) : ∀ (l : List Fld) (n : Nat) (u : Buf) (a b : UInt64), l.length < n → World t ss P u → Rows (FldR t ss P) u a b l → b.toNat < 2 ^ 62 → a.toNat ≤ b.toNat →
    b.toNat = a.toNat + 2 * l.length → u.length + 16777217 * cost l < 2 ^ 62 →
    t247 n t a b z u = u ++ sep (16 - z) (l.map fun f => if z = 0 then tyW ss f.ty else f.val) ∧ (sep (16 - z) (l.map fun f => if z = 0 then tyW ss f.ty else f.val)).length ≤ 16777217 * cost l
  | _, 0, _, _, _, h, _, _, _, _, _, _ => by omega
  | [], n + 1, u, a, b, _, _, _, _, _, hb, _ => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at hb; omega
    simp [t247, this, sep]
  | f :: l, n + 1, u, a, b, hn, Wd, R, hb62, hab, hb, hu => by
    cases R with | cons R1 R2 R3 =>
    rename_i x p
    obtain ⟨x0, N, T, V⟩ := R2
    have hl : a < b := UInt64.lt_iff_toNat_lt.2 (by simp at hb; omega)
    have cs : cost (f :: l) = f.name.length + 2 + cost l := by simp [cost]
    rw [cs] at hu
    have r0 := R1.rd0 (by simp); have r1 := R1.rdb (by omega) 1 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r0 r1
    have Nx := N.nam ht
    have hL := hole_len Nx
    obtain ⟨_, _, _, _, _, a0, a1, a2, a3, S1, -, -, U0, U1, -, S2, S3, S4, S5⟩ := T.trow Wd
    have w6 := S1.rdb (by omega) 6 (by simp); have w7 := S1.rdb (by omega) 7 (by simp); have w8 := S1.rdb (by omega) 8 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w6 w7 w8
    have hs : Suf t x (some f.name) := ⟨x0, N⟩
    -- the words of this field
    have one : t244 16777216 t (bget u (p + 6 + z)) (bget u (p + 6 + z + 1)) x u = u ++ (if z = 0 then tyW ss f.ty else f.val) ∧
        (if z = 0 then tyW ss f.ty else f.val).length ≤ 16777216 * (f.name.length + 1) := by
      rcases hz with rfl | rfl
      · have e1 : p + 6 + 0 = p + 6 := by simp
        have e2 : p + 6 + 1 = p + 7 := by rw [UInt64.add_assoc]; rfl
        have B : (tyW ss f.ty).length * (hole [H, 0] (some f.name)).length ≤ 16777216 * (f.name.length + 1) := by rw [hL]; exact Nat.mul_le_mul_right _ (by omega)
        have G := t244_big ht.1 hs (by omega) (tyW ss f.ty) 16777216 u a0 a1 (by omega) U0 S2 (by omega)
        have F := fill_len (w := hole [H, 0] (some f.name)) (by omega) (tyW ss f.ty)
        rw [fill_id (tyW_noH Wd f.ty)] at G F
        simp only [e1, e2, w6, w7, ite_true]; exact ⟨G, by omega⟩
      · have e1 : p + 6 + 1 = p + 7 := by rw [UInt64.add_assoc]; rfl
        have e2 : p + 7 + 1 = p + 8 := by rw [UInt64.add_assoc]; rfl
        have B : (valT ss f.ty).length * (hole [H, 0] (some f.name)).length ≤ 16777216 * (f.name.length + 1) := by rw [hL]; exact Nat.mul_le_mul_right _ (by omega)
        have G := t244_big ht.1 hs (by omega) (valT ss f.ty) 16777216 u a1 a2 (by omega) U1 S3 (by omega)
        have F := fill_len (w := hole [H, 0] (some f.name)) (by omega) (valT ss f.ty)
        rw [← valW_dot Nx, ← V] at G F
        simp only [e1, e2, w7, w8, show ¬ ((1 : UInt64) = 0) by decide, ite_false]; exact ⟨G, by omega⟩
    obtain ⟨o1, o2⟩ := one
    have aa : (a + 2).toNat = a.toNat + 2 := by rw [toU (by simp; omega)]; rfl
    simp only [t247, hl, ite_true, r0, r1, o1]
    generalize hw : (if z = 0 then tyW ss f.ty else f.val) = w at *
    have LL : l.length < n := by simpa using hn
    simp only [List.length_cons] at hb
    have mono : 16777216 * (f.name.length + 1) + 1 ≤ 16777217 * (f.name.length + 2) := by omega
    cases l with
    | nil =>
      have h2 : ¬ a + 2 < b := by rw [UInt64.lt_iff_toNat_lt, aa]; simp at hb; omega
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [h2, ite_false, t247, List.map_cons, List.map_nil, sep, cs, hw]
      exact ⟨trivial, by simp [cost]; omega⟩
    | cons g l =>
      have h2 : a + 2 < b := by rw [UInt64.lt_iff_toNat_lt, aa]; simp at hb; omega
      simp only [h2, ite_true]
      have E : t26 (u ++ w) (16 - z) = u ++ (w ++ [16 - z]) := by simp [bpush]
      obtain ⟨I1, I2⟩ := t247_ok ht z hz (g :: l) n (u ++ (w ++ [16 - z])) (a + 2) b LL (Wd.app _) (R3.app _) hb62 (by omega) (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
      rw [E, I1]
      simp only [List.map_cons, sep, cs, hw] at I2 ⊢
      refine ⟨by simp, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega

/-! ### the `let`s that split a structure -/
/-- the name that is split by the `let` number `j` -/
def curN : Nat → W | 0 => [H, 0] | j + 1 => rest j
theorem t52_ok : ∀ (n : Nat) (j : UInt64) (o : W), j.toNat < n → t52 n j o = o ++ (List.replicate j.toNat [1, 36]).flatten
  | 0, _, _, h => by omega
  | n + 1, j, o, h => by
    simp only [t52, beq_iff_eq]
    by_cases j0 : j = 0
    · subst j0; simp
    · have jp : 0 < j.toNat := Nat.pos_of_ne_zero fun h => j0 (UInt64.toNat_inj.1 (by simpa using h))
      have e : (j - 1).toNat = j.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
      simp only [j0, ite_false]; rw [t52_ok n (j - 1) _ (by omega), e]
      obtain ⟨k, hk⟩ : ∃ k, j.toNat = k + 1 := ⟨j.toNat - 1, by omega⟩
      rw [hk]; simp [bpush, List.replicate_succ]
theorem t248_ok {j : UInt64} (hj : j.toNat < 16777216) (u : Buf) : t248 j u = u ++ curN j.toNat := by
  simp only [t248, beq_iff_eq]
  by_cases j0 : j = 0
  · subst j0; simp [bpush, curN, H]
  · have jp : 0 < j.toNat := Nat.pos_of_ne_zero fun h => j0 (UInt64.toNat_inj.1 (by simpa using h))
    obtain ⟨k, hk⟩ : ∃ k, j.toNat = k + 1 := ⟨j.toNat - 1, by omega⟩
    simp only [j0, ite_false, t52_ok _ _ _ hj, hk]; simp [bpush, curN, rest, H]
theorem curN_len (j : Nat) : (curN j).length ≤ 2 * j + 4 := by
  cases j with
  | zero => simp [curN]
  | succ j => simp [curN, rest]; omega
theorem t243_ok (ht : Txt t) {x : UInt64} {n : W} (x0 : x ≠ 0) (N : Nm t x n) (u : Buf) : t243 t x u = u ++ dot n := by
  have hs : Suf t x (some n) := ⟨x0, N⟩
  rw [← (dot_hole (N.nam ht)).2, (dot_hole (N.nam ht)).1]
  simp [t243, t204_eq ht.1 hs, bpush, H]
theorem dot_len {x : W} (hx : Nam x) : (dot x).length ≤ x.length + 2 := by obtain ⟨m, rfl, -⟩ := hx; simp [dot]
/-- what the splits cost at most -/
def cost2 : List Fld → Nat | [] => 0 | f :: l => 2 * f.name.length + 134217728 + cost2 l
theorem cost2_cons (f : Fld) (l : List Fld) : cost2 (f :: l) = 2 * f.name.length + 134217728 + cost2 l := by rw [cost2]

theorem t249_ok (ht : Txt t) : ∀ (l : List Fld) (n : Nat) (u : Buf) (a b j : UInt64), l ≠ [] → l.length < n → Rows (FldR t ss P) u a b l → b.toNat = a.toNat + 2 * l.length → b.toNat < 2 ^ 62 →
    j.toNat + l.length < 16777216 → u.length + cost2 l < 2 ^ 62 →
    t249 n t a b j u = u ++ splits j.toNat (curN j.toNat) l ∧ (splits j.toNat (curN j.toNat) l).length ≤ cost2 l
  | _, 0, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | [], _ + 1, _, _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | [f], n + 1, u, a, b, j, _, hn, R, hb, hb62, hj, hu => by
    cases R with | cons R1 R2 R3 =>
    obtain ⟨x0, N, T, V⟩ := R2
    have r0 := R1.rd0 (by simp); simp only [List.getD_cons_zero] at r0
    simp only [List.length_cons, List.length_nil] at hb hj
    have aa : (a + 2).toNat = a.toNat + 2 := by rw [toU (by simp; omega)]; rfl
    have h2 : ¬ a + 2 < b := by rw [UInt64.lt_iff_toNat_lt, aa]; omega
    simp only [t249, h2, ite_false, r0, t243_ok ht x0 N, t248_ok (show j.toNat < 16777216 by omega)]
    have c := curN_len j.toNat; have d := dot_len (N.nam ht)
    exact ⟨by simp [bpush, splits], by rw [cost2_cons]; simp [splits]; omega⟩
  | f :: g :: l, n + 1, u, a, b, j, _, hn, R, hb, hb62, hj, hu => by
    have R0 := R
    cases R with | cons R1 R2 R3 =>
    rename_i x p
    have R3' := R3
    cases R3' with | cons Q1 Q2 Q3 =>
    rename_i y p2
    obtain ⟨x0, N, T, V⟩ := R2
    obtain ⟨y0, N2, T2, V2⟩ := Q2
    simp only [List.length_cons] at hb hj hn
    have aa : (a + 2).toNat = a.toNat + 2 := by rw [toU (by simp; omega)]; rfl
    have a4 : (a + 4).toNat = a.toNat + 4 := by rw [toU (by simp; omega)]; rfl
    have j1 : (j + 1).toNat = j.toNat + 1 := by rw [toU (by simp; omega)]; rfl
    have r0 := R1.rd0 (by simp); have q0 := Q1.rd0 (by simp); simp only [List.getD_cons_zero] at r0 q0
    have h2 : a + 2 < b := by rw [UInt64.lt_iff_toNat_lt, aa]; omega
    have ab : a + 4 = b ↔ l = [] := by
      rw [← UInt64.toNat_inj, a4, hb]
      constructor
      · intro h; exact List.eq_nil_of_length_eq_zero (by omega)
      · rintro rfl; rfl
    have c := curN_len j.toNat; have c1 := curN_len (j.toNat + 1); have d := dot_len (N.nam ht); have d2 := dot_len (N2.nam ht)
    simp only [t249, h2, ite_true, r0, q0, t243_ok ht x0 N, t243_ok ht y0 N2, t248_ok (show j.toNat < 16777216 by omega), t248_ok (show (j + 1).toNat < 16777216 by omega), beq_iff_eq, ab]
    cases l with
    | nil =>
      simp only [ite_true]
      exact ⟨by simp [bpush, splits], by rw [cost2_cons, cost2_cons]; simp [splits]; omega⟩
    | cons k l =>
      simp only [show ¬ (k :: l = []) by simp, ite_false]
      have cc : cost2 (f :: g :: k :: l) = 2 * f.name.length + 134217728 + cost2 (g :: k :: l) := cost2_cons _ _
      rw [cc] at hu
      simp only [List.length_cons] at hn hj hb
      have E : t26 (t26 (t26 (t26 (t26 (t26 u 2) 6 ++ dot f.name) 15 ++ curN (j + 1).toNat) 7) 9 ++ curN j.toNat) 13 =
          u ++ ([2, 6] ++ dot f.name ++ [15] ++ curN (j.toNat + 1) ++ [7, 9] ++ curN j.toNat ++ [13]) := by rw [j1]; simp [bpush]
      have lw : ([2, 6] ++ dot f.name ++ [15] ++ curN (j.toNat + 1) ++ [7, 9] ++ curN j.toNat ++ [13]).length ≤ 2 * f.name.length + 134217728 := by simp; omega
      rw [E]
      obtain ⟨I1, I2⟩ := t249_ok ht (g :: k :: l) n (u ++ ([2, 6] ++ dot f.name ++ [15] ++ curN (j.toNat + 1) ++ [7, 9] ++ curN j.toNat ++ [13])) (a + 2) b (j + 1) (by simp) (by simp; omega) (R3.app _)
        (by simp; omega) hb62 (by simp; omega) (by rw [List.length_append]; omega)
      rw [j1] at I1 I2
      have S : splits j.toNat (curN j.toNat) (f :: g :: k :: l) = ([2, 6] ++ dot f.name ++ [15] ++ curN (j.toNat + 1) ++ [7, 9] ++ curN j.toNat ++ [13]) ++ splits (j.toNat + 1) (curN (j.toNat + 1)) (g :: k :: l) := by
        simp [splits, curN]
      rw [I1, S, cc]
      exact ⟨by simp, by rw [List.length_append]; omega⟩

/-- `t250`: a structure in a field is split too -/
theorem t250_ok (ht : Txt t) : ∀ (l : List Fld) (n : Nat) (u : Buf) (a b : UInt64), l.length < n → World t ss P u → Rows (FldR t ss P) u a b l → b.toNat = a.toNat + 2 * l.length → b.toNat < 2 ^ 62 →
    u.length + 16777217 * cost l < 2 ^ 62 →
    t250 n t a b u = u ++ (l.map fun f => splitW ss f.ty (dot f.name)).flatten ∧ ((l.map fun f => splitW ss f.ty (dot f.name)).flatten).length ≤ 16777217 * cost l
  | _, 0, _, _, _, h, _, _, _, _, _ => by omega
  | [], n + 1, u, a, b, _, _, _, hb, _, _ => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at hb; omega
    simp [t250, this]
  | f :: l, n + 1, u, a, b, hn, Wd, R, hb, hb62, hu => by
    cases R with | cons R1 R2 R3 =>
    rename_i x p
    obtain ⟨x0, N, T, V⟩ := R2
    have hl : a < b := UInt64.lt_iff_toNat_lt.2 (by simp at hb; omega)
    have cs : cost (f :: l) = f.name.length + 2 + cost l := by simp [cost]
    rw [cs] at hu ⊢
    have r0 := R1.rd0 (by simp); have r1 := R1.rdb (by omega) 1 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r0 r1
    have Nx := N.nam ht
    have hL := hole_len Nx
    obtain ⟨_, _, _, _, _, a0, a1, a2, a3, S1, -, -, U0, U1, U2, S2, S3, S4, S5⟩ := T.trow Wd
    have w8 := S1.rdb (by omega) 8 (by simp); have w9 := S1.rdb (by omega) 9 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w8 w9
    have B : (splT ss f.ty).length * (hole [H, 0] (some f.name)).length ≤ 16777216 * (f.name.length + 1) := by rw [hL]; exact Nat.mul_le_mul_right _ (by omega)
    have G := t244_big ht.1 (s := some f.name) ⟨x0, N⟩ (by omega) (splT ss f.ty) 16777216 u a2 a3 (by omega) U2 S4 (by omega)
    have F := fill_len (w := hole [H, 0] (some f.name)) (by omega) (splT ss f.ty)
    rw [← splitW_dot Nx] at G F
    have aa : (a + 2).toNat = a.toNat + 2 := by rw [toU (by simp; omega)]; rfl
    simp only [t250, hl, ite_true, r0, r1, w8, w9, G]
    simp only [List.length_cons] at hb hn
    obtain ⟨I1, I2⟩ := t250_ok ht l n (u ++ splitW ss f.ty (dot f.name)) (a + 2) b (by omega) (Wd.app _) (R3.app _) (by omega) hb62 (by rw [List.length_append]; omega)
    rw [I1]; simp only [List.map_cons, List.flatten_cons, List.length_append]
    exact ⟨by simp, by omega⟩
end TypSound

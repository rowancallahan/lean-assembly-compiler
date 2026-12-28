/- Nano/Lexer/TypAll: all declarations (`t253`) against `TypSpec.top`, with a bound on what is written. -/
import Nano.Lexer.TypSize
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-- a value with zeros is at most 18 times as long as its template with a name of two words or more -/
theorem zer_len {n : W} (h : 2 ≤ n.length) : ∀ (b : Bool) (T : W), (zer b T).length ≤ 18 * (sub n T).length
  | b, [] => by cases b <;> simp [zer]
  | true, [_] => by simp [zer]
  | true, w :: c :: r => by
    have i1 := zer_len h false (c :: r); have i2 := zer_len h true r
    have e : ∀ w r, (sub n r).length ≤ (sub n (w :: r)).length := fun w r => by simp [sub]
    have e1 := e w (c :: r); have e2 := e c r
    rw [zer]; split <;> omega
  | false, w :: r => by
    have e : sub n (w :: r) = (if w = H then n.dropLast else [w]) ++ sub n r := by simp [sub]
    rw [e, List.length_append]
    by_cases k : w = H
    · have ih := zer_len h true r
      simp only [zer, k, ite_true, List.length_append, ctrW_len, List.length_dropLast]; omega
    · have ih := zer_len h false r
      simp only [zer, k, ite_false, List.length_cons, List.length_nil]; omega
theorem dot_ge (n : W) : 2 ≤ (dot n).length := by unfold dot; simp
theorem sub_one {n : W} (h : n ≠ []) : (sub n [H, 0]).length = n.length := by have := List.length_pos_iff.2 h; simp [sub, H]; omega
theorem Rows.mem {α} {R : α → UInt64 → UInt64 → Prop} {a b : UInt64} {l : List α} (H : Rows R u a b l) : ∀ f ∈ l, ∃ x p, R f x p := by
  induction H with
  | nil => simp
  | cons _ h _ ih => intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact ⟨_, _, h⟩; exact ih f hf
theorem id_len {l m r : W} (h : identTok l = some (m, r)) : l.length = m.length + r.length := by
  have := splitTok_app (l := 14 :: l) (a := 14 :: m) (r := r) (by simp [splitTok, h])
  have := congrArg List.length this; simp at this; omega
theorem World.small (L : t.length < 16777216) (Wd : World t ss P u) : Small ss := by
  have T : ∀ c s, TypSpec.row ss c = some s → ∃ p, TyR P c p ∧ ss[c - 5]? = some s := by
    intro c s h
    unfold TypSpec.row at h; split at h
    · cases h
    · have : c - 5 < P.length := by rw [Wd.len]; exact (List.getElem?_eq_some_iff.1 h).1
      exact ⟨P[c - 5], .inr ⟨by omega, List.getElem?_eq_getElem this⟩, h⟩
  constructor
  · intro c
    cases e : TypSpec.row ss c with
    | none => simp only [tyW, e]; (repeat' split) <;> decide
    | some s =>
      obtain ⟨p, h, -⟩ := T c s e
      obtain ⟨_, _, _, _, _, a0, a1, a2, a3, -, -, -, -, -, -, S2, S3, S4, S5⟩ := h.trow Wd; omega
  · intro c s e
    obtain ⟨p, h, h2⟩ := T c s e
    obtain ⟨_, _, _, _, _, a0, a1, a2, a3, -, -, -, -, -, -, S2, S3, S4, S5⟩ := h.trow Wd
    have q := Wd.sum _ _ h2
    simp only [valT, splT, e] at S3 S4
    exact ⟨by omega, by omega, by omega⟩
  · intro c
    have K : ((flds ss c).map fun f => (zeroW ss f.ty).length + 1).sum ≤ 18 * ((flds ss c).map fun f => f.val.length + 1).sum ∧ ((flds ss c).map fun f => f.val.length + 1).sum ≤ 16777216 := by
      cases e : TypSpec.row ss c with
      | none => simp [flds, e]
      | some s =>
        obtain ⟨p, h, h2⟩ := T c s e
        obtain ⟨_, _, _, _, _, a0, a1, a2, a3, -, -, R, -, -, -, S2, S3, S4, S5⟩ := h.trow Wd
        have q := Wd.sum _ _ h2
        simp only [valT, splT, e] at S3 S4
        constructor
        · have M : ∀ f ∈ flds ss c, (zeroW ss f.ty).length ≤ 18 * f.val.length := fun f hf => by
            obtain ⟨x, p, -, -, -, hv⟩ := R.mem f hf
            rw [hv]; unfold zeroW valW
            cases TypSpec.row ss f.ty with
            | some s => exact zer_len (dot_ge _) _ _
            | none => have := zer_len (dot_ge f.name) false [H, 0]; rw [sub_one (by have := dot_ge f.name; rintro e; rw [e] at this; simp at this)] at this; exact this
          clear R e h
          generalize flds ss c = l at M ⊢
          induction l with
          | nil => simp
          | cons f l ih => have := M f (by simp); have := ih fun f hf => M f (by simp [hf]); simp only [List.map_cons, List.sum_cons]; omega
        · have : ((flds ss c).map fun f => f.val.length + 1).sum ≤ (s.flds.map fun f => f.val.length + 1).sum := by
            simp only [flds, e]; split
            · exact Nat.le_refl _
            · exact sub_sum ((List.tail_sublist _).map _)
          omega
    omega
  · intro c s e
    obtain ⟨p, h, h2⟩ := T c s e
    have hk : P[c - 5]? = some p := by
      rcases h with h | ⟨h1, h3⟩
      · have : c < 5 := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        unfold TypSpec.row at e; rw [ite_eq_left this] at e; cases e
      · exact h3
    obtain ⟨_, x, -, -, m, r, h4, h5, -⟩ := Wd.nam _ _ _ hk h2
    rw [h4]; have := id_len h5; simp only [List.length_drop] at this; simp only [List.length_cons]; omega

/-- what is known at a declaration: `u` has the rows of the types `ss` and the defs `ds`, unless it is too long -/
def Inv (t : Buf) (ss : List S) (ds : List D) (h : UInt64) (u : Buf) : Prop := 60 ≤ u.length ∧ u.length < 2 ^ 62 ∧
  (u.length ≤ 16777216 → ∃ P, World t ss P u ∧ Scope t ss P ds u h [] ∧ h.toNat < 33554432 ∧ (ss = [] → bget u 0 = 0))
/-- **the declarations**: from `i` on `t253` writes what `top` says, or nothing -/
theorem t253_ok (ht : Txt t) : ∀ (n F : Nat) (ss : List S) (ds : List D) (h i : UInt64) (u o : Buf), Inv t ss ds h u → OptOk t ss → i.toNat ≤ t.length → t.length - i.toNat < F →
    t253 n t h i u o = [] ∨ ∃ w, top F ss ds (t.drop i.toNat) = some w ∧ t253 n t h i u o = o ++ w ∧ w.length ≤ 34359738368 * (t.length - i.toNat)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => .inl rfl
  | n + 1, 0, _, _, _, _, _, _, _, _, _, h => by omega
  | n + 1, F + 1, ss, ds, h, i, u, o, ⟨h20, h62, inv⟩, hO, hi, hF => by
    have L := ht.1
    -- a new type and the declarations after it
    have next : ∀ (P : List UInt64) (s : S) (p : UInt64 × Buf), s.opt = false → NewT t ss P ds s p.2 → i.toNat < p.1.toNat → p.1.toNat ≤ t.length →
        nxt n t p o = [] ∨ ∃ w, (top F (addT ss s) ds (t.drop p.1.toNat)).map (defT ss s (t.drop p.1.toNat) ++ ·) = some w ∧ nxt n t p o = o ++ w ∧ w.length ≤ 34359738368 * (t.length - i.toNat) := by
      intro P s ⟨k, u2⟩ ho ⟨g1, g2, g3⟩ k1 k2
      simp only at g1 g2 g3 k1 k2 ⊢
      have J := t389_ok (ds := ds) (P := P) ht (i := k) (p := bsize u2 - 13) hO (fun _ => ho) rfl g1 g2 g3 o
      unfold nxt; simp only
      generalize t389 t (bsize u2 - 13) k u2 o = q at J ⊢
      obtain ⟨u3, o3⟩ := q
      simp only at J ⊢
      obtain ⟨J1, J2, J3, J4⟩ := J
      have IH := t253_ok ht n F (addT ss s) ds (bsize u3 - 13) k u3 o3 ⟨by omega, J2, fun sm => by
        obtain ⟨-, P', a, b, c⟩ := J4 sm; exact ⟨P', a, b, c, fun h => absurd h addT_ne⟩⟩ (hO.new fun _ => ho) k2 (by omega)
      by_cases sm : u3.length ≤ 16777216
      · obtain ⟨e, P', W1, -⟩ := J4 sm
        rcases IH with Z | ⟨w, f1, f2, f3⟩
        · exact .inl Z
        have dl := defT_len ((g3 (by omega)).1.small L) (W1.small L) (t.drop k.toNat)
        exact .inr ⟨_, by rw [f1]; rfl, by rw [f2, e, List.append_assoc], by rw [List.length_append]; omega⟩
      · by_cases ke : t.length ≤ k.toNat
        · rcases IH with Z | ⟨w, f1, f2, f3⟩
          · exact .inl Z
          rw [List.drop_eq_nil_of_le ke] at f1 ⊢
          exact .inr ⟨w, by rw [f1, defT_nil]; rfl, by rw [f2, J3 ke], by omega⟩
        · left
          cases n with
          | zero => rfl
          | succ n =>
            rw [t253_eq]
            have k0 : ¬ k = 0 := fun e => by rw [e] at k1; simp at k1
            have kt : k < bsize t := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]; omega
            rw [ite_eq_right (by simp [k0]), ite_eq_left kt]
            by_cases hz : newC t u3 (bsize u3 - 13) k = 0
            · rw [ite_eq_left (by simp [hz])]; rfl
            · exact absurd (newC_ok (ss := []) (P := []) (ds := []) ht (by omega) J2 (fun h => absurd h sm) hz).1 sm
    rw [t253_eq]
    by_cases i0 : i = 0
    · rw [ite_eq_left (by simp [i0])]; exact .inl rfl
    rw [ite_eq_right (by simp [i0])]
    have lt : i < bsize t ↔ i.toNat < t.length := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]
    by_cases hl : i.toNat < t.length
    rotate_left
    · -- the end
      rw [ite_eq_right (fun h => hl (lt.1 h))]
      exact .inr ⟨[], by rw [List.drop_eq_nil_of_le (by omega)]; rfl, by simp, by simp⟩
    rw [ite_eq_left (lt.2 hl)]
    have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
    by_cases hz : newC t u h i = 0
    · rw [ite_eq_left (by simp [hz])]; exact .inl rfl
    rw [ite_eq_right (by simp [hz])]
    have small : u.length ≤ 16777216 := by
      by_cases sm : u.length ≤ 16777216
      · exact sm
      · exact absurd (newC_ok (ss := []) (P := []) (ds := []) ht hl h62 (fun h => absurd h sm) hz).1 sm
    obtain ⟨P, Wd, Sc, hh, fl⟩ := inv small
    obtain ⟨-, -, m, h0, g1, g2, g3, hn, hsl, hm, Nn, hc, hd, ok, an⟩ := newC_ok ht hl h62 (fun _ => ⟨Wd, Sc, hh⟩) hz
    have i20 : i + 2 ≠ 0 := fun e => by rw [e] at g3; simp at g3
    have D : t.drop i.toNat = bget t i :: t.drop (i + 1).toNat := by rw [i1, drop_cons' hl, BufL.bget_eq_getD]
    generalize t0 t (i + 1) = j at *
    have lm : (14 :: m).length = j.toNat - (i + 1).toNat := by rw [← hsl]; exact slice_len (by omega) g2
    simp only [List.length_cons] at lm
    have lm' : m.length + 2 ≤ j.toNat := by omega
    by_cases q87 : bget t i = 105
    · rw [ite_eq_left (by simp [q87])]
      rcases strC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) g2 (by omega) i20 Nn hm hd fl with Z | ⟨fs, r1, e1, e2, e3, e4, e5, e6, e7⟩
      · unfold nxt; rw [Z, t253_zero]; exact .inl rfl
      generalize strC 16777216 t u h i j = p at *
      rw [D, q87, top_str hn ok an e1 e2 e3 e4]
      exact next P _ p rfl e7 (by omega) e6
    rw [ite_eq_right (by simp [q87])]
    by_cases q107 : bget t i = 107
    · rw [ite_eq_left (by simp [q107])]
      rcases enC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) g2 (by omega) i20 lm' Nn hm hd fl with Z | ⟨cs, r1, e0, e1, e2, e3, e4, e4a, e4b, e5, e6, e7⟩
      · unfold nxt; rw [Z, t253_zero]; exact .inl rfl
      generalize enC 16777216 t u h i j = p at *
      rw [D, q107, top_ind hn ok an e0 e1 e2 e3 e4 e4a e4b]
      exact next P _ p (by unfold ctrS; split <;> rfl) e7 (by omega) e6
    rw [ite_eq_right (by simp [q107])]
    by_cases q1 : bget t i = 1
    rotate_left
    · rw [ite_eq_right (by simp [q1])]; exact .inl rfl
    rw [ite_eq_left (by simp [q1])]
    have sn : slice t i.toNat j.toNat = [1] ++ (14 :: m) := by
      rw [slice_split (b := (i + 1).toNat) (by omega) (by omega), hsl, slice_one q1 (by decide) L]
    have IL := isLp_ok ht (by omega) Wd (j := j) Sc hh
    by_cases hf : isLp ss (t.drop j.toNat) = true
    · -- a loop
      have k1 : bget t j = 8 := by
        rcases Classical.em (bget t j = 8) with h | h
        · exact h
        · unfold isLp at hf; split at hf
          · rename_i e; exact absurd e (word_no h)
          · cases hf
      rw [ite_eq_left (by rw [IL, hf])]
      obtain ⟨a1, a2, a3⟩ := word_at k1 (by decide) L
      have sj : slice t j.toNat (j + 1).toNat = [8] := slice_one k1 (by decide) L
      rcases fuelC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) (j := j) (by omega) i0 (by omega) (by omega) Nn hc hd o with Z | ⟨ps, c, w, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      · rw [Z, t253_zero]; exact .inl rfl
      generalize fuelC 16777216 t u h i j o = p at *
      have TF : top (F + 1) ss ds (t.drop i.toNat) = (headFuel ss ds (14 :: m) (t.drop (j + 1).toNat)).bind fun (ps, c, w, r4) => (top F ss (ds ++ [⟨14 :: m, ps, c⟩]) r4).map fun o => [1] ++ (14 :: m) ++ [8] ++ w ++ o := by
        rw [D, q1]; exact top_fuel (by rw [hn, a3]) ok an (by rw [← a3]; exact hf)
      rw [TF, e1]
      rcases t253_ok ht n F ss (ds ++ [⟨14 :: m, ps, c⟩]) p.2.2 (bget p.1 (bsize p.1 - 1)) p.1 p.2.1 ⟨e5, by omega, fun _ => ⟨P, e7, e8, e9, fun h => by rw [e10, fl h]⟩⟩ hO e4 (by omega) with Z | ⟨w2, f1, f2, f3⟩
      · exact .inl Z
      · refine .inr ⟨_, by simp only [Option.bind_some, f1, Option.map_some]; rfl, ?_, ?_⟩
        · rw [f2, e2, slice_split (b := j.toNat) (by omega) (by omega), sn, sj]; simp
        · have := (headFuel_len (Wd.small L) e1).2; simp only [List.length_drop] at this; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · -- another def
      rw [ite_eq_right (by rw [IL]; exact hf)]
      rcases defC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) (j := j) (by omega) g2 Nn hc hd o with Z | ⟨bs, c, w, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      · rw [Z, t253_zero]; exact .inl rfl
      generalize defC 16777216 t u h i j o = p at *
      have TF : top (F + 1) ss ds (t.drop i.toNat) = (headDef ss ds (t.drop j.toNat)).bind fun (bs, c, w, r4) => (top F ss (ds ++ [⟨14 :: m, bs.map (·.2), c⟩]) r4).map fun o => [1] ++ (14 :: m) ++ w ++ o := by
        rw [D, q1]; exact top_def hn ok an (by simpa using hf)
      rw [TF, e1]
      rcases t253_ok ht n F ss (ds ++ [⟨14 :: m, bs.map (·.2), c⟩]) p.2.2.1 p.2.2.2 p.1 p.2.1 ⟨e5, by omega, fun _ => ⟨P, e7, e8, e9, fun h => by rw [e10, fl h]⟩⟩ hO e4 (by omega) with Z | ⟨w2, f1, f2, f3⟩
      · exact .inl Z
      · refine .inr ⟨_, by simp only [Option.bind_some, f1, Option.map_some]; rfl, ?_, ?_⟩
        · rw [f2, e2, sn]; simp
        · have := (headDef_len (Wd.small L) e1).2; simp only [List.length_drop] at this; simp only [List.length_append, List.length_cons, List.length_nil]; omega
end TypSound

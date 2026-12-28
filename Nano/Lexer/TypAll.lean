/- Nano/Lexer/TypAll: all declarations (`t253`) against `TypSpec.top`, with a bound on what is written. -/
import Nano.Lexer.TypSize
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem World.small (Wd : World t ss P u) : Small ss := by
  have T : ∀ c s, TypSpec.row ss c = some s → ∃ p, TyR P c p ∧ ss[c - 2]? = some s := by
    intro c s h
    unfold TypSpec.row at h; split at h
    · cases h
    · have : c - 2 < P.length := by rw [Wd.len]; exact (List.getElem?_eq_some_iff.1 h).1
      exact ⟨P[c - 2], .inr ⟨by omega, List.getElem?_eq_getElem this⟩, h⟩
  constructor
  · intro c
    cases e : TypSpec.row ss c with
    | none => simp [tyW, e]
    | some s =>
      obtain ⟨p, h, -⟩ := T c s e
      obtain ⟨_, _, _, _, _, a0, a1, a2, a3, -, -, -, -, -, -, S2, S3, S4, S5⟩ := h.trow Wd; omega
  · intro c s e
    obtain ⟨p, h, h2⟩ := T c s e
    obtain ⟨_, _, _, _, _, a0, a1, a2, a3, -, -, -, -, -, -, S2, S3, S4, S5⟩ := h.trow Wd
    have q := Wd.sum _ _ h2
    simp only [valT, splT, e] at S3 S4
    exact ⟨by omega, by omega, by omega⟩

/-- **the declarations**: from `i` on `t253` writes what `top` says, or nothing -/
theorem t253_ok (ht : Txt t) : ∀ (n F : Nat) (ss : List S) (P : List UInt64) (ds : List D) (h i : UInt64) (u o : Buf),
    (u.length ≤ 16777216 → World t ss P u ∧ Scope t ss P ds u h [] ∧ h.toNat < 33554432) → 20 ≤ u.length → u.length < 2 ^ 62 → i.toNat ≤ t.length → t.length - i.toNat < F →
    t253 n t h i u o = [] ∨ ∃ w, top F ss ds (t.drop i.toNat) = some w ∧ t253 n t h i u o = o ++ w ∧ w.length ≤ 33554432 * (t.length - i.toNat)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => .inl rfl
  | n + 1, 0, _, _, _, _, _, _, _, _, _, _, _, h => by omega
  | n + 1, F + 1, ss, P, ds, h, i, u, o, inv, h20, h62, hi, hF => by
    have L := ht.1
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
    obtain ⟨small, ⟨Wd, Sc, hh⟩, m, h0, g1, g2, g3, hn, hsl, hm, Nn, hc, hd, ok, an⟩ := newC_ok ht hl h62 inv hz
    have D : t.drop i.toNat = bget t i :: t.drop (i + 1).toNat := by rw [i1, drop_cons' hl, BufL.bget_eq_getD]
    generalize t0 t (i + 1) = j at *
    by_cases q87 : bget t i = 105
    · rw [ite_eq_left (by simp [q87])]
      rcases strC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) g2 (by omega) Nn hm hc hd with Z | ⟨fs, r1, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      · rw [Z, t253_zero]; exact .inl rfl
      generalize strC 16777216 t u h i j = p at *
      rw [D, q87, top_str hn ok an e1 e2 e3 e4]
      exact (t253_ok ht n F _ _ ds _ _ _ o e9 e7 e8 e6 (by omega)).imp id fun ⟨w, f1, f2, f3⟩ => ⟨w, f1, f2, by omega⟩
    rw [ite_eq_right (by simp [q87])]
    by_cases q107 : bget t i = 107
    · rw [ite_eq_left (by simp [q107])]
      rcases enC_ok (F := 16777216) rfl ht Wd Sc h20 small (i := i) g2 (by omega) Nn hm hc hd with Z | ⟨cs, r1, e0, e1, e2, e3, e4, e4a, e4b, e5, e6, e7, e8, e9⟩
      · rw [Z, t253_zero]; exact .inl rfl
      generalize enC 16777216 t u h i j = p at *
      rw [D, q107, top_ind hn ok an e0 e1 e2 e3 e4 e4a e4b]
      exact (t253_ok ht n F _ _ ds _ _ _ o (fun _ => e9) e7 e8 e6 (by omega)).imp id fun ⟨w, f1, f2, f3⟩ => ⟨w, f1, f2, by omega⟩
    rw [ite_eq_right (by simp [q107])]
    by_cases q1 : bget t i = 1
    rotate_left
    · rw [ite_eq_right (by simp [q1])]; exact .inl rfl
    rw [ite_eq_left (by simp [q1])]
    have lm : (14 :: m).length = j.toNat - (i + 1).toNat := by rw [← hsl]; exact slice_len (by omega) g2
    simp only [List.length_cons] at lm
    have sn : slice t i.toNat j.toNat = [1] ++ (14 :: m) := by
      rw [slice_split (b := (i + 1).toNat) (by omega) (by omega), hsl, slice_one q1 (by decide) L]
    by_cases hf : bget t j = 8 ∧ bget t (j + 1) = 35 ∧ bget t (j + 2) = 17
    · -- a fuel loop
      obtain ⟨k1, k2, k3⟩ := hf
      rw [ite_eq_left (by simp [k1, k2, k3])]
      obtain ⟨a1, a2, a3⟩ := word_at k1 (by decide) L
      obtain ⟨b1, b2, b3⟩ := word_at k2 (by decide) L
      obtain ⟨c1, c2, c3⟩ := word_at k3 (by decide) L
      have j2 : j + 1 + 1 = j + 2 := by rw [UInt64.add_assoc]; rfl
      have j3 : j + 2 + 1 = j + 3 := by rw [UInt64.add_assoc]; rfl
      rw [j2] at b2 b3; rw [j3] at c2 c3
      have sj : slice t j.toNat (j + 3).toNat = [8, 35, 17] := by
        simp only [slice, a3, b3, c3, show (j + 3).toNat - j.toNat = 3 by omega]; rfl
      rcases fuelC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) (j := j) (by omega) i0 (by omega) (by omega) Nn hc hd o with Z | ⟨ps, c, w, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      · rw [Z, t253_zero]; exact .inl rfl
      generalize fuelC 16777216 t u h i j o = p at *
      have TF : top (F + 1) ss ds (t.drop i.toNat) = (headFuel ss ds (14 :: m) (t.drop (j + 3).toNat)).bind fun (ps, c, w, r4) => (top F ss (ds ++ [⟨14 :: m, 1 :: ps, c⟩]) r4).map fun o => [1] ++ (14 :: m) ++ [8, 35, 17] ++ w ++ o := by
        rw [D, q1]; exact top_fuel (by rw [hn, a3, b3, c3]) ok an
      rw [TF, e1]
      rcases t253_ok ht n F ss P (ds ++ [⟨14 :: m, 1 :: ps, c⟩]) p.2.2 (bget p.1 (bsize p.1 - 1)) p.1 p.2.1 (fun _ => ⟨e7, e8, e9⟩) e5 (by omega) e4 (by omega) with Z | ⟨w2, f1, f2, f3⟩
      · exact .inl Z
      · refine .inr ⟨_, by simp only [Option.bind_some, f1, Option.map_some]; rfl, ?_, ?_⟩
        · rw [f2, e2, slice_split (b := j.toNat) (by omega) (by omega), sn, sj]; simp
        · have := (headFuel_len Wd.small e1).2; simp only [List.length_drop] at this; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · -- another def
      rw [ite_eq_right (by
        intro e; apply hf
        by_cases k1 : bget t j = 8
        · by_cases k2 : bget t (j + 1) = 35
          · simp only [k1, k2, beq_self_eq_true, ite_true, beq_iff_eq] at e; exact ⟨k1, k2, e⟩
          · simp [k1, k2] at e
        · simp [k1] at e)]
      rcases defC_ok (F := 16777216) rfl ht Wd Sc hh h20 small (i := i) (j := j) (by omega) g2 Nn hc hd o with Z | ⟨bs, c, w, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      · rw [Z, t253_zero]; exact .inl rfl
      generalize defC 16777216 t u h i j o = p at *
      have TF : top (F + 1) ss ds (t.drop i.toNat) = (headDef ss ds (t.drop j.toNat)).bind fun (bs, c, w, r4) => (top F ss (ds ++ [⟨14 :: m, bs.map (·.2), c⟩]) r4).map fun o => [1] ++ (14 :: m) ++ w ++ o := by
        rw [D, q1]; refine top_def hn ok an ?_
        intro r1 e; apply hf
        have k1 : bget t j = 8 := by
          rcases Classical.em (bget t j = 8) with h | h
          · exact h
          · exact absurd e (word_no h)
        obtain ⟨a1, a2, a3⟩ := word_at k1 (by decide) L
        rw [a3] at e; injection e with _ e
        have k2 : bget t (j + 1) = 35 := by
          rcases Classical.em (bget t (j + 1) = 35) with h | h
          · exact h
          · exact absurd e (word_no h)
        obtain ⟨b1, b2, b3⟩ := word_at k2 (by decide) L
        rw [b3] at e; injection e with _ e
        have j2 : j + 1 + 1 = j + 2 := by rw [UInt64.add_assoc]; rfl
        rw [j2] at e
        refine ⟨k1, k2, ?_⟩
        rcases Classical.em (bget t (j + 2) = 17) with h | h
        · exact h
        · exact absurd e (word_no h)
      rw [TF, e1]
      rcases t253_ok ht n F ss P (ds ++ [⟨14 :: m, bs.map (·.2), c⟩]) p.2.2.1 p.2.2.2 p.1 p.2.1 (fun _ => ⟨e7, e8, e9⟩) e5 (by omega) e4 (by omega) with Z | ⟨w2, f1, f2, f3⟩
      · exact .inl Z
      · refine .inr ⟨_, by simp only [Option.bind_some, f1, Option.map_some]; rfl, ?_, ?_⟩
        · rw [f2, e2, sn]; simp
        · have := (headDef_len Wd.small e1).2; simp only [List.length_drop] at this; simp only [List.length_append, List.length_cons, List.length_nil]; omega
end TypSound

/- Nano/Parser/NumPClass: the class check `u50`: slot loops, group loops, the marking rounds (`marked`).
(one file for the former NumP20 … NumP24; each part keeps its header, marked [name].) -/
import Nano.Parser.NumPBase
import Nano.Parser.NumPCol

/- [NumP20] the class check's slot loops (`u52`, `u53`, `u54`, `u59`) and `u57`. -/
namespace NumP
open C ParSpec OwnP

theorem u52_ok : ∀ (m : Nat) (L W g : Buf) (n : UInt64), W ++ L <+: g → g.length < 2 ^ 62 →
    u52 m g (u W.length) (u (W.length + L.length)) n = 1 → ∀ w ∈ L, w < n
  | 0, _, _, _, _, _, _, h => by simp [u52] at h
  | m + 1, [], W, g, n, _, _, _ => by simp
  | m + 1, w :: L, W, g, n, hv, hl, h => by
    have hl2 := hv.length_le; simp at hl2
    have c1 : (u W.length < u (W.length + (w :: L).length)) = True := by
      rw [u_lt' (by omega) (by simp; omega)]; simp
    have r1 : bget g (u W.length) = w := by
      rw [bget_pre hv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD]
    have e2 : u W.length + 1 = u (W ++ [w]).length := by simp [u1, u_add]
    have e3 : u (W.length + (w :: L).length) = u ((W ++ [w]).length + L.length) := by
      simp only [List.length_cons, List.length_append, List.length_nil]; congr 1; omega
    simp only [u52, c1, ite_true, r1] at h
    by_cases hw : w < n
    · rw [ite_eq_left hw, e2, e3] at h
      have := u52_ok m L (W ++ [w]) g n (by simpa using hv) hl h
      intro w' hw'; simp at hw'; rcases hw' with rfl | hw'
      · exact hw
      · exact this w' hw'
    · rw [ite_eq_right hw] at h; exact absurd h (by decide)

/-- `u59`: some slot is marked -/
theorem u59_ok (f : Buf) : ∀ (m : Nat) (L W g : Buf), W ++ L <+: g → g.length < 2 ^ 62 →
    u59 m f g (u W.length) (u (W.length + L.length)) = 2 ∨
      u59 m f g (u W.length) (u (W.length + L.length)) = w2 (L.any fun w => bget f w != 0)
  | 0, _, _, _, _, _ => Or.inl rfl
  | m + 1, [], W, g, hv, _ => by
    right
    have := hv.length_le; simp at this
    have : (u W.length < u (W.length + 0)) = False := by rw [u_lt' (by omega) (by omega)]; simp
    simp only [u59, List.length_nil, this, ite_false]; rfl
  | m + 1, w :: L, W, g, hv, hl => by
    have hl2 := hv.length_le; simp at hl2
    have c1 : (u W.length < u (W.length + (w :: L).length)) = True := by
      rw [u_lt' (by omega) (by simp; omega)]; simp
    have r1 : bget g (u W.length) = w := by
      rw [bget_pre hv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD]
    have e2 : u W.length + 1 = u (W ++ [w]).length := by simp [u1, u_add]
    have e3 : u (W.length + (w :: L).length) = u ((W ++ [w]).length + L.length) := by
      simp only [List.length_cons, List.length_append, List.length_nil]; congr 1; omega
    simp only [u59, c1, ite_true, r1]
    by_cases hw : bget f w = 0
    · rw [ite_eq_left (by simp [hw]), e2, e3]
      rcases u59_ok f m L (W ++ [w]) g (by simpa using hv) hl with h | h
      · exact Or.inl h
      · right; rw [h]; simp [hw]
    · rw [ite_eq_right (by simpa using hw)]; right; simp [hw, w2]

/-- `u53`: some slot was marked before round k -/
theorem u53_ok (f : Buf) (k : UInt64) : ∀ (m : Nat) (L W g : Buf), W ++ L <+: g → g.length < 2 ^ 62 →
    u53 m f g (u W.length) (u (W.length + L.length)) k = 2 ∨
      u53 m f g (u W.length) (u (W.length + L.length)) k = w2 (L.any fun w => bget f w != 0 && decide (bget f w < k))
  | 0, _, _, _, _, _ => Or.inl rfl
  | m + 1, [], W, g, hv, _ => by
    right
    have := hv.length_le; simp at this
    have : (u W.length < u (W.length + 0)) = False := by rw [u_lt' (by omega) (by omega)]; simp
    simp only [u53, List.length_nil, this, ite_false]; rfl
  | m + 1, w :: L, W, g, hv, hl => by
    have hl2 := hv.length_le; simp at hl2
    have c1 : (u W.length < u (W.length + (w :: L).length)) = True := by
      rw [u_lt' (by omega) (by simp; omega)]; simp
    have r1 : bget g (u W.length) = w := by
      rw [bget_pre hv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD]
    have e2 : u W.length + 1 = u (W ++ [w]).length := by simp [u1, u_add]
    have e3 : u (W.length + (w :: L).length) = u ((W ++ [w]).length + L.length) := by
      simp only [List.length_cons, List.length_append, List.length_nil]; congr 1; omega
    have ih := u53_ok f k m L (W ++ [w]) g (by simpa using hv) hl
    simp only [u53, c1, ite_true, r1]
    rw [e2, e3]
    by_cases hw : bget f w = 0
    · rw [ite_eq_left (by simp [hw])]
      rcases ih with h | h
      · exact Or.inl h
      · right; rw [h]; simp [hw]
    · rw [ite_eq_right (by simpa using hw)]
      by_cases hk : bget f w < k
      · rw [ite_eq_left hk]; right; simp [hw, hk, w2]
      · rw [ite_eq_right hk]
        rcases ih with h | h
        · exact Or.inl h
        · right; rw [h]; simp [hk]

/-- `u54`: mark the unmarked slots with k -/
def mk54 (k : UInt64) (f : Buf) (L : List UInt64) : Buf := L.foldl (fun f w => if bget f w == 0 then bset f w k else f) f

theorem u54_ok (k : UInt64) : ∀ (m : Nat) (L W g f : Buf), W ++ L <+: g → g.length < 2 ^ 62 →
    (u54 m f g (u W.length) (u (W.length + L.length)) k).2 = 1 →
      (u54 m f g (u W.length) (u (W.length + L.length)) k).1 = mk54 k f L
  | 0, _, _, _, _, _, _, h => by simp [u54] at h
  | m + 1, [], W, g, f, hv, _, _ => by
    have := hv.length_le; simp at this
    have : (u W.length < u (W.length + 0)) = False := by rw [u_lt' (by omega) (by omega)]; simp
    simp [u54, mk54]
  | m + 1, w :: L, W, g, f, hv, hl, h => by
    have hl2 := hv.length_le; simp at hl2
    have c1 : (u W.length < u (W.length + (w :: L).length)) = True := by
      rw [u_lt' (by omega) (by simp; omega)]; simp
    have r1 : bget g (u W.length) = w := by
      rw [bget_pre hv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD]
    have e2 : u W.length + 1 = u (W ++ [w]).length := by simp [u1, u_add]
    have e3 : u (W.length + (w :: L).length) = u ((W ++ [w]).length + L.length) := by
      simp only [List.length_cons, List.length_append, List.length_nil]; congr 1; omega
    simp only [u54, c1, ite_true, r1] at h ⊢
    rw [e2, e3] at h ⊢
    by_cases hw : bget f w = 0
    · rw [ite_eq_left (by simp [hw])] at h ⊢
      rw [u54_ok k m L (W ++ [w]) g _ (by simpa using hv) hl h]
      simp [mk54, hw]
    · rw [ite_eq_right (by simpa using hw)] at h ⊢
      rw [u54_ok k m L (W ++ [w]) g _ (by simpa using hv) hl h]
      simp [mk54, hw]

/-- `u57`: zero words j .. n -/
theorem u57_ok : ∀ (m : Nat) (b : Buf) (j n : Nat), j ≤ n → n < 2 ^ 62 → b.length < 2 ^ 62 → j ≤ b.length →
    (∀ i, i < j → b.getD i 0 = 0) → (u57 m b (u j) (u n)).2 = 1 →
    n ≤ (u57 m b (u j) (u n)).1.length ∧ (u57 m b (u j) (u n)).1.length ≤ max b.length n ∧
      ∀ i, i < n → (u57 m b (u j) (u n)).1.getD i 0 = 0
  | 0, _, _, _, _, _, _, _, _, h => by simp [u57] at h
  | m + 1, b, j, n, hjn, hn, hb, hjb, hz, h => by
    have hc : (u j < u n) = (j < n) := u_lt' (by omega) (by omega)
    simp only [u57, hc] at h ⊢
    by_cases hlt : j < n
    · rw [ite_eq_left hlt] at h ⊢
      have e1 : u j + 1 = u (j + 1) := by rw [u1, u_add]
      have hw : u20 b (u j) 0 = OwnP.wr b j 0 := u20_eq b (by omega) (by omega) 0
      rw [e1, hw] at h ⊢
      have hl := OwnP.wr_length hjb (0 : UInt64)
      have ih := u57_ok m (OwnP.wr b j 0) (j + 1) n (by omega) hn (by omega) (by omega)
        (by intro i hi; rw [OwnP.wr_getD hjb]; split
            · rfl
            · exact hz i (by omega)) h
      exact ⟨ih.1, by have := ih.2.1; omega, ih.2.2⟩
    · rw [ite_eq_right hlt]
      dsimp only
      exact ⟨by omega, by omega, fun i hi => hz i (by omega)⟩

/- [NumP21] the class check's group loops (`u51`, `u55`, `u56`, `u58`) over the groups buffer `encG X`. -/
/-- the header words of a group record -/
def ghd (G : NumSpec.G) : List UInt64 := [u G.vs.length, u G.d, w2 G.ar]

/-- reading the record of G in `encG (A ++ G :: B)` -/
theorem rec_rd {A B : List NumSpec.G} {G : NumSpec.G} {g : Buf} (hg : g = encG (A ++ G :: B)) (hl : g.length < 2 ^ 62) :
    bget g (u (encG A).length) = u G.vs.length ∧ bget g (u (encG A).length + 1) = u G.d ∧
    bget g (u (encG A).length + 2) = w2 G.ar ∧ (encG A ++ ghd G) ++ G.vs.map u <+: g ∧
    u (encG A).length + 3 = u (encG A ++ ghd G).length ∧
    u (encG A ++ ghd G).length + u G.vs.length = u ((encG A ++ ghd G).length + (G.vs.map u).length) ∧
    (encG A ++ ghd G).length + (G.vs.map u).length = (encG (A ++ [G])).length ∧
    (encG A).length < g.length := by
  have hg' : g = (encG A ++ ghd G) ++ G.vs.map u ++ encG B := by
    rw [hg]; simp [encG, encGr, ghd]
  have hpre : (encG A ++ ghd G) ++ G.vs.map u <+: g := by rw [hg']; exact List.prefix_append _ _
  have hlen := hpre.length_le; simp [ghd] at hlen
  have r0 : bget g (u (encG A).length) = u G.vs.length := by
    rw [bget_pre hpre (by simp [ghd]) (by omega)]; simp [ghd, List.getD_eq_getElem?_getD]
  have r1 : bget g (u (encG A).length + 1) = u G.d := by
    rw [u1, u_add, bget_pre hpre (by simp [ghd]) (by omega)]
    simp [ghd, List.getD_eq_getElem?_getD]
  have r2 : bget g (u (encG A).length + 2) = w2 G.ar := by
    rw [u2, u_add, bget_pre hpre (by simp [ghd]) (by omega)]
    simp [ghd, List.getD_eq_getElem?_getD]
  refine ⟨r0, r1, r2, hpre, by simp [ghd, u3, u_add], by simp [u_add], ?_, by omega⟩
  simp [encG, encGr, ghd]; omega

theorem gend {g : Buf} {X : List NumSpec.G} (hg : g = encG X) (hl : g.length < 2 ^ 62) :
    ¬ (u (encG X).length < bsize g) := by
  rw [bsize_u, hg, u_lt' (by subst hg; omega) (by subst hg; omega)]; simp

theorem glt {g : Buf} {A : List NumSpec.G} (hl : g.length < 2 ^ 62) (h : (encG A).length < g.length) :
    u (encG A).length < bsize g := by
  rw [bsize_u, u_lt' (by omega) (by omega)]; exact h

/-- zeta-reduce only, at a location -/
macro "zeta_at" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp (config := {iota := false, proj := false, etaStruct := .none, beta := false, eta := false}) only $(loc)?)

/-- `u51`: every slot word is below n -/
theorem u51_ok {g : Buf} (n : UInt64) (hl : g.length < 2 ^ 62) : ∀ (m : Nat) (A B : List NumSpec.G), g = encG (A ++ B) →
    u51 m g (u (encG A).length) n = 1 → ∀ G ∈ B, ∀ v ∈ G.vs, u v < n
  | 0, _, _, _, h => by simp [u51] at h
  | m + 1, A, [], _, _ => by simp
  | m + 1, A, G :: B, hg, h => by
    obtain ⟨r0, -, -, hpre, e3, e4, e5, hlt⟩ := rec_rd hg hl
    simp only [u51, ite_eq_left (glt hl hlt), r0] at h
    rw [e3, e4] at h
    by_cases h52 : u52 16777216 g (u (encG A ++ ghd G).length) (u ((encG A ++ ghd G).length + (G.vs.map u).length)) n = 1
    · rw [ite_eq_left (by rw [h52]; rfl), e5] at h
      have ih := u51_ok n hl m (A ++ [G]) B (by simpa using hg) h
      have hs := u52_ok 16777216 _ _ g n hpre hl h52
      intro G' hG' v hv
      simp at hG'; rcases hG' with rfl | hG'
      · exact hs (u v) (by simp; exact ⟨v, hv, rfl⟩)
      · exact ih G' hG' v hv
    · rw [ite_eq_right (by simpa using h52)] at h; exact absurd h (by decide)

/-- a round of `marked q` selects a group -/
def sel (q k : UInt64) (f : Buf) (G : NumSpec.G) : Bool :=
  (u G.d == q) || (G.vs.map u).any fun w => bget f w != 0 && decide (bget f w < k)

/-- a round of `marked q` (k: the round's stamp), group by group -/
def rnd (q k : UInt64) : Buf → List NumSpec.G → Buf
  | f, [] => f
  | f, G :: B => rnd q k (if sel q k f G then mk54 k f (G.vs.map u) else f) B

theorem u55_ok {g : Buf} (q k : UInt64) (hl : g.length < 2 ^ 62) : ∀ (m : Nat) (A B : List NumSpec.G) (f : Buf),
    g = encG (A ++ B) → (u55 m f g (u (encG A).length) q k).2 = 1 → (u55 m f g (u (encG A).length) q k).1 = rnd q k f B
  | 0, _, _, _, _, h => by simp [u55] at h
  | m + 1, A, [], f, hg, _ => by
    rw [u55, ite_eq_right (gend (by simpa using hg) hl)]; simp [rnd]
  | m + 1, A, G :: B, f, hg, h => by
    obtain ⟨r0, r1, -, hpre, e3, e4, e5, hlt⟩ := rec_rd hg hl
    rw [u55] at h ⊢
    zeta_at at h ⊢
    rw [ite_eq_left (glt hl hlt), r0, r1, e3, e4] at h ⊢
    have ih := u55_ok q k hl m (A ++ [G]) B
    rw [← e5] at ih
    have hg2 : g = encG ((A ++ [G]) ++ B) := by simpa using hg
    rcases u53_ok f k 16777216 _ _ g hpre hl with h53 | h53
    · by_cases hq : (u G.d == q) = true
      · rw [ite_eq_left hq, ite_eq_right (kne (show ((1 : UInt64) == 2) = false from rfl)),
          ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at h ⊢
        have h54 := u54_ok k 16777216 _ _ g f hpre hl
        generalize u54 16777216 f g _ _ k = U at h h54 ⊢
        obtain ⟨f1, ok⟩ := U
        iota_only at h ⊢
        by_cases hok : ok = 1
        · subst hok
          rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at h ⊢
          have h54' := h54 rfl; simp only at h54'
          rw [ih f1 hg2 h, h54']
          simp [rnd, sel, hq]
        · rw [ite_eq_right (by simpa using hok)] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
      · rw [ite_eq_right hq, h53, ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at h
        exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    · rw [h53] at h ⊢
      have hsel : sel q k f G = ((u G.d == q) || (G.vs.map u).any fun w => bget f w != 0 && decide (bget f w < k)) := rfl
      cases hs : sel q k f G
      · have hq : (u G.d == q) = false := by simp [sel] at hs; simp [hs.1]
        have ha : ((G.vs.map u).any fun w => bget f w != 0 && decide (bget f w < k)) = false := by
          rw [hsel, hq, Bool.false_or] at hs; exact hs
        rw [ite_eq_right (kne hq), ha, ite_eq_right (kne (show (w2 false == 2) = false from rfl)),
          ite_eq_right (kne (show (w2 false == 1) = false from rfl))] at h ⊢
        rw [ih f hg2 h]; simp [rnd, hs]
      · have hh : (if (u G.d == q) = true then (1 : UInt64)
            else w2 ((G.vs.map u).any fun w => bget f w != 0 && decide (bget f w < k))) = 1 := by
          rw [hsel] at hs
          by_cases hq : (u G.d == q) = true
          · rw [ite_eq_left hq]
          · rw [ite_eq_right hq]; simp [hq] at hs; simp [hs, w2]
        rw [hh, ite_eq_right (kne (show ((1 : UInt64) == 2) = false from rfl)),
          ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at h ⊢
        have h54 := u54_ok k 16777216 _ _ g f hpre hl
        generalize u54 16777216 f g _ _ k = U at h h54 ⊢
        obtain ⟨f1, ok⟩ := U
        iota_only at h ⊢
        by_cases hok : ok = 1
        · subst hok
          rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at h ⊢
          have h54' := h54 rfl; simp only at h54'
          rw [ih f1 hg2 h, h54']
          simp [rnd, hs]
        · rw [ite_eq_right (by simpa using hok)] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)

/-- n rounds from round K -/
def rndsN (q : UInt64) (X : List NumSpec.G) : Nat → Buf → Nat → Buf
  | 0, f, _ => f
  | n + 1, f, K => rndsN q X n (rnd q (u K) f X) (K + 1)

theorem u56_ok {g : Buf} {A X : List NumSpec.G} (hg : g = encG (A ++ X)) (hl : g.length < 2 ^ 62) (q : UInt64) (R : Nat)
    (hR : R < 2 ^ 62) : ∀ (m K : Nat) (f : Buf), K ≤ R + 1 →
    (u56 m f g (u (encG A).length) q (u K) (u R)).2 = 1 →
      (u56 m f g (u (encG A).length) q (u K) (u R)).1 = rndsN q X (R + 1 - K) f K
  | 0, _, _, _, h => by simp [u56] at h
  | m + 1, K, f, hK, h => by
    rw [u56] at h ⊢
    by_cases hlt : R < K
    · have : u R < u K := by rw [u_lt' (by omega) (by omega)]; exact hlt
      rw [ite_eq_left this]; rw [show R + 1 - K = 0 by omega]; rfl
    · have : ¬ u R < u K := by rw [u_lt' (by omega) (by omega)]; exact hlt
      rw [ite_eq_right this] at h ⊢
      have h55 := u55_ok q (u K) hl 16777216 A X f hg
      generalize u55 16777216 f g (u (encG A).length) q (u K) = U at h h55 ⊢
      obtain ⟨f1, ok⟩ := U
      iota_only at h ⊢
      by_cases hok : ok = 1
      · subst hok
        rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at h ⊢
        have h1 := h55 rfl; simp only at h1
        rw [show u K + 1 = u (K + 1) by rw [u1, u_add]] at h ⊢
        rw [u56_ok hg hl q R hR m (K + 1) f1 (by omega) h, show R + 1 - K = (R + 1 - (K + 1)) + 1 by omega, h1]
        rfl
      · rw [ite_eq_right (by simpa using hok)] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)

/-- the per-group class rule, on the marking buffers -/
def gok (f h : Buf) (G : NumSpec.G) : Bool :=
  let a := (u G.d == 1) || (G.vs.map u).any fun w => bget f w != 0
  let o := (u G.d == 2) || (G.vs.map u).any fun w => bget h w != 0
  !(a && o) && !(!a && G.ar)

theorem u58_ok {g : Buf} (f h : Buf) (hl : g.length < 2 ^ 62) : ∀ (m : Nat) (A B : List NumSpec.G), g = encG (A ++ B) →
    u58 m f h g (u (encG A).length) = 1 → ∀ G ∈ B, gok f h G = true
  | 0, _, _, _, hr => by simp [u58] at hr
  | m + 1, A, [], _, _ => by simp
  | m + 1, A, G :: B, hg, hr => by
    obtain ⟨r0, r1, r2, hpre, e3, e4, e5, hlt⟩ := rec_rd hg hl
    rw [u58] at hr
    zeta_at at hr
    rw [ite_eq_left (glt hl hlt), r0, r1, r2, e3, e4] at hr
    have ih := u58_ok f h hl m (A ++ [G]) B (by simpa using hg)
    have hfa := u59_ok f 16777216 _ _ g hpre hl
    have hha := u59_ok h 16777216 _ _ g hpre hl
    generalize u59 16777216 f g (u (encG A ++ ghd G).length) (u ((encG A ++ ghd G).length + (G.vs.map u).length)) = a
      at hr hfa
    generalize u59 16777216 h g (u (encG A ++ ghd G).length) (u ((encG A ++ ghd G).length + (G.vs.map u).length)) = o
      at hr hha
    rw [e5] at hr
    have hA : (if (u G.d == 1) = true then (1 : UInt64) else a) = 2 ∨
        (if (u G.d == 1) = true then (1 : UInt64) else a) =
          w2 ((u G.d == 1) || (G.vs.map u).any fun w => bget f w != 0) := by
      by_cases hq : (u G.d == 1) = true
      · rw [ite_eq_left hq]; right; simp [hq, w2]
      · rw [ite_eq_right hq]; rcases hfa with h1 | h1
        · exact Or.inl h1
        · right; rw [h1]; simp [hq]
    have hO : (if (u G.d == 2) = true then (1 : UInt64) else o) = 2 ∨
        (if (u G.d == 2) = true then (1 : UInt64) else o) =
          w2 ((u G.d == 2) || (G.vs.map u).any fun w => bget h w != 0) := by
      by_cases hq : (u G.d == 2) = true
      · rw [ite_eq_left hq]; right; simp [hq, w2]
      · rw [ite_eq_right hq]; rcases hha with h1 | h1
        · exact Or.inl h1
        · right; rw [h1]; simp [hq]
    generalize (if (u G.d == 1) = true then (1 : UInt64) else a) = A' at hr hA
    generalize (if (u G.d == 2) = true then (1 : UInt64) else o) = O' at hr hO
    rcases hA with hA | hA
    · subst hA; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at hr; exact absurd hr (by decide)
    subst hA
    rw [ite_eq_right (kne (NumP.w2_ne2 _))] at hr
    rcases hO with hO | hO
    · subst hO; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at hr
      exact absurd hr (by decide)
    subst hO
    rw [ite_eq_right (kne (NumP.w2_ne2 _)), w2_eq1, w2_eq1] at hr
    intro G' hG'
    simp only [List.mem_cons] at hG'
    rcases hG' with rfl | hG'
    · unfold gok
      generalize ((u G'.d == 1) || (G'.vs.map u).any fun w => bget f w != 0) = pa at hr
      generalize ((u G'.d == 2) || (G'.vs.map u).any fun w => bget h w != 0) = po at hr
      cases pa <;> cases po <;> simp at hr ⊢
      · cases har : G'.ar
        · rfl
        · simp [har, w2] at hr
      · cases har : G'.ar
        · rfl
        · simp [har, w2] at hr
    · by_cases ha : ((u G.d == 1) || (G.vs.map u).any fun w => bget f w != 0) = true
      · rw [ite_eq_left ha] at hr
        by_cases ho : ((u G.d == 2) || (G.vs.map u).any fun w => bget h w != 0) = true
        · rw [ite_eq_left ho] at hr; exact absurd hr (by decide)
        · rw [ite_eq_right ho] at hr; exact ih hr G' hG'
      · rw [ite_eq_right ha, w2_eq1] at hr
        by_cases har : G.ar = true
        · rw [ite_eq_left har] at hr; exact absurd hr (by decide)
        · rw [ite_eq_right har] at hr; exact ih hr G' hG'

/- [NumP22] `marked` (membership, one round at a time; invariant under permutation of the groups) and the
marking buffers of the machine's rounds. -/
/-- one round of `marked` -/
def mstep (d : Nat) (gs : List NumSpec.G) (m : List Nat) : List Nat :=
  m ++ (gs.filter fun g => g.d == d || g.vs.any m.contains).flatMap (·.vs)

theorem marked_succ (d : Nat) (gs : List NumSpec.G) : ∀ (k : Nat) (m : List Nat),
    NumSpec.marked d gs (k + 1) m = mstep d gs (NumSpec.marked d gs k m)
  | 0, m => rfl
  | k + 1, m => by
    show NumSpec.marked d gs (k + 1) (mstep d gs m) = mstep d gs (NumSpec.marked d gs (k + 1) m)
    rw [marked_succ d gs k (mstep d gs m)]
    show mstep d gs (NumSpec.marked d gs k (mstep d gs m)) = mstep d gs (NumSpec.marked d gs k (mstep d gs m))
    rfl

theorem mem_mstep (d : Nat) (gs : List NumSpec.G) (m : List Nat) (v : Nat) :
    v ∈ mstep d gs m ↔ v ∈ m ∨ ∃ g ∈ gs, (g.d = d ∨ ∃ w ∈ g.vs, w ∈ m) ∧ v ∈ g.vs := by
  simp [mstep]
  constructor
  · rintro (h | ⟨g, ⟨hg, hc⟩, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hg, hc, hv⟩
  · rintro (h | ⟨g, hg, hc, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, ⟨hg, hc⟩, hv⟩

/-- membership in `marked` only depends on the groups as a set -/
theorem marked_perm (d : Nat) {X gs : List NumSpec.G} (hp : X.Perm gs) : ∀ (k : Nat) (v : Nat),
    v ∈ NumSpec.marked d X k [] ↔ v ∈ NumSpec.marked d gs k []
  | 0, v => Iff.rfl
  | k + 1, v => by
    rw [marked_succ, marked_succ, mem_mstep, mem_mstep]
    have ih := marked_perm d hp k
    constructor
    · rintro (h | ⟨g, hg, hc, hv⟩)
      · exact Or.inl ((ih v).1 h)
      · refine Or.inr ⟨g, hp.subset hg, ?_, hv⟩
        rcases hc with hc | ⟨w, hw, hm⟩
        · exact Or.inl hc
        · exact Or.inr ⟨w, hw, (ih w).1 hm⟩
    · rintro (h | ⟨g, hg, hc, hv⟩)
      · exact Or.inl ((ih v).2 h)
      · refine Or.inr ⟨g, hp.symm.subset hg, ?_, hv⟩
        rcases hc with hc | ⟨w, hw, hm⟩
        · exact Or.inl hc
        · exact Or.inr ⟨w, hw, (ih w).2 hm⟩

/-- the per-group rule of `numOkD` -/
def gspec (um nm : List Nat) (g : NumSpec.G) : Bool :=
  let isU := g.d == 1 || g.vs.any um.contains
  let isN := g.d == 2 || g.vs.any nm.contains
  !(isU && isN) && !(g.ar && !isU)

theorem gspec_congr {um nm um' nm' : List Nat} (hu : ∀ v, v ∈ um ↔ v ∈ um') (hn : ∀ v, v ∈ nm ↔ v ∈ nm')
    (g : NumSpec.G) : gspec um nm g = gspec um' nm' g := by
  have e1 : g.vs.any um.contains = g.vs.any um'.contains := by
    apply Bool.eq_iff_iff.2; simp [hu]
  have e2 : g.vs.any nm.contains = g.vs.any nm'.contains := by
    apply Bool.eq_iff_iff.2; simp [hn]
  simp only [gspec, e1, e2]

/-- the class rule over X is the class rule over any permutation of it -/
theorem all_perm {X gs : List NumSpec.G} (hp : X.Perm gs) (N : Nat) :
    X.all (gspec (NumSpec.marked 1 X N []) (NumSpec.marked 2 X N [])) = true →
    gs.all (gspec (NumSpec.marked 1 gs N []) (NumSpec.marked 2 gs N [])) = true := by
  intro h
  simp only [List.all_eq_true] at h ⊢
  intro g hg
  rw [← gspec_congr (marked_perm 1 hp N) (marked_perm 2 hp N)]
  exact h g (hp.symm.subset hg)

/- [NumP23] the machine's marking rounds compute `marked`. -/
theorem mk54_ok (k : UInt64) (hk : k ≠ 0) : ∀ (vs : List Nat) (f : Buf), (∀ v ∈ vs, v < f.length) → f.length < 2 ^ 62 →
    (mk54 k f (vs.map u)).length = f.length ∧ ∀ i, i < f.length →
      (mk54 k f (vs.map u)).getD i 0 = if i ∈ vs ∧ f.getD i 0 = 0 then k else f.getD i 0
  | [], f, _, _ => ⟨rfl, fun i _ => by simp [mk54]⟩
  | v :: vs, f, hv, hl => by
    have hv0 := hv v (by simp)
    have e1 : mk54 k f ((v :: vs).map u) = mk54 k (if bget f (u v) == 0 then bset f (u v) k else f) (vs.map u) := rfl
    rw [e1, bget_u _ (by omega), bset_u _ (by omega)]
    generalize hf' : (if (f.getD v 0 == 0) = true then f.set v k else f) = f'
    have hl' : f'.length = f.length := by rw [← hf']; split <;> simp
    have hg' : ∀ i, f'.getD i 0 = if i = v ∧ f.getD v 0 = 0 then k else f.getD i 0 := by
      intro i; rw [← hf']
      by_cases h0 : f.getD v 0 = 0
      · rw [ite_eq_left (by rw [h0]; rfl), BufL.getD_set]
        by_cases hi : i = v
        · subst hi; rw [ite_eq_left ⟨rfl, hv0⟩, ite_eq_left ⟨rfl, h0⟩]
        · rw [ite_eq_right (fun h => hi h.1.symm), ite_eq_right (fun h => hi h.1)]
      · rw [ite_eq_right (by simpa using h0), ite_eq_right (fun h => h0 h.2)]
    obtain ⟨ih1, ih2⟩ := mk54_ok k hk vs f' (by intro w hw; rw [hl']; exact hv w (by simp [hw])) (by omega)
    refine ⟨by rw [ih1, hl'], fun i hi => ?_⟩
    rw [ih2 i (by omega), hg' i]
    by_cases hiv : i = v
    · subst hiv
      by_cases h0 : f.getD i 0 = 0
      · rw [ite_eq_left (show i = i ∧ f.getD i 0 = 0 from ⟨rfl, h0⟩), ite_eq_right (show ¬ (i ∈ vs ∧ k = 0) from fun h => hk h.2),
          ite_eq_left (show i ∈ i :: vs ∧ f.getD i 0 = 0 from ⟨List.mem_cons_self, h0⟩)]
      · rw [ite_eq_right (show ¬ (i = i ∧ f.getD i 0 = 0) from fun h => h0 h.2),
          ite_eq_right (show ¬ (i ∈ vs ∧ f.getD i 0 = 0) from fun h => h0 h.2),
          ite_eq_right (show ¬ (i ∈ i :: vs ∧ f.getD i 0 = 0) from fun h => h0 h.2)]
    · rw [ite_eq_right (show ¬ (i = v ∧ f.getD v 0 = 0) from fun h => hiv h.1)]
      have hmem : i ∈ v :: vs ↔ i ∈ vs := by simp [hiv]
      by_cases hc : i ∈ vs ∧ f.getD i 0 = 0
      · rw [ite_eq_left hc, ite_eq_left (show i ∈ v :: vs ∧ f.getD i 0 = 0 from ⟨hmem.2 hc.1, hc.2⟩)]
      · rw [ite_eq_right hc, ite_eq_right (show ¬ (i ∈ v :: vs ∧ f.getD i 0 = 0) from fun h => hc ⟨hmem.1 h.1, h.2⟩)]

section
variable (q' : Nat) (X : List NumSpec.G) (N : Nat)

/-- after K rounds: each slot's word is the round that marked it -/
def INV (K : Nat) (f : Buf) : Prop :=
  (N ≤ f.length ∧ f.length < 2 ^ 62) ∧ ∀ v, v < N → ∃ j, j ≤ K ∧ f.getD v 0 = u j ∧ (j ≠ 0 ↔ v ∈ NumSpec.marked q' X K [])

/-- during round K + 1: S is the set of slots its selected groups so far have -/
def RI (K : Nat) (f : Buf) (S : Nat → Prop) : Prop :=
  (N ≤ f.length ∧ f.length < 2 ^ 62) ∧ ∀ v, v < N → ∃ j, j ≤ K + 1 ∧ f.getD v 0 = u j ∧
    ((j ≠ 0 ∧ j < K + 1) ↔ v ∈ NumSpec.marked q' X K []) ∧ (j = K + 1 ↔ (v ∉ NumSpec.marked q' X K [] ∧ S v))

end

theorem rnd_ok (q' : Nat) (hq : q' < 3) (X : List NumSpec.G) (N : Nat) (hN : N < 2 ^ 24) (K : Nat) (hK : K + 1 < 2 ^ 24) :
    ∀ (B : List NumSpec.G) (f : Buf) (S : Nat → Prop), (∀ G ∈ B, G.d < 3 ∧ ∀ v ∈ G.vs, v < N) → RI q' X N K f S →
    RI q' X N K (rnd (u q') (u (K + 1)) f B) (fun v => S v ∨ ∃ G ∈ B,
      (G.d = q' ∨ ∃ w ∈ G.vs, w ∈ NumSpec.marked q' X K []) ∧ v ∈ G.vs)
  | [], f, S, _, hR => by simpa [rnd] using hR
  | G :: B, f, S, hB, hR => by
    obtain ⟨hGd, hGv⟩ := hB G (by simp)
    obtain ⟨hl, hv⟩ := hR
    -- the selection test
    have hsel : sel (u q') (u (K + 1)) f G = (decide (G.d = q' ∨ ∃ w ∈ G.vs, w ∈ NumSpec.marked q' X K [])) := by
      unfold sel
      rw [u_beq (by omega) (by omega)]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_map, List.any_eq_true, Function.comp, Bool.and_eq_true,
        bne_iff_ne, ne_eq, decide_eq_true_eq]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨w, hw, h1, h2⟩
        refine ⟨w, hw, ?_⟩
        obtain ⟨j, hj, hfj, hj1, -⟩ := hv w (hGv w hw)
        rw [bget_u _ (by have := hGv w hw; omega), hfj] at h1 h2
        refine hj1.1 ⟨fun h => h1 (by rw [h]; rfl), ?_⟩
        rwa [u_lt' (by omega) (by omega)] at h2
      · rintro ⟨w, hw, hm⟩
        refine ⟨w, hw, ?_⟩
        obtain ⟨j, hj, hfj, hj1, -⟩ := hv w (hGv w hw)
        obtain ⟨hj0, hjk⟩ := hj1.2 hm
        rw [bget_u _ (by have := hGv w hw; omega), hfj, u_lt' (by omega) (by omega)]
        refine ⟨fun h => hj0 ?_, hjk⟩
        have := congrArg UInt64.toNat h
        rw [u_toNat (by omega)] at this; simpa using this
    -- one group
    have hstep : RI q' X N K (if sel (u q') (u (K + 1)) f G then mk54 (u (K + 1)) f (G.vs.map u) else f)
        (fun v => S v ∨ ((G.d = q' ∨ ∃ w ∈ G.vs, w ∈ NumSpec.marked q' X K []) ∧ v ∈ G.vs)) := by
      rw [hsel]
      by_cases hs : G.d = q' ∨ ∃ w ∈ G.vs, w ∈ NumSpec.marked q' X K []
      · rw [ite_eq_left (by simpa using hs)]
        obtain ⟨m1, m2⟩ := mk54_ok (u (K + 1)) (by
          intro h; have := congrArg UInt64.toNat h; rw [u_toNat (by omega)] at this; simp at this)
          G.vs f (by intro v hv; have := hGv v hv; have := hl.1; omega) hl.2
        refine ⟨by rw [m1]; exact hl, fun v hvN => ?_⟩
        obtain ⟨j, hj, hfj, hj1, hj2⟩ := hv v hvN
        rw [m2 v (by have := hl.1; omega), hfj]
        by_cases hm : v ∈ G.vs ∧ u j = 0
        · have hj0 : j = 0 := by
            have := congrArg UInt64.toNat hm.2; rw [u_toNat (by omega)] at this; simpa using this
          subst hj0
          rw [ite_eq_left hm]
          refine ⟨K + 1, Nat.le_refl _, rfl, ?_, ?_⟩
          · constructor
            · rintro ⟨-, h⟩; omega
            · intro h; have := hj1.2 h; omega
          · constructor
            · intro _; refine ⟨fun h => ?_, Or.inr ⟨hs, hm.1⟩⟩
              have := hj1.2 h; omega
            · intro _; rfl
        · rw [ite_eq_right hm]
          refine ⟨j, hj, rfl, hj1, ?_⟩
          rw [hj2]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
          · rintro ⟨h1, h2 | ⟨-, h3⟩⟩
            · exact ⟨h1, h2⟩
            · have hj0 : j ≠ 0 := fun h => hm ⟨h3, by rw [h]; rfl⟩
              have hjK : j = K + 1 := by
                rcases Nat.lt_or_ge j (K + 1) with hlt | hge
                · exact absurd (hj1.1 ⟨hj0, hlt⟩) h1
                · omega
              exact hj2.1 hjK
      · rw [ite_eq_right (by simpa using hs)]
        refine ⟨hl, fun v hvN => ?_⟩
        obtain ⟨j, hj, hfj, hj1, hj2⟩ := hv v hvN
        refine ⟨j, hj, hfj, hj1, ?_⟩
        rw [hj2]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
        · rintro ⟨h1, h2 | ⟨h3, -⟩⟩
          · exact ⟨h1, h2⟩
          · exact absurd h3 hs
    have ih := rnd_ok q' hq X N hN K hK B _ _ (fun G hG => hB G (by simp [hG])) hstep
    simp only [rnd]
    refine ⟨ih.1, fun v hvN => ?_⟩
    obtain ⟨j, hj, hfj, hj1, hj2⟩ := ih.2 v hvN
    refine ⟨j, hj, hfj, hj1, ?_⟩
    rw [hj2]
    constructor
    · rintro ⟨h1, (h2 | h2) | ⟨G', hG', h3⟩⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr ⟨G, by simp, h2⟩⟩
      · exact ⟨h1, Or.inr ⟨G', by simp [hG'], h3⟩⟩
    · rintro ⟨h1, h2 | ⟨G', hG', h3⟩⟩
      · exact ⟨h1, Or.inl (Or.inl h2)⟩
      · simp at hG'
        rcases hG' with rfl | hG'
        · exact ⟨h1, Or.inl (Or.inr h3)⟩
        · exact ⟨h1, Or.inr ⟨G', hG', h3⟩⟩

theorem inv_ri {q' : Nat} {X : List NumSpec.G} {N K : Nat} {f : Buf} (h : INV q' X N K f) :
    RI q' X N K f (fun _ => False) := by
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨j, hj, hf, hm⟩ := h.2 v hv
  refine ⟨j, by omega, hf, ⟨fun h1 => hm.1 h1.1, fun h1 => ⟨hm.2 h1, by omega⟩⟩, ⟨fun h1 => by omega, fun h1 => h1.2.elim⟩⟩

theorem ri_inv {q' : Nat} {X : List NumSpec.G} {N K : Nat} {f : Buf}
    (h : RI q' X N K f (fun v => False ∨ ∃ G ∈ X, (G.d = q' ∨ ∃ w ∈ G.vs, w ∈ NumSpec.marked q' X K []) ∧ v ∈ G.vs)) :
    INV q' X N (K + 1) f := by
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨j, hj, hf, h1, h2⟩ := h.2 v hv
  refine ⟨j, hj, hf, ?_⟩
  rw [marked_succ, mem_mstep]
  constructor
  · intro hj0
    rcases Nat.lt_or_ge j (K + 1) with hlt | hge
    · exact Or.inl (h1.1 ⟨hj0, hlt⟩)
    · obtain ⟨-, hS⟩ := h2.1 (by omega)
      rcases hS with hS | hS
      · exact hS.elim
      · exact Or.inr hS
  · rintro (hm | hS)
    · exact (h1.2 hm).1
    · by_cases hm : v ∈ NumSpec.marked q' X K []
      · exact (h1.2 hm).1
      · have := h2.2 ⟨hm, Or.inr hS⟩; omega

theorem rndsN_ok (q' : Nat) (hq : q' < 3) (X : List NumSpec.G) (N : Nat) (hN : N < 2 ^ 24)
    (hX : ∀ G ∈ X, G.d < 3 ∧ ∀ v ∈ G.vs, v < N) : ∀ (n K : Nat) (f : Buf), K + n < 2 ^ 24 → INV q' X N K f →
    INV q' X N (K + n) (rndsN (u q') X n f (K + 1))
  | 0, K, f, _, h => h
  | n + 1, K, f, hK, h => by
    have h1 := ri_inv (rnd_ok q' hq X N hN K (by omega) X f _ hX (inv_ri h))
    have := rndsN_ok q' hq X N hN hX n (K + 1) _ (by omega) h1
    rw [show K + 1 + n = K + (n + 1) by omega] at this
    exact this

theorem inv_zero (q' : Nat) (X : List NumSpec.G) (N : Nat) {f : Buf} (h1 : N ≤ f.length) (h2 : f.length < 2 ^ 62)
    (hz : ∀ i, i < N → f.getD i 0 = 0) : INV q' X N 0 f := by
  refine ⟨⟨h1, h2⟩, fun v hv => ⟨0, Nat.le_refl _, ?_, ?_⟩⟩
  · rw [hz v hv]; rfl
  · simp [NumSpec.marked]

/-- the machine's UInt64 test of a group on the final buffer is the spec's -/
theorem gU_spec {X : List NumSpec.G} {N : Nat} (hN : N < 2 ^ 24) {f : Buf}
    (hf : INV 1 X N (N + 1) f) {G : NumSpec.G} (hG : G.d < 3 ∧ ∀ v ∈ G.vs, v < N) :
    ((u G.d == 1) || (G.vs.map u).any fun w => bget f w != 0) =
      (G.d == 1 || G.vs.any (NumSpec.marked 1 X (N + 1) []).contains) := by
  have ea : ((G.vs.map u).any fun w => bget f w != 0) = G.vs.any (NumSpec.marked 1 X (N + 1) []).contains := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_map, List.any_eq_true, Function.comp, bne_iff_ne, ne_eq, List.contains_iff_mem]
    apply exists_congr; intro w; apply and_congr_right; intro hw
    obtain ⟨j, hj, hfj, hm⟩ := hf.2 w (hG.2 w hw)
    rw [bget_u _ (by have := hG.2 w hw; omega), hfj, ← hm]
    constructor
    · intro h1 h2; exact h1 (by rw [h2]; rfl)
    · intro h1 h2; apply h1; have := congrArg UInt64.toNat h2; rw [u_toNat (by omega)] at this; simpa using this
  have e1 : (u G.d == 1) = (G.d == 1) := by
    rw [u1, u_beq (by omega) (by omega)]; by_cases h : G.d = 1 <;> simp [h]
  rw [ea, e1]

/-- the machine's rule on the final buffers is the spec's rule -/
theorem gok_spec {X : List NumSpec.G} {N : Nat} (hN : N < 2 ^ 24) {f h : Buf}
    (hf : INV 1 X N (N + 1) f) (hh : INV 2 X N (N + 1) h) {G : NumSpec.G} (hG : G.d < 3 ∧ ∀ v ∈ G.vs, v < N) :
    gok f h G = gspec (NumSpec.marked 1 X (N + 1) []) (NumSpec.marked 2 X (N + 1) []) G := by
  have ea : ((G.vs.map u).any fun w => bget f w != 0) = G.vs.any (NumSpec.marked 1 X (N + 1) []).contains := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_map, List.any_eq_true, Function.comp, bne_iff_ne, ne_eq, List.contains_iff_mem]
    apply exists_congr; intro w; apply and_congr_right; intro hw
    obtain ⟨j, hj, hfj, hm⟩ := hf.2 w (hG.2 w hw)
    rw [bget_u _ (by have := hG.2 w hw; omega), hfj, ← hm]
    constructor
    · intro h1 h2; exact h1 (by rw [h2]; rfl)
    · intro h1 h2; apply h1; have := congrArg UInt64.toNat h2; rw [u_toNat (by omega)] at this; simpa using this
  have eo : ((G.vs.map u).any fun w => bget h w != 0) = G.vs.any (NumSpec.marked 2 X (N + 1) []).contains := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_map, List.any_eq_true, Function.comp, bne_iff_ne, ne_eq, List.contains_iff_mem]
    apply exists_congr; intro w; apply and_congr_right; intro hw
    obtain ⟨j, hj, hfj, hm⟩ := hh.2 w (hG.2 w hw)
    rw [bget_u _ (by have := hG.2 w hw; omega), hfj, ← hm]
    constructor
    · intro h1 h2; exact h1 (by rw [h2]; rfl)
    · intro h1 h2; apply h1; have := congrArg UInt64.toNat h2; rw [u_toNat (by omega)] at this; simpa using this
  have e1 : (u G.d == 1) = (G.d == 1) := by
    rw [u1, u_beq (by omega) (by omega)]; by_cases h : G.d = 1 <;> simp [h]
  have e2 : (u G.d == 2) = (G.d == 2) := by
    rw [u2, u_beq (by omega) (by omega)]; by_cases h : G.d = 2 <;> simp [h]
  simp only [gok, gspec, ea, eo, e1, e2]
  cases G.ar <;> simp

/- [NumP24] the class check `u50` on the groups buffer `encG X` is the spec's class rule on X. -/
theorem u57_01 : ∀ (m : Nat) (b : Buf) (j k : UInt64), (u57 m b j k).2 = 0 ∨ (u57 m b j k).2 = 1
  | 0, _, _, _ => Or.inl rfl
  | m + 1, b, j, k => by
    simp only [u57]
    split
    · exact u57_01 m _ _ k
    · exact Or.inr rfl

theorem u56_01 : ∀ (m : Nat) (f g : Buf) (g0 q k r : UInt64), (u56 m f g g0 q k r).2 = 0 ∨ (u56 m f g g0 q k r).2 = 1
  | 0, _, _, _, _, _, _ => Or.inl rfl
  | m + 1, f, g, g0, q, k, r => by
    rw [u56]
    by_cases h : r < k
    · rw [ite_eq_left h]; exact Or.inr rfl
    · rw [ite_eq_right h]
      generalize u55 16777216 f g g0 q k = U
      obtain ⟨f1, ok⟩ := U
      iota_only
      by_cases hok : ok = 1
      · subst hok; rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))]; exact u56_01 m _ g g0 q _ r
      · rw [ite_eq_right (by simpa using hok)]; exact Or.inl rfl

theorem and01 {a b : UInt64} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : (a &&& b) = 1) : a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all <;> exact absurd h (by decide)

theorem and01' {a b : UInt64} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : (a &&& b) = 0 ∨ (a &&& b) = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem u50_ok {A X : List NumSpec.G} {N : Nat} {g : Buf} {g0 : UInt64} (hg : g = encG A ++ encG X)
    (hg0 : g0 = bsize (encG A)) (hl : g.length < 2 ^ 62)
    (hX : ∀ G ∈ X, G.d < 3 ∧ ∀ v ∈ G.vs, v < 2 ^ 64) (hN : N < 2 ^ 64) {f h : Buf} (hf : f.length < 2 ^ 62)
    (hh : h.length < 2 ^ 62) :
    (u50 g g0 (u N) f h).1 = 1 →
      X.all (gspec (NumSpec.marked 1 X (N + 1) []) (NumSpec.marked 2 X (N + 1) [])) = true ∧
      (u50 g g0 (u N) f h).2.1.length < 2 ^ 62 ∧ (u50 g g0 (u N) f h).2.2.length < 2 ^ 62 ∧
      ∀ G ∈ X, ((u G.d == 1) || (G.vs.map u).any fun w => bget (u50 g g0 (u N) f h).2.1 w != 0) =
        (G.d == 1 || G.vs.any (NumSpec.marked 1 X (N + 1) []).contains) := by
  have hg' : g = encG (A ++ X) := by rw [hg, encG_app]
  have hg0' : g0 = u (encG A).length := by rw [hg0]; rfl
  subst hg0'
  unfold u50
  by_cases hn : u N < 16777215
  rotate_left
  · rw [ite_eq_right hn]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  rw [ite_eq_left hn]
  have hN' : N < 16777215 := by rw [show (16777215 : UInt64) = u 16777215 from rfl, u_lt' hN (by omega)] at hn; exact hn
  by_cases h51 : u51 16777216 g (u (encG A).length) (u N) = 1
  rotate_left
  · rw [ite_eq_right (by simpa using h51)]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  rw [ite_eq_left (by rw [h51]; rfl)]
  have hs := u51_ok (u N) hl 16777216 A X hg' h51
  have hX' : ∀ G ∈ X, G.d < 3 ∧ ∀ v ∈ G.vs, v < N := by
    intro G hG
    refine ⟨(hX G hG).1, fun v hv => ?_⟩
    have := hs G hG v hv
    rwa [u_lt' ((hX G hG).2 v hv) hN] at this
  have z1ok := u57_ok 16777216 f 0 N (by omega) (by omega) hf (by omega) (by intro i hi; omega)
  have z1b := u57_01 16777216 f (u 0) (u N)
  rw [show u 0 = (0 : UInt64) from rfl] at z1ok z1b
  generalize u57 16777216 f 0 (u N) = Z1 at z1ok z1b ⊢
  obtain ⟨z1, k1⟩ := Z1
  iota_only
  simp only at z1ok z1b
  have eN : u N + 1 = u (N + 1) := by rw [u1, u_add]
  rw [eN]
  have fok := u56_ok (A := A) (X := X) hg' hl 1 (N + 1) (by omega) 16777216 1 z1 (by omega)
  have fb := u56_01 16777216 z1 g (u (encG A).length) 1 1 (u (N + 1))
  rw [u1e] at fok
  generalize u56 16777216 z1 g (u (encG A).length) 1 1 (u (N + 1)) = F at fok fb ⊢
  obtain ⟨f1, k2⟩ := F
  iota_only
  simp only at fok fb
  have z2ok := u57_ok 16777216 h 0 N (by omega) (by omega) hh (by omega) (by intro i hi; omega)
  have z2b := u57_01 16777216 h (u 0) (u N)
  rw [show u 0 = (0 : UInt64) from rfl] at z2ok z2b
  generalize u57 16777216 h 0 (u N) = Z2 at z2ok z2b ⊢
  obtain ⟨z2, k3⟩ := Z2
  iota_only
  simp only at z2ok z2b
  have hok := u56_ok (A := A) (X := X) hg' hl 2 (N + 1) (by omega) 16777216 1 z2 (by omega)
  have hb := u56_01 16777216 z2 g (u (encG A).length) 2 1 (u (N + 1))
  rw [u1e] at hok
  generalize u56 16777216 z2 g (u (encG A).length) 2 1 (u (N + 1)) = H at hok hb ⊢
  obtain ⟨h1, k4⟩ := H
  iota_only
  simp only at hok hb
  by_cases hk : (k1 &&& k2 &&& k3 &&& k4) = 1
  rotate_left
  · rw [ite_eq_right (by simpa using hk)]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  rw [ite_eq_left (by rw [hk]; rfl)]
  obtain ⟨hk123, hk4⟩ := and01 (and01' (and01' z1b fb) z2b) hb hk
  obtain ⟨hk12, hk3⟩ := and01 (and01' z1b fb) z2b hk123
  obtain ⟨hk1, hk2⟩ := and01 z1b fb hk12
  subst hk1 hk2 hk3 hk4
  have ef := fok rfl; have eh := hok rfl
  obtain ⟨a1, a2, a3⟩ := z1ok rfl
  obtain ⟨c1, c2, c3⟩ := z2ok rfl
  rw [show N + 1 + 1 - 1 = N + 1 by omega] at ef eh
  have hif : INV 1 X N (0 + (N + 1)) f1 := by
    rw [ef]; exact rndsN_ok 1 (by omega) X N (by omega) hX' (N + 1) 0 _ (by omega)
      (inv_zero 1 X N a1 (by have := a2; omega) a3)
  have hih : INV 2 X N (0 + (N + 1)) h1 := by
    rw [eh]; exact rndsN_ok 2 (by omega) X N (by omega) hX' (N + 1) 0 _ (by omega)
      (inv_zero 2 X N c1 (by have := c2; omega) c3)
  rw [Nat.zero_add] at hif hih
  intro h58
  refine ⟨?_, hif.1.2, hih.1.2, fun G hG => gU_spec (by omega) hif (hX' G hG)⟩
  have := u58_ok f1 h1 hl 16777216 A X hg' h58
  simp only [List.all_eq_true]
  intro G hG
  rw [← gok_spec (by omega) hif hih (hX' G hG)]
  exact this G hG

end NumP

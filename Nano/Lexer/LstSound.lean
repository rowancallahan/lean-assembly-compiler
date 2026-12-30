/- Nano/Lexer/LstSound: **the list stage meets its specification**: `t309_sound : C.t309 t ≠ [] → LstSpec.lst t = some (C.t309 t)`.  Testing/notes/LISTS.md. -/
import Nano.Lexer.LstSound1
namespace LstSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem no : (bnew : Buf) ≠ [] → False := fun e => e rfl
theorem bs0 {o : Buf} (h : ¬ (bsize o == 0) = true) : o ≠ [] := by rintro rfl; exact h rfl

/-- the token at `i`, by `t147` -/
theorem tk (L : t.length < 16777216) (i : UInt64) : (t147 t i = 0 ∧ splitTok (t.drop i.toNat) = none) ∨
    (t147 t i ≠ 0 ∧ i.toNat < (t147 t i).toNat ∧ (t147 t i).toNat ≤ t.length ∧ splitTok (t.drop i.toNat) = some (slice t i.toNat (t147 t i).toNat, t.drop (t147 t i).toNat) ∧
      (slice t i.toNat (t147 t i).toNat).head? = some (bget t i) ∧ (∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t147 t i).toNat = [x] ↔ bget t i = x))) := by
  by_cases h : t147 t i = 0
  · exact .inl ⟨h, t147_none L h⟩
  · obtain ⟨-, e, a⟩ := t147_some L h
    refine .inr ⟨h, ?_⟩
    rw [e] at a ⊢
    exact ⟨a.lt, a.le, a.sp, a.hd, a.one⟩

/-! ### the names before a pattern (t290), a name in a pattern (t291) -/

theorem t290_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i c : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    c.toNat + (t.length - i.toNat) < 2 ^ 62 →
    (t290 n t i c).1.toNat = c.toNat + (pre f (t.drop i.toNat)).1 ∧ (pre f (t.drop i.toNat)).2 = t.drop (t290 n t i c).2.toNat ∧ i.toNat ≤ (t290 n t i c).2.toNat ∧ (t290 n t i c).2.toNat ≤ t.length
  | 0, _, _, _, _, h, _, _ => by omega
  | _ + 1, 0, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, c, hi, h1, h2, h3 => by
    simp only [t290, pre]
    rcases tk L i with ⟨h, a⟩ | ⟨h, a1, a2, a3, a4, -⟩
    · rw [h, a, ite_eq_right (by simp)]; exact ⟨rfl, rfl, Nat.le_refl _, hi⟩
    rw [a3, ite_eq_right (bN h)]
    dsimp only
    rw [a4]
    have h15 := head_drop t (t147 t i) 15 (by decide)
    by_cases k : bget t i = 14 ∧ bget t (t147 t i) = 15
    · have l15 := lt_of_hd (by decide) k.2
      have e1 := add1 (p := t147 t i) (by omega)
      rw [ite_eq_left (by rw [ite_eq_left (bT k.1)]; exact bT k.2), ite_eq_left ⟨by rw [k.1], h15.2 k.2⟩, tail_drop L l15]
      obtain ⟨g1, g2, g3, g4⟩ := t290_eq L n f (t147 t i + 1) (c + 1) (by omega) (by omega) (by omega) (by rw [UInt64.toNat_add]; simp; omega)
      have ec : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      exact ⟨by rw [g1, ec]; dsimp only; omega, g2, by omega, g4⟩
    · rw [ite_eq_right, ite_eq_right]
      · exact ⟨rfl, rfl, Nat.le_refl _, hi⟩
      · rintro ⟨c1, c2⟩; exact k ⟨by simpa using c1, h15.1 c2⟩
      · by_cases k' : bget t i = 14
        · rw [ite_eq_left (bT k')]; exact bN fun e => k ⟨k', e⟩
        · rw [ite_eq_right (bN k')]; decide

theorem t201_dot (L : t.length < 16777216) : ∀ (n : Nat) (i : UInt64) (m r : W), identTok (t.drop i.toNat) = some (m, r) → t201 n t i = 1 → dotted m = false
  | 0, _, _, _, _, h => absurd h (show (0 : UInt64) ≠ 1 by decide)
  | n + 1, i, m, r, H, h => by
    obtain ⟨li, C⟩ := TypSound.name_cases L H
    simp only [t201] at h
    rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
    · rfl
    · rw [i1, i2, ite_eq_right (by decide)] at h
      by_cases hc : c = 46
      · subst hc; simp at h
      · rw [ite_eq_right (bN hc)] at h
        simp only [dotted, t201_dot L n (i + 2) m' r i5 h, Bool.or_false]; simpa using hc

/-- a name token without a dot -/
theorem name_dot (L : t.length < 16777216) {i : UInt64} {A : W} (hl : i.toNat < t.length) (h14 : bget t i = 14) (sp : splitTok (t.drop i.toNat) = some (A, t.drop (t147 t i).toNat))
    (h : t201 16777216 t (i + 1) = 1) : dotted A.tail = false := by
  rw [head_bget t i hl, h14] at sp
  simp only [splitTok, show ¬ (14 : UInt64) = 5 by decide, ite_false, ite_true] at sp
  obtain ⟨⟨m, r⟩, h1, h2⟩ := Option.map_eq_some_iff.1 sp
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2
  rw [← add1 (p := i) (by omega)] at h1
  exact t201_dot L _ _ _ _ h1 h

theorem t291_sound (L : t.length < 16777216) {i : UInt64} (h : t291 t i = 1) : t147 t i ≠ 0 ∧ okN (slice t i.toNat (t147 t i).toNat) = true := by
  unfold t291 at h
  dsimp only at h
  rcases tk L i with ⟨h0, -⟩ | ⟨h0, a1, a2, a3, a4, -⟩
  · rw [h0] at h; simp at h
  refine ⟨h0, ?_⟩
  rw [ite_eq_right (bN h0)] at h
  by_cases k14 : bget t i = 14
  case neg => rw [ite_eq_right (bN k14)] at h; simp at h
  rw [ite_eq_left (bT k14)] at h
  by_cases k : t201 16777216 t (i + 1) = 1
  case neg => rw [ite_eq_right (bN k)] at h; exact absurd h (by decide)
  rw [ite_eq_left (bT k)] at h
  by_cases k1 : t125 t i = 1
  · rw [ite_eq_left (bT k1)] at h; exact absurd h (by decide)
  rw [ite_eq_right (bN k1), t2_eq t i _ L a1 a2, t3_eq t i _ L a1 a2] at h
  have nd := name_dot L (by omega) k14 a3 k
  have nc := t125_sound t i _ _ L (by omega) (slice_app (Nat.le_of_lt a1)) k1
  unfold okN
  generalize slice t i.toNat (t147 t i).toNat = A at *
  by_cases m : A = MATCH
  · rw [ite_eq_left m] at h; simp at h
  by_cases w : A = WITH
  · rw [ite_eq_left w, ite_eq_right m] at h; simp at h
  rw [a4, k14, nd]
  simp [nc, m, w]

/-! ### a clause (t294, t293), both (t295) -/

theorem rng_tok {i j : UInt64} (h1 : i.toNat < j.toNat) (h2 : j.toNat ≤ t.length) : Rng t i j (slice t i.toNat j.toNat) := .inr ⟨h1, h2, rfl⟩

/-- the words of the pattern of the list -/
def midW (b : W) (eq : Bool) : W := (if b = [] then ZERO else N ++ [10] ++ ONE) ++ (if eq then [15] ++ X ++ [15] ++ I else [])

theorem t294_sound (L : t.length < 16777216) {s : Buf} {ds : Defs} (hs : RepD t s ds) (hsl : s.length < 16777216) {x y b c u v : UInt64} {xw bw rw' : W} (hx : Rng t x y xw)
    (hb : Rng t b c bw) (hr : Rng t u v rw') (hn : v = 0 ↔ bw = []) {z : UInt64} (hz : z = 0 ∨ z = 1) {p r e a : UInt64} (hp : p.toNat ≤ t.length) (hr' : r.toNat ≤ t.length)
    (he : e.toNat ≤ t.length) (ha : a.toNat ≤ t.length) {o : Buf} {F : Nat} (hF1 : t.length - p.toNat < F) (hF2 : t.length - a.toNat < F) (h : (t294 t s x y z p r e b c u v a o).1 ≠ 0) :
    ((t.drop a.toNat).head? = some 19 ∨ (z == 1) = true ∧ (t.drop a.toNat).head? = some 15) ∧ (t294 t s x y z p r e b c u v a o).1 = (if bw = [] then 1 else 2) ∧
    ∃ w w', body ds xw bw rw' (t.length - r.toNat) F [] (t.drop p.toNat) = some w ∧
      body ds xw bw rw' (t.length - e.toNat) F [] (t.drop a.toNat) = some w' ∧ (t294 t s x y z p r e b c u v a o).2 = o ++ (w ++ midW bw (z == 1) ++ w') := by
  unfold t294 at h ⊢
  dsimp only at h ⊢
  have hc : ((if (bget t a == 19) = true then k1 else if (z == 1) = true then if (bget t a == 15) = true then 1 else 0 else 0) == 1) = true →
      ((t.drop a.toNat).head? = some 19 ∨ (z == 1) = true ∧ (t.drop a.toNat).head? = some 15) := by
    rw [head_drop t a 19 (by decide), head_drop t a 15 (by decide)]
    by_cases k : bget t a = 19
    · exact fun _ => .inl k
    rw [ite_eq_right (bN k)]
    rcases hz with rfl | rfl
    · intro c; simp at c
    · by_cases k' : bget t a = 15
      · exact fun _ => .inr ⟨rfl, k'⟩
      · rw [ite_eq_left (by rfl), ite_eq_right (bN k')]; intro c; exact absurd c (by decide)
  by_cases k : ((if (bget t a == 19) = true then k1 else if (z == 1) = true then if (bget t a == 15) = true then 1 else 0 else 0) == 1) = true
  case neg => rw [ite_eq_right k] at h; exact absurd rfl h
  rw [ite_eq_left k] at h ⊢
  refine ⟨hc k, ?_⟩
  generalize hw : t26 (t26 (t26 (t26 (t26 (t26 bnew x) y) b) c) u) v = w at *
  have hW : RepW t w xw bw rw' := by subst hw; exact ⟨hx, hb, hr⟩
  by_cases k1' : (bsize (t289 16777216 t s w r p bnew 0 o) == 0) = true
  · rw [ite_eq_left k1'] at h; exact absurd rfl h
  rw [ite_eq_right k1'] at h ⊢
  obtain ⟨w1, W1, W2⟩ := t289_sound L hs hsl hW hr' 16777216 F p bnew 0 o [] hp hF1 repQ_nil (by simp [bnew]) (by simp) (bs0 k1')
  rw [W2] at h ⊢
  have M : (if (z == 1) = true then t280 105 (t26 (t280 120 (t26 (if (v == 0) = true then t281 0 (o ++ w1) else t281 1 (t26 (t280 110 (o ++ w1)) 10)) 15)) 15) else
      if (v == 0) = true then t281 0 (o ++ w1) else t281 1 (t26 (t280 110 (o ++ w1)) 10)) = o ++ (w1 ++ midW bw (z == 1)) := by
    unfold midW
    by_cases v0 : v = 0
    · rw [hn.1 v0]; rcases hz with rfl | rfl <;> simp [v0, t280_eq, t281_eq, bpush, ZERO, X, I]
    · have : bw ≠ [] := fun e => v0 (hn.2 e)
      rcases hz with rfl | rfl <;> simp [v0, this, t280_eq, t281_eq, bpush, ONE, N, X, I]
  rw [M] at h ⊢
  by_cases k2 : (bsize (t289 16777216 t s w e a bnew 0 (o ++ (w1 ++ midW bw (z == 1)))) == 0) = true
  · rw [ite_eq_left k2] at h; exact absurd rfl h
  rw [ite_eq_right k2] at h ⊢
  obtain ⟨w2, V1, V2⟩ := t289_sound L hs hsl hW he 16777216 F a bnew 0 _ [] ha hF2 repQ_nil (by simp [bnew]) (by simp) (bs0 k2)
  refine ⟨?_, w1, w2, W1, V1, by rw [V2]; simp⟩
  dsimp only
  by_cases v0 : v = 0
  · rw [ite_eq_left (bT v0), ite_eq_left (hn.1 v0)]
  · rw [ite_eq_right (bN v0), ite_eq_right (fun e => v0 (hn.2 e))]

theorem t293_sound (L : t.length < 16777216) {s : Buf} {ds : Defs} (hs : RepD t s ds) (hsl : s.length < 16777216) {x y : UInt64} {xw : W} (hx : Rng t x y xw) {z : UInt64} (hz : z = 0 ∨ z = 1)
    {j p e : UInt64} (hp : p.toNat ≤ t.length) (he : e.toNat ≤ t.length) {o : Buf} (h : (t293 t s x y z j p e o).1 ≠ 0) :
    ∃ w c, clause ds xw (z == 1) j.toNat (t.length - e.toNat) (t.drop p.toNat) = some (w, c) ∧ (t293 t s x y z j p e o).1 = (if c then 1 else 2) ∧ (t293 t s x y z j p e o).2 = o ++ w := by
  unfold t293 at h ⊢
  unfold clause
  obtain ⟨p1, p2, p3, p4⟩ := t290_eq L 16777216 ((t.drop p.toNat).length + 1) p 0 hp (by omega) (by simp) (by simp; omega)
  generalize t290 16777216 t p 0 = R at *
  obtain ⟨c, r⟩ := R
  dsimp only at p1 p2 p3 p4 h ⊢
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at p1
  by_cases k : c = j
  case neg => rw [ite_eq_right (bN k)] at h; exact absurd rfl h
  rw [ite_eq_left (bT k)] at h ⊢
  rw [ite_eq_right (by rw [← p1, k]; simp), p2, List.length_drop]
  have T2 : (t.drop r.toNat).take 2 = [30, 31] ↔ (bget t r = 30 ∧ bget t (r + 1) = 31) := by
    constructor
    · intro e
      have hd : (t.drop r.toNat).head? = some 30 := by cases h' : t.drop r.toNat with
        | nil => rw [h'] at e; cases e
        | cons a l => rw [h'] at e; simp at e; rw [e.1]; rfl
      have k30 := (head_drop t r 30 (by decide)).1 hd
      have lr := lt_of_hd (by decide) k30
      refine ⟨k30, (head_drop t (r + 1) 31 (by decide)).1 ?_⟩
      rw [add1 (by omega)]
      rw [head_bget t r lr] at e
      cases h' : t.drop (r.toNat + 1) with
      | nil => rw [h'] at e; simp at e
      | cons a l => rw [h'] at e; simp at e; rw [e.2]; rfl
    · rintro ⟨k30, k31⟩
      have lr := lt_of_hd (by decide) k30
      have lr' := lt_of_hd (by decide) k31
      have e1 := add1 (p := r) (by omega)
      rw [head_bget t r lr, ← e1, head_bget t (r + 1) lr', k30, k31]; rfl
  unfold lpat
  by_cases k30 : bget t r = 30 ∧ bget t (r + 1) = 31
  · have ck : ((if (bget t r == 30) = true then bget t (r + 1) else 0) == 31) = true := by rw [ite_eq_left (bT k30.1)]; exact bT k30.2
    rw [ite_eq_left ck] at h ⊢
    have lr' := lt_of_hd (by decide) k30.2
    have lr := lt_of_hd (by decide) k30.1
    rw [add1 (by omega)] at lr'
    have e2 := add2 (p := r) (by omega)
    rw [ite_eq_left (T2.2 k30), Option.bind_some, List.drop_drop, ← e2]
    obtain ⟨g1, g2, w, w', g3, g4, g5⟩ := t294_sound L hs hsl hx rng_none rng_none ⟨fun _ => rfl, fun _ => rfl⟩ hz hp p4 he (by omega) (F := (t.drop p.toNat).length + 1) (by simp) (by simp; omega) h
    dsimp only
    rw [ite_eq_right (by rintro ⟨c1, c2⟩; rcases g1 with g | ⟨g, g'⟩; exact c1 g; rcases c2 with c2 | c2; rw [g] at c2; cases c2; exact c2 g'), g3, Option.bind_some, g4]
    exact ⟨_, _, rfl, by rw [g2]; simp, by rw [g5]; simp [midW]⟩
  have ck : ¬ ((if (bget t r == 30) = true then bget t (r + 1) else 0) == 31) = true := by
    by_cases k' : bget t r = 30
    · rw [ite_eq_left (bT k')]; exact bN fun e => k30 ⟨k', e⟩
    · rw [ite_eq_right (bN k')]; decide
  rw [ite_eq_right ck] at h ⊢
  rw [ite_eq_right (fun e => k30 (T2.1 e))]
  by_cases kb : t291 t r = 1
  case neg => rw [ite_eq_right (by rw [ite_eq_right (bN kb)]; decide)] at h; exact absurd rfl h
  obtain ⟨b0, okb⟩ := t291_sound L kb
  rcases tk L r with ⟨h', -⟩ | ⟨-, a1, a2, a3, a4, -⟩
  · exact absurd h' b0
  generalize t147 t r = b at *
  rw [ite_eq_left (bT kb)] at h ⊢
  by_cases k86 : bget t b = 86
  case neg => rw [ite_eq_right (by rw [ite_eq_right (bN k86)]; decide)] at h; exact absurd rfl h
  rw [ite_eq_left (bT k86)] at h ⊢
  by_cases kt : t291 t (b + 1) = 1
  case neg => rw [ite_eq_right (bN kt)] at h; exact absurd rfl h
  rw [ite_eq_left (bT kt)] at h ⊢
  obtain ⟨v0, okt⟩ := t291_sound L kt
  rcases tk L (b + 1) with ⟨h', -⟩ | ⟨-, b1, b2, b3, b4, -⟩
  · exact absurd h' v0
  generalize t147 t (b + 1) = v at *
  have lb := lt_of_hd (by decide) k86
  have eb := add1 (p := b) (by omega)
  have E := t150_eq t r b (b + 1) v L (by omega) a2 (by omega) b2
  have W4 := t4_eq t r b L a1 a2
  have ne : slice t r.toNat b.toNat ≠ slice t (b + 1).toNat v.toNat ∨ slice t r.toNat b.toNat = WILD := by
    by_cases k1 : t150 t r b (b + 1) v = 1
    · rw [ite_eq_left (bT k1), W4] at h
      by_cases k2 : slice t r.toNat b.toNat = WILD
      · exact .inr k2
      · rw [ite_eq_right k2, ite_eq_right (by decide)] at h; exact absurd rfl h
    · exact .inl fun e => k1 (E.2 e)
  have cw : ((if (t150 t r b (b + 1) v == 1) = true then t4 t r b else 1) == 1) = true := by
    by_cases k1 : t150 t r b (b + 1) v = 1
    · rw [ite_eq_left (bT k1), W4, ite_eq_left (ne.resolve_left fun c => c (E.1 k1))]; rfl
    · rw [ite_eq_right (bN k1)]; rfl
  rw [ite_eq_left cw] at h ⊢
  rw [a3, Option.bind_some]
  dsimp only
  rw [ite_eq_right (show ¬ (t.drop b.toNat).head? ≠ some CONS from fun c => c ((head_drop t b 86 (by decide)).2 k86)), tail_drop L lb, b3, Option.bind_some]
  dsimp only
  rw [ite_eq_left ⟨okb, okt, ne⟩, Option.bind_some]
  have bne : slice t r.toNat b.toNat ≠ [] := fun e => by have := congrArg List.length e; rw [slice_len (by omega) a2] at this; simp at this; omega
  obtain ⟨g1, g2, w, w', g3, g4, g5⟩ := t294_sound L hs hsl hx (rng_tok a1 a2) (rng_tok b1 b2) ⟨fun e => absurd e v0, fun e => absurd e bne⟩ hz hp p4 he b2 (F := (t.drop p.toNat).length + 1) (by simp) (by simp; omega) h
  dsimp only
  rw [ite_eq_right (by rintro ⟨c1, c2⟩; rcases g1 with g | ⟨g, g'⟩; exact c1 g; rcases c2 with c2 | c2; rw [g] at c2; cases c2; exact c2 g'), g3, Option.bind_some, g4]
  exact ⟨_, _, rfl, by rw [g2]; simp, by rw [g5]; simp [midW]⟩

theorem up (L : t.length < 16777216) (c : UInt64) (c5 : c ≠ 5) (c14 : c ≠ 14) {i : UInt64} (f : Nat) (hi : i.toNat ≤ t.length) (hf : t.length - i.toNat < f) (h : t140 16777216 t i c 0 ≠ 0) :
    i.toNat ≤ (t140 16777216 t i c 0).toNat ∧ (t140 16777216 t i c 0).toNat ≤ t.length ∧
      upto c f (t.drop i.toNat) 0 = some (slice t i.toNat (t140 16777216 t i c 0).toNat, t.drop (t140 16777216 t i c 0).toNat) := by
  simpa using t140_sound c c5 c14 16777216 f t i 0 L hi hf (by simp) h

theorem t295_sound (L : t.length < 16777216) {s : Buf} {ds : Defs} (hs : RepD t s ds) (hsl : s.length < 16777216) {x y : UInt64} {xw : W} (hx : Rng t x y xw) {z : UInt64} (hz : z = 0 ∨ z = 1)
    {j p e : UInt64} (hp : p.toNat ≤ t.length) (he : e.toNat ≤ t.length) {o : Buf} (h : t295 t s x y z j p e o ≠ []) :
    ∃ w, both ds xw (z == 1) j.toNat (t.length - e.toNat) (t.drop p.toNat) = some w ∧ t295 t s x y z j p e o = o ++ w := by
  unfold t295 at h ⊢
  unfold both
  dsimp only at h ⊢
  by_cases u0 : t140 16777216 t p 18 0 = 0
  · rw [u0, ite_eq_right (by simp)] at h; exact (no h).elim
  obtain ⟨u1, u2, u3⟩ := up L 18 (by decide) (by decide) ((t.drop p.toNat).length + 1) hp (by simp) u0
  generalize t140 16777216 t p 18 0 = u at *
  rw [ite_eq_right (bN u0)] at h ⊢
  by_cases k18 : bget t u = 18
  case neg => rw [ite_eq_right (bN k18)] at h; exact (no h).elim
  rw [ite_eq_left (bT k18)] at h ⊢
  have lu := lt_of_hd (by decide) k18
  have eu := add1 (p := u) (by omega)
  rw [u3, Option.bind_some]
  dsimp only
  rw [ite_eq_right (fun c => c ((head_drop t u 18 (by decide)).2 k18)), List.length_drop, tail_drop L lu]
  have A := t293_sound L hs hsl hx hz (j := j) (p := p) (e := u) (o := o) hp u2
  generalize t293 t s x y z j p u o = R at *
  obtain ⟨a, o1⟩ := R
  dsimp only at A h ⊢
  by_cases a0 : a = 0
  · rw [ite_eq_left (bT a0)] at h; exact (no h).elim
  rw [ite_eq_right (bN a0)] at h ⊢
  obtain ⟨w1, c1, A1, A2, A3⟩ := A a0
  have B := t293_sound L hs hsl hx hz (j := j) (p := u + 1) (e := e) (o := t26 o1 18) (by omega) he
  generalize t293 t s x y z j (u + 1) e (t26 o1 18) = R at *
  obtain ⟨b, o2⟩ := R
  dsimp only at B h ⊢
  by_cases b0 : b = 0
  · rw [ite_eq_left (bT b0)] at h; exact (no h).elim
  rw [ite_eq_right (bN b0)] at h ⊢
  obtain ⟨w2, c2, B1, B2, B3⟩ := B b0
  by_cases ab : a = b
  · rw [ite_eq_left (bT ab)] at h; exact (no h).elim
  rw [ite_eq_right (bN ab)]
  rw [A1, Option.bind_some, B1, Option.bind_some]
  dsimp only
  rw [ite_eq_right (by rintro rfl; exact ab (by rw [A2, B2]))]
  exact ⟨_, rfl, by rw [B3, A3]; simp [bpush]⟩

/-! ### the header (t296 to t301) -/

theorem t296_eq (L : t.length < 16777216) {a b : UInt64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ t.length) (o : Buf) : t296 t a b o = o ++ bnds (slice t a.toNat b.toNat) := by
  unfold t296
  rw [t6_eq _ t _ _ _ L h2 h1 (by omega)]
  simp [t280_eq, bpush, bnds, N, X, I]

theorem t260_all (n : Nat) (a : UInt64) (o : Buf) : t260 n a o = o ++ t260 n a [] := by
  induction n generalizing a o with
  | zero => simp [t260]
  | succ n ih => simp only [t260]; rw [ih, ih (o := t26 [] _)]; simp [bpush]
theorem t297_eq (o : Buf) : t297 o = o ++ mat := by
  unfold t297
  rw [t260_all, t260_all, t280_eq, t260_all, t260_all _ _ o]
  simp only [List.append_assoc]; congr 1

theorem get0 {i : UInt64} (h : t.length ≤ i.toNat) : bget t i = 0 := bget_end h
/-- the words at `i` -/
theorem take_at {i : UInt64} {k : UInt64} {P : W} (hk : k ≠ 0) (hi : i.toNat < 2 ^ 62) : (t.drop i.toNat).take (P.length + 1) = k :: P ↔ (bget t i = k ∧ (t.drop (i + 1).toNat).take P.length = P) := by
  have e1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  by_cases hl : i.toNat < t.length
  · rw [head_bget t i hl, e1]; simp
  · rw [List.drop_eq_nil_of_le (by omega), get0 (by omega)]; simp [Ne.symm hk]
theorem take_at1 {i : UInt64} {k : UInt64} (hk : k ≠ 0) (hi : i.toNat < 2 ^ 62) : (t.drop i.toNat).take 1 = [k] ↔ bget t i = k := by
  simpa using take_at (t := t) (P := []) hk hi

/-- `t298` finds the type, or there is none -/
theorem t298_eq {i z : UInt64} (hz : z ≠ 0) (hi : i.toNat < 2 ^ 26) : (t298 t i z = 0 ∧ lty z (t.drop i.toNat) = none) ∨
    (t298 t i z ≠ 0 ∧ ∃ T, lty z (t.drop i.toNat) = some T ∧ (t298 t i z).toNat = i.toNat + T.length ∧ T = slice t i.toNat (t298 t i z).toNat ∧ bget t (t298 t i z) = z ∧ (t298 t i z).toNat < t.length ∧ 1 ≤ T.length) := by
  have e1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have e2 : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  have e3 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have A : (t.drop i.toNat).take 3 = [37, 38, z] ↔ (bget t i = 37 ∧ bget t (i + 1) = 38 ∧ bget t (i + 2) = z) := by
    rw [show (3 : Nat) = ([38, z] : W).length + 1 from rfl, take_at (by decide) (by omega), show ([38, z] : W).length = ([z] : W).length + 1 from rfl, take_at (by decide) (by omega), e3]
    exact and_congr Iff.rfl (and_congr Iff.rfl (take_at1 hz (by omega)))
  have B : (t.drop i.toNat).take 2 = [4, z] ↔ (bget t i = 4 ∧ bget t (i + 1) = z) := by
    rw [show (2 : Nat) = ([z] : W).length + 1 from rfl, take_at (by decide) (by omega)]
    exact and_congr Iff.rfl (take_at1 hz (by omega))
  unfold t298 lty
  by_cases a : bget t i = 37 ∧ bget t (i + 1) = 38 ∧ bget t (i + 2) = z
  · have c : ((if (bget t i == 37) = true then if (bget t (i + 1) == 38) = true then bget t (i + 2) else 0 else 0) == z) = true := by
      rw [ite_eq_left (bT a.1), ite_eq_left (bT a.2.1)]; exact bT a.2.2
    rw [ite_eq_left c, ite_eq_left (A.2 a)]
    have l2 := lt_of_hd hz a.2.2
    have h := A.2 a
    refine .inr ⟨fun c => by have := congrArg UInt64.toNat c; rw [e2] at this; simp at this, _, rfl, e2, ?_, a.2.2, l2, by decide⟩
    unfold slice; rw [e2, show i.toNat + 2 - i.toNat = 2 by omega]
    have := congrArg (List.take 2) h; rw [List.take_take] at this; exact this.symm
  have c : ¬ ((if (bget t i == 37) = true then if (bget t (i + 1) == 38) = true then bget t (i + 2) else 0 else 0) == z) = true := by
    intro c; apply a
    by_cases a1 : bget t i = 37
    · by_cases a2 : bget t (i + 1) = 38
      · rw [ite_eq_left (bT a1), ite_eq_left (bT a2)] at c; exact ⟨a1, a2, by simpa using c⟩
      · rw [ite_eq_left (bT a1), ite_eq_right (bN a2)] at c; exact absurd (by simpa using c) hz.symm
    · rw [ite_eq_right (bN a1)] at c; exact absurd (by simpa using c) hz.symm
  rw [ite_eq_right c, ite_eq_right (fun e => a (A.1 e))]
  by_cases b : bget t i = 4 ∧ bget t (i + 1) = z
  · have c : ((if (bget t i == 4) = true then bget t (i + 1) else 0) == z) = true := by rw [ite_eq_left (bT b.1)]; exact bT b.2
    rw [ite_eq_left c, ite_eq_left (B.2 b)]
    have h := B.2 b
    refine .inr ⟨fun c => by have := congrArg UInt64.toNat c; rw [e1] at this; simp at this, _, rfl, e1, ?_, b.2, lt_of_hd hz b.2, by decide⟩
    unfold slice; rw [e1, show i.toNat + 1 - i.toNat = 1 by omega]
    have := congrArg (List.take 1) h; rw [List.take_take] at this; exact this.symm
  · have c : ¬ ((if (bget t i == 4) = true then bget t (i + 1) else 0) == z) = true := by
      intro c; apply b
      by_cases b1 : bget t i = 4
      · rw [ite_eq_left (bT b1)] at c; exact ⟨b1, by simpa using c⟩
      · rw [ite_eq_right (bN b1)] at c; exact absurd (by simpa using c) hz.symm
    rw [ite_eq_right c, ite_eq_right (fun e => b (B.1 e))]; exact .inl ⟨rfl, rfl⟩

theorem t299_eq (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (i c : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    c.toNat + (t.length - i.toNat) < 2 ^ 62 → (t299 n t i e c).toNat = c.toNat + names (t.length - e.toNat) f (t.drop i.toNat) ∧ (t299 n t i e c).toNat ≤ c.toNat + (t.length - i.toNat)
  | 0, _, _, _, _, h, _, _ => by omega
  | _ + 1, 0, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, c, hi, h1, h2, h3 => by
    simp only [t299, names, List.length_drop]
    by_cases hlt : i < e
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hlt
      rw [ite_eq_right hlt, ite_eq_left (by omega)]; omega
    have hl := UInt64.lt_iff_toNat_lt.1 hlt
    rw [ite_eq_left hlt, ite_eq_right (show ¬ t.length - i.toNat ≤ t.length - e.toNat by omega)]
    rcases tk L i with ⟨h, a⟩ | ⟨h, a1, a2, a3, a4, -⟩
    · rw [h, a, ite_eq_left (by rfl)]; dsimp only; omega
    rw [ite_eq_right (bN h), a3]
    dsimp only
    rw [a4]
    have T : ((if (bget t i == 14) = true then if (bget t (t147 t i) == 14) = true then 8 else bget t (t147 t i) else 0) == 8) = true ↔
        (some (bget t i) = some 14 ∧ ((t.drop (t147 t i).toNat).head? = some 14 ∨ (t.drop (t147 t i).toNat).head? = some 8)) := by
      rw [head_drop t _ 14 (by decide), head_drop t _ 8 (by decide)]
      by_cases k : bget t i = 14
      · by_cases k' : bget t (t147 t i) = 14 <;> simp [k, k']
      · simp [k]
    by_cases k : some (bget t i) = some 14 ∧ ((t.drop (t147 t i).toNat).head? = some 14 ∨ (t.drop (t147 t i).toNat).head? = some 8)
    · rw [ite_eq_left (T.2 k), ite_eq_left k]
      have ec : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := t299_eq L he n f (t147 t i) (c + 1) a2 (by omega) (by omega) (by omega)
      omega
    · rw [ite_eq_right (fun c => k (T.1 c)), ite_eq_right k]
      have := t299_eq L he n f (t147 t i) c a2 (by omega) (by omega) (by omega)
      omega

/-- a group `( x : T )` found at `g`, or none -/
def Grp (t : Buf) (g : UInt64) (gw : W) : Prop := (g = 0 ∧ gw = []) ∨ (0 < g.toNat ∧ g.toNat < t.length ∧ gw = t.drop g.toNat)

theorem t300_eq (L : t.length < 16777216) {x y e : UInt64} (hx : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length) (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (i g : UInt64) (gw : W), 0 < i.toNat → i.toNat ≤ t.length →
    t.length - i.toNat < n → t.length - i.toNat < f → Grp t g gw → Grp t (t300 n t x y i e g) (grp (slice t x.toNat y.toNat) (t.length - e.toNat) f (t.drop i.toNat) gw) ∧
      (t300 n t x y i e g = g ∨ (i.toNat ≤ (t300 n t x y i e g).toNat ∧ (t300 n t x y i e g).toNat < e.toNat))
  | 0, _, _, _, _, _, _, h, _, _ => by omega
  | _ + 1, 0, _, _, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, g, gw, h0, hi, h1, h2, hg => by
    simp only [t300, grp, List.length_drop]
    by_cases hlt : i < e
    case neg =>
      have := (not_congr UInt64.lt_iff_toNat_lt).1 hlt
      rw [ite_eq_right hlt, ite_eq_left (by omega)]; exact ⟨hg, .inl rfl⟩
    have hl := UInt64.lt_iff_toNat_lt.1 hlt
    rw [ite_eq_left hlt, ite_eq_right (show ¬ t.length - i.toNat ≤ t.length - e.toNat by omega)]
    rcases tk L i with ⟨h, a⟩ | ⟨h, a1, a2, a3, a4, a5⟩
    · rw [h, a, ite_eq_left (by rfl)]; exact ⟨hg, .inl rfl⟩
    rw [ite_eq_right (bN h), a3]
    dsimp only
    simp only [a5 6 (by decide) (by decide)]
    generalize t147 t i = j at *
    have s2 : (y - x).toNat = y.toNat - x.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hx)
    have u1 : (j + (y - x)).toNat = j.toNat + (y.toNat - x.toNat) := by rw [addU (by omega) (by omega), s2]
    have u2 : (j + (y - x) + 1).toNat = j.toNat + (y.toNat - x.toNat) + 1 := by rw [UInt64.toNat_add, u1]; simp; omega
    have D : (t.drop j.toNat).drop ((slice t x.toNat y.toNat).length + 1) = t.drop (j + (y - x) + 1).toNat := by rw [List.drop_drop, u2, slice_len hx hy]; rfl
    have P : (slice t x.toNat y.toNat ++ [8]).isPrefixOf (t.drop j.toNat) = true ↔ (t17 16777216 t x y j = 1 ∧ bget t (j + (y - x)) = 8) := by
      rw [pfx_app, ← t17_pfx L hx hy a2, Bool.and_eq_true, beq_iff_eq, List.drop_drop, slice_len hx hy, ← u1, ← head_drop t (j + (y - x)) 8 (by decide)]
      refine and_congr Iff.rfl ?_
      cases t.drop (j + (y - x)).toNat with
      | nil => simp
      | cons a l => simp only [List.isPrefixOf, Bool.and_true, beq_iff_eq, List.head?_cons, Option.some.injEq]; exact eq_comm
    have T : ((if (bget t i == 6) = true then if (t17 16777216 t x y j == 1) = true then if (bget t (j + (y - x)) == 8) = true then t298 t (j + (y - x) + 1) 7 else 0 else 0 else 0) == 0) = true ↔
        ¬ (bget t i = 6 ∧ (slice t x.toNat y.toNat ++ [8]).isPrefixOf (t.drop j.toNat) = true ∧ (lty 7 ((t.drop j.toNat).drop ((slice t x.toNat y.toNat).length + 1))).isSome = true) := by
      rw [P, D]
      by_cases k1 : bget t i = 6
      case neg => rw [ite_eq_right (bN k1)]; exact ⟨fun _ c => k1 c.1, fun _ => rfl⟩
      rw [ite_eq_left (bT k1)]
      by_cases k2 : t17 16777216 t x y j = 1
      case neg => rw [ite_eq_right (bN k2)]; exact ⟨fun _ c => k2 c.2.1.1, fun _ => rfl⟩
      rw [ite_eq_left (bT k2)]
      by_cases k3 : bget t (j + (y - x)) = 8
      case neg => rw [ite_eq_right (bN k3)]; exact ⟨fun _ c => k3 c.2.1.2, fun _ => rfl⟩
      rw [ite_eq_left (bT k3)]
      clear D P
      generalize j + (y - x) + 1 = u' at *
      rcases t298_eq (t := t) (i := u') (z := 7) (by decide) (by rw [u2]; omega) with ⟨z1, z2⟩ | ⟨z1, T, z2, -⟩
      · simp [k1, k2, k3, z1, z2]
      · simp [k1, k2, k3, z1, z2]
    have IH := fun g gw hg => t300_eq L hx hy he n f j g gw (by omega) a2 (by omega) (by omega) hg
    by_cases k : bget t i = 6 ∧ (slice t x.toNat y.toNat ++ [8]).isPrefixOf (t.drop j.toNat) = true ∧ (lty 7 ((t.drop j.toNat).drop ((slice t x.toNat y.toNat).length + 1))).isSome = true
    · rw [ite_eq_right (fun c => (T.1 c) k), ite_eq_left k]
      obtain ⟨q1, q2⟩ := IH i (t.drop i.toNat) (.inr ⟨h0, by omega, rfl⟩)
      refine ⟨q1, .inr ?_⟩
      rcases q2 with q2 | q2
      · rw [q2]; omega
      · omega
    · rw [ite_eq_left (T.2 k), ite_eq_right k]
      obtain ⟨q1, q2⟩ := IH g gw hg
      refine ⟨q1, q2.imp id fun q => ?_⟩; omega

theorem t301_sound (L : t.length < 16777216) : ∀ (n : Nat) (i j : UInt64), i.toNat ≤ t.length → t301 n t i j ≠ 0 →
    i.toNat ≤ (t301 n t i j).toNat ∧ (t301 n t i j).toNat ≤ t.length ∧ arrs j.toNat (t.drop i.toNat) = some (t.drop (t301 n t i j).toNat)
  | 0, _, _, _, h => absurd rfl h
  | n + 1, i, j, hi, h => by
    simp only [t301] at h ⊢
    by_cases j0 : j = 0
    · subst j0; rw [ite_eq_left (by rfl)]; exact ⟨Nat.le_refl _, hi, rfl⟩
    rw [ite_eq_right (bN j0)] at h ⊢
    have hj : (j - 1).toNat + 1 = j.toNat := by
      have : j.toNat ≠ 0 := fun e => j0 (UInt64.toNat_inj.1 e)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
    by_cases u0 : t140 16777216 t i 17 0 = 0
    · rw [u0, ite_eq_right (by simp)] at h; exact absurd rfl h
    obtain ⟨u1, u2, u3⟩ := up L 17 (by decide) (by decide) ((t.drop i.toNat).length + 1) hi (by simp) u0
    generalize t140 16777216 t i 17 0 = u at *
    rw [ite_eq_right (bN u0)] at h ⊢
    by_cases k : bget t u = 17
    case neg => rw [ite_eq_right (bN k)] at h; exact absurd rfl h
    rw [ite_eq_left (bT k)] at h ⊢
    have lu := lt_of_hd (by decide) k
    have eu := add1 (p := u) (by omega)
    obtain ⟨v1, v2, v3⟩ := t301_sound L n (u + 1) (j - 1) (by omega) h
    refine ⟨by omega, v2, ?_⟩
    rw [← hj]
    simp only [arrs]
    rw [u3, Option.bind_some]
    dsimp only
    rw [ite_eq_left ((head_drop t u 17 (by decide)).2 k), tail_drop L lu]; exact v3

/-! ### a def over a list (t302 to t306) -/

theorem sl_drop {a b : UInt64} (h : a.toNat ≤ b.toNat) (hb : b.toNat ≤ t.length) : sl (t.drop a.toNat) (t.drop b.toNat).length = slice t a.toNat b.toNat := take_rest h hb
theorem sl_drop' {a b : UInt64} (h : a.toNat ≤ b.toNat) (hb : b.toNat ≤ t.length) : sl (t.drop a.toNat) (t.length - b.toNat) = slice t a.toNat b.toNat := by
  rw [← sl_drop h hb, List.length_drop]

/-- what a run on a def says: the new table and the words -/
def Done (t s : Buf) (ds : Defs) (a r : UInt64) (o : Buf) (S : Option (W × Nat)) (R : Buf × Buf) : Prop :=
  ∃ w j, S = some (w, j) ∧ R.2 = o ++ w ∧ RepD t R.1 (ds ++ [(slice t a.toNat r.toNat, j)]) ∧ R.1.length = s.length + 3

theorem t302_sound (L : t.length < 16777216) {s : Buf} {ds : Defs} (hs : RepD t s ds) (hsl : s.length + 3 < 16777216) {a r e c b j : UInt64} (har : a.toNat ≤ r.toNat) (hr : r.toNat ≤ t.length)
    (hrc : r.toNat ≤ c.toNat) (hc : bget t c = 8) (hb : bget t b = 18) (he : e.toNat ≤ t.length) (hj : j.toNat < 16777216) {o : Buf} (h : (t302 t a r e c b j s o).2 ≠ []) :
    Done t s ds a r o (eqn ds (slice t a.toNat r.toNat) (t.drop r.toNat) (t.drop c.toNat) (t.drop b.toNat) j.toNat (t.length - e.toNat)) (t302 t a r e c b j s o) := by
  have lc := lt_of_hd (by decide) hc
  have lb := lt_of_hd (by decide) hb
  have ec := add1 (p := c) (by omega)
  have eb := add1 (p := b) (by omega)
  unfold t302 at h ⊢
  unfold eqn
  dsimp only at h ⊢
  by_cases u0 : t301 16777216 t (c + 1) j = 0
  · rw [u0] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  obtain ⟨u1, u2, u3⟩ := t301_sound L _ _ _ (by omega) u0
  generalize t301 16777216 t (c + 1) j = u at *
  rw [ite_eq_right (bN u0)] at h ⊢
  rcases t298_eq (t := t) (i := u) (z := 17) (by decide) (by omega) with ⟨l0, -⟩ | ⟨l0, T, l1, l2, l3, l4, l5, l6⟩
  · rw [l0] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  generalize t298 t u 17 = l at *
  rw [ite_eq_right (bN l0)] at h ⊢
  have el := add1 (p := l) (by omega)
  by_cases v0 : t140 16777216 t (l + 1) 17 0 = 0
  · rw [v0] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  obtain ⟨v1, v2, v3⟩ := up L 17 (by decide) (by decide) ((t.drop u.toNat).length + 1) (i := l + 1) (by omega) (by simp; omega) v0
  generalize t140 16777216 t (l + 1) 17 0 = v at *
  rw [ite_eq_right (bN v0)] at h ⊢
  rw [tail_drop L lc, u3, Option.bind_some, l1, Option.bind_some]
  have D1 : (t.drop u.toNat).drop (T.length + 1) = t.drop (l + 1).toNat := by rw [List.drop_drop, el, l2]; rfl
  have D2 : (t.drop u.toNat).drop T.length = t.drop l.toNat := by rw [List.drop_drop, l2]
  rw [D1, D2, v3, Option.bind_some]
  dsimp only
  by_cases ub : u < b
  case neg => rw [ite_eq_right ub] at h; exact (h rfl).elim
  have ub' := UInt64.lt_iff_toNat_lt.1 ub
  rw [ite_eq_left ub] at h ⊢
  simp only [List.length_drop]
  rw [ite_eq_right (show ¬ t.length - u.toNat ≤ t.length - b.toNat by omega)]
  have J : ((if (j == 0) = true then if v < b then k0 else 1 else 0) == 1) = true ↔ (j.toNat = 0 ∧ t.length - v.toNat ≤ t.length - b.toNat) := by
    by_cases j0 : j = 0
    · subst j0
      by_cases vb : v < b
      · have := UInt64.lt_iff_toNat_lt.1 vb
        rw [ite_eq_left (by rfl), ite_eq_left vb]
        constructor
        · intro c; exact absurd c (by decide)
        · rintro ⟨-, c⟩; omega
      · have := (not_congr UInt64.lt_iff_toNat_lt).1 vb
        rw [ite_eq_left (by rfl), ite_eq_right vb]; exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => rfl⟩
    · rw [ite_eq_right (bN j0)]
      constructor
      · intro c; exact absurd c (by decide)
      · rintro ⟨c, -⟩; exact absurd (UInt64.toNat_inj.1 c) j0
  have lub : l.toNat < b.toNat := by
    -- between u and l stand only the words of the type
    apply Classical.byContradiction; intro c
    have hlb : b.toNat < l.toNat := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with c | c
      · exact c
      · have : b = l := UInt64.toNat_inj.1 c
        rw [this, l4] at hb; exact absurd hb (by decide)
    have hm : bget t b ∈ T := by
      rw [l3, PrjSpec.slice_cut (e := b.toNat) (by omega) (by omega), slice_cons (i := b.toNat) hlb (by omega), ← BufL.bget_eq_getD]; simp
    rw [hb] at hm
    unfold lty at l1; split at l1
    · cases l1; revert hm; decide
    · split at l1
      · cases l1; revert hm; decide
      · cases l1
  by_cases jj : j.toNat = 0 ∧ t.length - v.toNat ≤ t.length - b.toNat
  · rw [ite_eq_left (J.2 jj)] at h ⊢; rw [ite_eq_left jj]
    obtain ⟨n1, n2⟩ := t299_eq L (e := c) (by omega) 16777216 ((t.drop r.toNat).length + 1) r 0 hr (by omega) (by simp) (by simp; omega)
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at n1 n2
    simp only [List.length_drop] at n1
    generalize t299 16777216 t r c 0 = n at *
    have hs' := repD_add hs har hr (show n.toNat < 16777216 by omega)
    have es : t26 (t26 (t26 s a) r) n = s ++ [a, r, n] := by simp [bpush]
    rw [es] at h ⊢
    obtain ⟨w, w1, w2⟩ := t295_sound L hs' (by simpa using hsl) rng_none (z := 0) (.inl rfl) (j := 0) (p := b + 1) (e := e) (by omega) he h
    rw [show ((0 : UInt64) == 1) = false from rfl, show (0 : UInt64).toNat = 0 from rfl] at w1
    rw [← n1, tail_drop L lb, w1]
    refine ⟨_, _, rfl, ?_, hs', by simp⟩
    rw [w2, t297_eq, t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), t296_eq L (by omega) (by omega), t6_eq _ t _ _ _ L (by omega) hrc (by omega), sl_drop' hrc (by omega), sl_drop' (by omega) (by omega), ← l3]
    simp [bpush]
  rw [ite_eq_right (fun c => jj (J.1 c))] at h ⊢; rw [ite_eq_right jj]
  by_cases cr : c = r
  case neg => rw [ite_eq_right (bN cr)] at h; exact (h rfl).elim
  subst cr
  rw [ite_eq_left (bT rfl)] at h ⊢
  rw [ite_eq_right (fun c => c rfl)]
  have hs' := repD_add hs har hr hj
  have es : t26 (t26 (t26 s a) c) j = s ++ [a, c, j] := by simp [bpush]
  rw [es] at h ⊢
  obtain ⟨w, w1, w2⟩ := t295_sound L hs' (by simpa using hsl) rng_none (z := 1) (.inr rfl) (j := j) (p := b + 1) (e := e) (by omega) he h
  rw [show ((1 : UInt64) == 1) = true from rfl] at w1
  rw [tail_drop L lb, w1]
  refine ⟨_, _, rfl, ?_, hs', by simp⟩
  rw [w2, t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), sl_drop' (by omega) (by omega), sl_drop' (by omega) (by omega), ← l3]
  simp [bpush]

theorem t303_sound (L : t.length < 16777216) {s : Buf} {ds : Defs} (hs : RepD t s ds) (hsl : s.length + 3 < 16777216) {a r e g x y b : UInt64} (har : a.toNat ≤ r.toNat) (hr0 : 0 < r.toNat)
    (hrg : r.toNat ≤ g.toNat) (hg : g.toNat ≤ t.length) (hx : x.toNat < y.toNat) (hy : y.toNat ≤ t.length) (hxy : y = t147 t x) (h14 : bget t x = 14) (hb : b.toNat ≤ t.length) (he : e.toNat ≤ t.length)
    {o : Buf} (h : (t303 t a r e g x y b s o).2 ≠ []) :
    Done t s ds a r o (mtc ds (slice t a.toNat r.toNat) (t.drop r.toNat) (t.drop g.toNat) (slice t x.toNat y.toNat) (t.drop b.toNat) (t.length - e.toNat)) (t303 t a r e g x y b s o) := by
  unfold t303 at h ⊢
  unfold mtc
  dsimp only at h ⊢
  by_cases k1 : t201 16777216 t (x + 1) = 1
  case neg => rw [ite_eq_right (bN k1)] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  rw [ite_eq_left (bT k1)] at h ⊢
  have W4 := t4_eq t x y L hx hy
  by_cases k2 : slice t x.toNat y.toNat = WILD
  · rw [W4, ite_eq_left k2] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  rw [W4, ite_eq_right k2, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
  have ndot : dotted (slice t x.toNat y.toNat).tail = false := by
    have y0 : t147 t x ≠ 0 := by rw [← hxy]; rintro rfl; simp at hx
    rcases tk L x with ⟨c, -⟩ | ⟨-, -, -, a3, -, -⟩
    · exact absurd c y0
    rw [hxy]; exact name_dot L (by omega) h14 a3 k1
  rw [ite_eq_right (show ¬ (dotted (slice t x.toNat y.toNat).tail = true ∨ slice t x.toNat y.toNat = WILD) by rintro (c | c); rw [ndot] at c; cases c; exact k2 c)]
  obtain ⟨g1, g2⟩ := t300_eq L (x := x) (y := y) (e := g) (by omega) hy hg 16777216 ((t.drop r.toNat).length + 1) r 0 [] hr0 (by omega) (by omega) (by simp) (.inl ⟨rfl, rfl⟩)
  simp only [List.length_drop] at g1
  generalize t300 16777216 t x y r g 0 = q at *
  have lx : (slice t x.toNat y.toNat).length = y.toNat - x.toNat := slice_len (by omega) hy
  by_cases q0 : q = 0
  · rw [q0] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  have q0' : q.toNat ≠ 0 := fun e => q0 (UInt64.toNat_inj.1 e)
  rcases g1 with ⟨c, -⟩ | ⟨-, g1, g3⟩
  · exact absurd c q0
  have g4 : r.toNat ≤ q.toNat ∧ q.toNat < g.toNat := by rcases g2 with c | c; exact absurd c q0; exact c
  simp only [List.length_drop]
  rw [g3]
  rw [ite_eq_right (bN q0)] at h ⊢
  have s2 : (y - x).toNat = y.toNat - x.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  have u1 : (q + (y - x) + 2).toNat = q.toNat + (y.toNat - x.toNat) + 2 := by rw [UInt64.toNat_add, addU (by omega) (by omega), s2]; simp; omega
  generalize q + (y - x) + 2 = u at *
  have D1 : (t.drop q.toNat).drop ((slice t x.toNat y.toNat).length + 2) = t.drop u.toNat := by rw [List.drop_drop, lx, u1]; congr 1
  rw [D1]
  rcases t298_eq (t := t) (i := u) (z := 7) (by decide) (by omega) with ⟨l0, -⟩ | ⟨l0, T, l1, l2, l3, l4, l5, l6⟩
  · rw [l0] at h; simp only [beq_self_eq_true, ite_true] at h; exact (h rfl).elim
  generalize t298 t u 7 = l at *
  rw [ite_eq_right (bN l0)] at h ⊢
  have el := add1 (p := l) (by omega)
  have D2 : (t.drop q.toNat).drop ((slice t x.toNat y.toNat).length + T.length + 3) = t.drop (l + 1).toNat := by rw [List.drop_drop, lx, el, l2, u1]; congr 1; omega
  rw [l1, Option.bind_some, D2]
  have hW : RepW t (t26 (t26 (t26 (t26 (t26 (t26 bnew x) y) 0) 0) 0) 0) (slice t x.toNat y.toNat) [] [] := ⟨rng_tok hx hy, rng_none, rng_none⟩
  generalize t26 (t26 (t26 (t26 (t26 (t26 bnew x) y) 0) 0) 0) 0 = w0 at *
  generalize hO : t296 t u l (t6 16777216 t r q o) = O at *
  by_cases k3 : (bsize (t289 16777216 t s w0 g (l + 1) bnew 0 O) == 0) = true
  · rw [ite_eq_left k3] at h; exact (h rfl).elim
  rw [ite_eq_right k3] at h ⊢
  obtain ⟨w1, W1, W2⟩ := t289_sound L hs (by omega) hW hg 16777216 (t.length - r.toNat + 1) (l + 1) bnew 0 O [] (by omega) (by omega) repQ_nil (by simp [bnew]) (by simp) (bs0 k3)
  rw [W1, Option.bind_some]
  obtain ⟨n1, n2⟩ := t299_eq L (e := q) (by omega) 16777216 (t.length - r.toNat + 1) r 0 (by omega) (by omega) (by omega) (by simp; omega)
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at n1 n2
  generalize t299 16777216 t r q 0 = n at *
  have hs' := repD_add hs har (by omega) (show n.toNat < 16777216 by omega)
  have es : t26 (t26 (t26 s a) r) n = s ++ [a, r, n] := by simp [bpush]
  rw [es] at h ⊢
  obtain ⟨w, w1', w2⟩ := t295_sound L hs' (by simpa using hsl) (rng_tok hx hy) (z := 0) (.inl rfl) (j := 0) (p := b) (e := e) hb he h
  rw [show ((0 : UInt64) == 1) = false from rfl, show (0 : UInt64).toNat = 0 from rfl] at w1'
  rw [show (t.drop q.toNat).length = t.length - q.toNat from List.length_drop, ← n1, w1']
  refine ⟨_, _, rfl, ?_, hs', by simp⟩
  rw [w2, t297_eq, W2, ← hO, t296_eq L (by omega) (by omega), t6_eq _ t _ _ _ L (by omega) g4.1 (by omega), ← show (t.drop q.toNat).length = t.length - q.toNat from List.length_drop, sl_drop g4.1 (by omega), ← l3]
  simp

theorem t306_eq (L : t.length < 16777216) {i : UInt64} (hi : i.toNat ≤ t.length) : (t306 t i == 1) = isLP (t.drop i.toNat) := by
  unfold t306 isLP
  dsimp only
  have T2 : ((t.drop i.toNat).take 2 == [30, 31]) = ((if (bget t i == 30) = true then bget t (i + 1) else 0) == 31) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, show (2 : Nat) = ([31] : W).length + 1 from rfl, take_at (by decide) (by omega), show ([31] : W).length = 1 from rfl, take_at1 (by decide) (by rw [add1 (by omega)]; omega)]
    by_cases k : bget t i = 30
    · simp [k]
    · simp [k]
  rw [T2]
  by_cases c : ((if (bget t i == 30) = true then bget t (i + 1) else 0) == 31) = true
  · rw [ite_eq_left c, c]; rfl
  rw [ite_eq_right c, Bool.eq_false_iff.2 c, Bool.false_or]
  rcases tk L i with ⟨h, a⟩ | ⟨h, a1, a2, a3, a4, -⟩
  · rw [h, a]; rfl
  · rw [a3, ite_eq_right (bN h)]
    dsimp only
    have := head_drop t (t147 t i) 86 (by decide)
    by_cases k : bget t (t147 t i) = 86
    · rw [ite_eq_left (bT k), this.2 k]; rfl
    · rw [ite_eq_right (bN k)]
      have n : ((t.drop (t147 t i).toNat).head? == some CONS) = false := by simpa [CONS] using fun e => k (this.1 e)
      rw [n]; rfl

theorem pre_le : ∀ (f : Nat) (ts : W), (pre f ts).1 ≤ ts.length
  | 0, _ => by simp [pre]
  | f + 1, ts => by
    unfold pre
    split
    · rename_i a r h
      have e := congrArg List.length (splitTok_app h)
      have := splitTok_len h
      rw [List.length_append] at e
      have := pre_le f r.tail
      split
      · simp only [List.length_tail] at *; omega
      · simp
    · simp

/-- `t304` finds `:= match x with |`, or there is none -/
theorem t304_eq (L : t.length < 16777216) (e : UInt64) : (t304 t e = 0 ∧ scr (t.drop e.toNat) = none) ∨
    (t304 t e ≠ 0 ∧ ∃ x y, x = t147 t (e + 1) ∧ y = t147 t x ∧ x.toNat < y.toNat ∧ y.toNat ≤ t.length ∧ bget t x = 14 ∧ (t304 t e).toNat ≤ t.length ∧
      scr (t.drop e.toNat) = some (slice t x.toNat y.toNat, t.drop (t304 t e).toNat)) := by
  unfold t304 scr
  dsimp only
  by_cases k9 : bget t e = 9
  case neg => rw [ite_eq_right (bN k9), ite_eq_left (fun c => k9 ((head_drop t e 9 (by decide)).1 c))]; exact .inl ⟨rfl, rfl⟩
  have le := lt_of_hd (by decide) k9
  have ee := add1 (p := e) (by omega)
  rw [ite_eq_left (bT k9), ite_eq_right (show ¬ ((t.drop e.toNat).head? ≠ some 9) from fun c => c ((head_drop t e 9 (by decide)).2 k9)), tail_drop L le]
  rcases tk L (e + 1) with ⟨h, a⟩ | ⟨h, a1, a2, a3, -, -⟩
  · rw [h, a, ite_eq_right (show ¬ ((if ((0 : UInt64) == 0) = true then (0 : UInt64) else t2 t (e + 1) 0) == 1) = true from (by decide : ¬ ((0 : UInt64) == 1) = true))]; exact .inl ⟨rfl, rfl⟩
  rw [a3, Option.bind_some, ite_eq_right (bN h), t2_eq t _ _ L a1 a2]
  dsimp only
  generalize t147 t (e + 1) = m at *
  by_cases km : slice t (e + 1).toNat m.toNat = MATCH
  case neg => rw [ite_eq_right km, ite_eq_left km]; exact .inl ⟨rfl, rfl⟩
  rw [ite_eq_left km, ite_eq_right (show ¬ (slice t (e + 1).toNat m.toNat ≠ MATCH) from fun c => c km), ite_eq_left (show ((1 : UInt64) == 1) = true from rfl)]
  rcases tk L m with ⟨h', a⟩ | ⟨h', b1, b2, b3, b4, -⟩
  · rw [h', a]; exact .inl ⟨rfl, rfl⟩
  rw [b3, Option.bind_some, ite_eq_right (bN h')]
  dsimp only
  have ey : t147 t m = t147 t m := rfl
  generalize hyy : t147 t m = y at *
  rcases tk L y with ⟨h2, a⟩ | ⟨h2, c1, c2, c3, -, -⟩
  · rw [h2, a]; exact .inl ⟨rfl, rfl⟩
  rw [c3, Option.bind_some, ite_eq_right (bN h2), t3_eq t _ _ L c1 c2]
  dsimp only
  rw [b4]
  generalize t147 t y = w at *
  by_cases k : bget t m = 14 ∧ slice t y.toNat w.toNat = WITH ∧ bget t w = 18
  · obtain ⟨d1, d2, d3⟩ := k
    have lw := lt_of_hd (by decide) d3
    have ew := add1 (p := w) (by omega)
    rw [ite_eq_left (by rw [ite_eq_left (bT d1), ite_eq_left d2, ite_eq_left (by rfl)]; exact bT d3),
      ite_eq_right (by rintro (c | c | c); exact c (by rw [d1]); exact c d2; exact c ((head_drop t w 18 (by decide)).2 d3)), tail_drop L lw]
    refine .inr ⟨fun c => by have := congrArg UInt64.toNat c; rw [ew] at this; simp at this, m, y, rfl, hyy.symm, b1, b2, d1, by omega, rfl⟩
  · have n1 : ¬ ((if (bget t m == 14) = true then if ((if slice t y.toNat w.toNat = WITH then (1 : UInt64) else 0) == 1) = true then bget t w else 0 else 0) == 18) = true := by
      intro c; apply k
      by_cases d1 : bget t m = 14
      · by_cases d2 : slice t y.toNat w.toNat = WITH
        · rw [ite_eq_left (bT d1), ite_eq_left d2, ite_eq_left (by rfl)] at c; exact ⟨d1, d2, by simpa using c⟩
        · rw [ite_eq_left (bT d1), ite_eq_right d2, ite_eq_right (by decide)] at c; exact absurd c (by decide)
      · rw [ite_eq_right (bN d1)] at c; exact absurd c (by decide)
    rw [ite_eq_right n1, ite_eq_left]
    · exact .inl ⟨rfl, rfl⟩
    · apply Classical.byContradiction; intro c
      simp only [not_or, Decidable.not_not] at c
      exact k ⟨by simpa using c.1, c.2.1, (head_drop t w 18 (by decide)).1 c.2.2⟩

theorem beq0 {x : UInt64} : (x == 0) = true ↔ x = 0 := beq_iff_eq

/-- `t305` on the def with the name [a, r), up to `e` -/
theorem t305_sound (L : t.length < 16777216) {s : Buf} {ds : Defs} (hs : RepD t s ds) {a r e : UInt64} (har : a.toNat ≤ r.toNat) (hsl : s.length + 2 ≤ r.toNat) (hre : r.toNat ≤ e.toNat) (he : e.toNat ≤ t.length)
    {o : Buf} (h : (t305 t a r e s o).1 ≠ 0) :
    ((t305 t a r e s o).1 = 1 ∧ (t305 t a r e s o).2 = (s, o) ∧ form ds (slice t a.toNat r.toNat) (t.drop r.toNat) (t.length - e.toNat) = some none) ∨
    ((t305 t a r e s o).1 = 2 ∧ r.toNat < e.toNat ∧ ∃ w j, form ds (slice t a.toNat r.toNat) (t.drop r.toNat) (t.length - e.toNat) = some (some (w, j)) ∧
      (t305 t a r e s o).2.2 = o ++ w ∧ RepD t (t305 t a r e s o).2.1 (ds ++ [(slice t a.toNat r.toNat, j)]) ∧ (t305 t a r e s o).2.1.length = s.length + 3) := by
  unfold t305 at h ⊢
  unfold form
  dsimp only at h ⊢
  have r0 : r ≠ 0 := by rintro rfl; simp at hsl
  by_cases g0 : t140 16777216 t r 9 0 = 0
  · rw [g0] at h; exact (h rfl).elim
  by_cases c0 : t140 16777216 t r 8 0 = 0
  · rw [c0, ite_eq_right (bN g0)] at h; exact (h rfl).elim
  obtain ⟨g1, g2, g3⟩ := up L 9 (by decide) (by decide) ((t.drop r.toNat).length + 1) (i := r) (by omega) (by simp) g0
  obtain ⟨c1, c2, c3⟩ := up L 8 (by decide) (by decide) ((t.drop r.toNat).length + 1) (i := r) (by omega) (by simp) c0
  rw [g3, Option.bind_some, c3, Option.bind_some]
  generalize t140 16777216 t r 9 0 = g at *
  generalize t140 16777216 t r 8 0 = c at *
  dsimp only
  rw [ite_eq_right (bN c0), ite_eq_right (bN g0)] at h ⊢
  -- the first `|`
  have B : (if (bget t c == 8) = true then t140 16777216 t (c + 1) 18 0 else bsize t) = 0 ∨
      ∃ b : UInt64, (if (bget t c == 8) = true then t140 16777216 t (c + 1) 18 0 else bsize t) = b ∧ b ≠ 0 ∧ b.toNat ≤ t.length ∧ (bget t b = 18 → bget t c = 8 ∧ c.toNat < b.toNat) ∧
        (if (t.drop c.toNat).head? = some 8 then (upto 18 ((t.drop r.toNat).length + 1) (t.drop c.toNat).tail 0).map (·.2) else some []) = some (t.drop b.toNat) := by
    by_cases k : bget t c = 8
    · have lc := lt_of_hd (by decide) k
      have ec := add1 (p := c) (by omega)
      rw [ite_eq_left (bT k), ite_eq_left ((head_drop t c 8 (by decide)).2 k), tail_drop L lc]
      by_cases b0 : t140 16777216 t (c + 1) 18 0 = 0
      · exact .inl b0
      obtain ⟨b1, b2, b3⟩ := up L 18 (by decide) (by decide) ((t.drop r.toNat).length + 1) (i := c + 1) (by omega) (by simp; omega) b0
      exact .inr ⟨_, rfl, b0, b2, fun _ => ⟨k, by omega⟩, by rw [b3]; rfl⟩
    · rw [ite_eq_right (bN k), ite_eq_right (fun e => k ((head_drop t c 8 (by decide)).1 e))]
      have bz := bsize_toNat L
      refine .inr ⟨_, rfl, ?_, by omega, ?_, by rw [bz, List.drop_length]⟩
      · intro e; rw [e] at bz; simp at bz; omega
      · intro e; rw [bget_end (by omega)] at e; exact absurd e (by decide)
  rcases B with B | ⟨b, B, b0, b1, b2, b3⟩
  · rw [B] at h; exact (h rfl).elim
  rw [B] at h ⊢
  rw [ite_eq_right (bN b0)] at h ⊢
  rw [b3, Option.bind_some]
  have Q : ((if g < b then 0 else if b < e then bget t b else 0) == 18) = true ↔ ((t.drop b.toNat).head? = some 18 ∧ (t.drop g.toNat).length ≤ (t.drop b.toNat).length ∧ t.length - e.toNat < (t.drop b.toNat).length) := by
    rw [head_drop t b 18 (by decide), List.length_drop, List.length_drop]
    by_cases gb : g < b
    · have := UInt64.lt_iff_toNat_lt.1 gb
      rw [ite_eq_left gb]; exact iff_of_false (by decide) (fun c => by omega)
    have := (not_congr UInt64.lt_iff_toNat_lt).1 gb
    rw [ite_eq_right gb]
    by_cases be : b < e
    · have := UInt64.lt_iff_toNat_lt.1 be
      rw [ite_eq_left be, beq_iff_eq]; exact ⟨fun c => ⟨c, by omega, by omega⟩, fun c => c.1⟩
    · have := (not_congr UInt64.lt_iff_toNat_lt).1 be
      rw [ite_eq_right be]; exact iff_of_false (by decide) (fun c => by omega)
  by_cases q : ((t.drop b.toNat).head? = some 18 ∧ (t.drop g.toNat).length ≤ (t.drop b.toNat).length ∧ t.length - e.toNat < (t.drop b.toNat).length)
  · rw [ite_eq_left (Q.2 q)] at h ⊢; rw [ite_eq_left q]
    have hb := (head_drop t b 18 (by decide)).1 q.1
    have lb := lt_of_hd (by decide) hb
    have eb := add1 (p := b) (by omega)
    have q3 := q.2.2
    rw [List.length_drop] at q3
    obtain ⟨hc, hcb⟩ := b2 hb
    rw [tail_drop L lb]
    obtain ⟨p1, p2, p3, p4⟩ := t290_eq L 16777216 ((t.drop r.toNat).length + 1) (b + 1) 0 (by omega) (by omega) (by simp; omega) (by simp; omega)
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at p1
    rw [← p1, p2]
    have pl : (pre ((t.drop r.toNat).length + 1) (t.drop (b + 1).toNat)).1 ≤ t.length := Nat.le_trans (pre_le _ _) (by simp)
    rw [← p1] at pl
    generalize t290 16777216 t (b + 1) 0 = P at *
    obtain ⟨j, p⟩ := P
    dsimp only at *
    have lp := t306_eq L (i := p) p4
    by_cases k : t306 t p = 1
    · rw [ite_eq_left (bT k)] at h ⊢
      rw [← lp, ite_eq_left (bT k)]
      by_cases z : (bsize (t302 t a r e c b j s o).2 == 0) = true
      · rw [ite_eq_left z] at h; exact (h rfl).elim
      rw [ite_eq_right z]
      obtain ⟨w, i, d1, d2, d3, d4⟩ := t302_sound L hs (by omega) har (by omega) c1 hc hb he (by omega) (bs0 z)
      exact .inr ⟨rfl, by omega, w, i, by rw [d1]; rfl, d2, d3, d4⟩
    · rw [ite_eq_right (bN k)] at h ⊢
      rw [← lp, ite_eq_right (bN k)]
      exact .inl ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right (fun c => q (Q.1 c))] at h ⊢; rw [ite_eq_right q]
    have G : ((if g < e then t304 t g else 0) = 0 ∧ (if (t.drop g.toNat).length ≤ t.length - e.toNat then none else scr (t.drop g.toNat)) = none) ∨
        (g.toNat < e.toNat ∧ (if g < e then t304 t g else 0) = t304 t g ∧ (if (t.drop g.toNat).length ≤ t.length - e.toNat then none else scr (t.drop g.toNat)) = scr (t.drop g.toNat)) := by
      rw [List.length_drop]
      by_cases ge : g < e
      · have := UInt64.lt_iff_toNat_lt.1 ge
        rw [ite_eq_left ge, ite_eq_right (by omega)]; exact .inr ⟨this, rfl, rfl⟩
      · have := (not_congr UInt64.lt_iff_toNat_lt).1 ge
        rw [ite_eq_right ge, ite_eq_left (by omega)]; exact .inl ⟨rfl, rfl⟩
    rcases G with ⟨G1, G2⟩ | ⟨ge, G1, G2⟩
    · rw [G1] at h ⊢; rw [G2]; exact .inl ⟨rfl, rfl, rfl⟩
    rw [G1] at h ⊢; rw [G2]
    rcases t304_eq L g with ⟨p0, p1⟩ | ⟨p0, x, y, e1, e2, x1, y1, x14, p1, p2⟩
    · rw [p0] at h ⊢; rw [p1]; exact .inl ⟨rfl, rfl, rfl⟩
    rw [p2]
    rw [ite_eq_right (bN p0)] at h ⊢
    rw [← e1, ← e2] at h ⊢
    generalize t304 t g = p at *
    dsimp only
    have lp := t306_eq L (i := p) p1
    by_cases k : t306 t p = 1
    · rw [ite_eq_left (bT k)] at h ⊢
      rw [← lp, ite_eq_left (bT k)]
      by_cases z : (bsize (t303 t a r e g x y p s o).2 == 0) = true
      · rw [ite_eq_left z] at h; exact (h rfl).elim
      rw [ite_eq_right z]
      obtain ⟨w, i, d1, d2, d3, d4⟩ := t303_sound L hs (by omega) har (by omega) g1 (by omega) x1 y1 e2 x14 p1 he (bs0 z)
      exact .inr ⟨rfl, by omega, w, i, by rw [d1]; rfl, d2, d3, d4⟩
    · rw [ite_eq_right (bN k)] at h ⊢
      rw [← lp, ite_eq_right (bN k)]
      exact .inl ⟨rfl, rfl, rfl⟩

end LstSpec

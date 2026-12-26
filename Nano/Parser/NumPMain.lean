/- Nano/Parser/NumPMain: the main machine `u40`: invariant, the tasks that do not read the tree, the statements of the walk.
(one file for the former NumP5 … NumP7; each part keeps its header, marked [name].) -/
import Nano.Parser.NumPBase
import Nano.Parser.NumPLw

/- [NumP5] the main machine `u40`: its invariant and the tasks that do not read the tree (CLOSE, POPM, BINDM,
COLSEQ, COLAT). -/
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

def encGr (g : NumSpec.G) : List UInt64 := [u g.vs.length, u g.d, w2 g.ar] ++ g.vs.map u
def encG (gs : List NumSpec.G) : List UInt64 := gs.flatMap encGr

theorem encG_app (a b : List NumSpec.G) : encG (a ++ b) = encG a ++ encG b := by simp [encG]

/-- the body of `u40` after the checks -/
def M40 (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb k a a2 : UInt64)
    (y y1 y2 : Buf) : Buf × (UInt64 × (UInt64 × (Buf × (Buf × (Buf × (Buf × (Buf × Buf))))))) :=
  let u := tt - 1;
  if k == 4 then
    (let (g1, ok) := u47 N (bpush (bpush (bpush g (st - gb - 1)) a) (bget s gb)) s (gb + 1) st;
     if ok == 1 then u40 n x d b bt t u c g1 s gb a2 y y1 y2 else (g1, (c, (0, (b, (t, (s, (y, (y1, y2)))))))))
  else if k == 5 then u40 n x d b a t u c g s st gb y y1 y2
  else if k == 6 then
    (let (b1, z) := u31 x d b bt y y1 a2;
     let (v, z1) := z;
     let (vt, z2) := z1;
     let (_, z3) := z2;
     let (ok, y3) := z3;
     if ok == 1 then
       (let (b2, z4) := u26 b1 bt v 0 vt a;
        let (bt1, ok1) := z4;
        if ok1 == 1 then u40 n x d b2 bt1 t u c g s st gb v y3 y2 else (g, (c, (0, (b2, (t, (s, (v, (y3, y2)))))))))
     else (g, (c, (0, (b1, (t, (s, (v, (y3, y2)))))))))
  else if k == 7 then
    (if a == 0 then u40 n x d b bt t u c g s st gb y y1 y2
     else u40 n x d b bt (u27 (bset t (3 * tt - 2) (a - 1)) tt 0 1 0) (tt + 1) c g s st gb y y1 y2)
  else if k == 8 then u40 n x d b bt (u27 t u 0 1 0) tt a g s st gb y y1 y2
  else
    (let (b1, z) := u49 x d b bt t u c s st gb k a a2 y y1 y2;
     let (bt1, z1) := z;
     let (t1, z2) := z1;
     let (tt1, z3) := z2;
     let (c1, z4) := z3;
     let (s1, z5) := z4;
     let (st1, z6) := z5;
     let (gb1, z7) := z6;
     let (ok, z8) := z7;
     let (y3, z9) := z8;
     let (y4, y5) := z9;
     if ok == 1 then u40 n x d b1 bt1 t1 tt1 c1 g s1 st1 gb1 y3 y4 y5 else (g, (c1, (0, (b1, (t1, (s1, (y3, (y4, y5)))))))))

abbrev MO := Buf × (UInt64 × (UInt64 × (Buf × (Buf × (Buf × (Buf × (Buf × Buf)))))))

theorem u40_unf (n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb : UInt64)
    (y y1 y2 : Buf) :
    u40 (n + 1) x d b bt t tt c g s st gb y y1 y2 =
      if tt == 0 then (g, (c, (1, (b, (t, (s, (y, (y1, y2))))))))
      else if u36 b t g s == 0 then (g, (c, (0, (b, (t, (s, (y, (y1, y2))))))))
      else M40 16777216 n x d b bt t tt c g s st gb (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) y y1 y2 := by
  rw [u40]; unfold u81 M40
  by_cases h0 : (tt == 0) = true
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : (u36 b t g s == 0) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  dsimp (config := {iota := false, proj := false, etaStruct := .none, beta := false, eta := false}) only
  by_cases h4 : (bget t (3 * tt - 3) == 4) = true
  · rw [ite_eq_left h4, ite_eq_left h4]
    generalize u47 16777216 _ s (gb + 1) st = R
    obtain ⟨g1, ok⟩ := R
    dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only
    by_cases h : (ok == 1) = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : (bget t (3 * tt - 3) == 5) = true
  · rw [ite_eq_left h5, ite_eq_left h5]; rfl
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : (bget t (3 * tt - 3) == 6) = true
  · rw [ite_eq_left h6, ite_eq_left h6]
    generalize u31 x d b bt y y1 (bget t (3 * tt - 1)) = R
    obtain ⟨b1, v, vt, e, ok, y3⟩ := R
    dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only
    by_cases h : (ok == 1) = true
    · rw [ite_eq_left h, ite_eq_left h]
      generalize u26 b1 bt v 0 vt (bget t (3 * tt - 2)) = R
      obtain ⟨b2, bt1, ok1⟩ := R
      dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only
      by_cases h' : (ok1 == 1) = true
      · rw [ite_eq_left h', ite_eq_left h']; rfl
      · rw [ite_eq_right h', ite_eq_right h']; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h7 : (bget t (3 * tt - 3) == 7) = true
  · rw [ite_eq_left h7, ite_eq_left h7]
    by_cases h : (bget t (3 * tt - 2) == 0) = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : (bget t (3 * tt - 3) == 8) = true
  · rw [ite_eq_left h8, ite_eq_left h8]; rfl
  rw [ite_eq_right h8, ite_eq_right h8]
  generalize u49 x d b bt t (tt - 1) c s st gb _ _ _ y y1 y2 = R
  obtain ⟨b1, bt1, t1, tt1, c1, s1, st1, gb1, ok, y3, y4, y5⟩ := R
  dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only
  by_cases h : (ok == 1) = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem u40_zero (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb : UInt64) (y y1 y2 : Buf) :
    u40 0 x d b bt t tt c g s st gb y y1 y2 = (g, (c, (0, (b, (t, (s, (y, (y1, y2)))))))) := rfl

theorem u40_eq (n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb : UInt64)
    (y y1 y2 : Buf) (h0 : (tt == 0) = false) (h1 : (u36 b t g s == 0) = false) :
    u40 (n + 1) x d b bt t tt c g s st gb y y1 y2 =
      M40 16777216 n x d b bt t tt c g s st gb (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) y y1 y2 := by
  rw [u40_unf, h0, h1]; rfl

def QM (Q : MO → Prop) : Prop := ∀ r : MO, r.2.2.1 ≠ 1 → Q r

/-- the scratch buffers' sizes -/
abbrev SC (y y1 y2 : Buf) : Prop := y.length < 2 ^ 62 ∧ y1.length < 2 ^ 62 ∧ y2.length < 2 ^ 62

def GM (x d : Buf) (Q : MO → Prop) (b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb : UInt64) : Prop :=
  ∀ y y1 y2, SC y y1 y2 → ∀ n, Q (u40 n x d b bt t tt c g s st gb y y1 y2)

/-- the main machine's invariant: chain, tasks and slot stack are prefixes; the groups buffer is exact -/
structure MI (b : Buf) (bs : List (Nat × List Bool)) (t : Buf) (ts : List T3) (g s : Buf) (S : List UInt64) : Prop where
  pb : encB bs <+: b
  lb : b.length < 2 ^ 44
  sb : ∀ r ∈ bs, r.1 < 2 ^ 32
  pt : encT ts <+: t
  lt : t.length < 2 ^ 42
  lg : g.length < 2 ^ 42
  ps : S <+: s
  ls : s.length < 2 ^ 42

theorem MI.lts {b bs t ts g s S} (h : MI b bs t ts g s S) : ts.length < 2 ^ 41 := by
  have := h.pt.length_le; have := h.lt; rw [encT_len] at *; omega
theorem MI.lS {b bs t ts g s S} (h : MI b bs t ts g s S) : S.length < 2 ^ 42 := by
  have := h.ps.length_le; have := h.ls; omega
theorem MI.pop {b bs t ts g s S r} (h : MI b bs t (ts ++ [r]) g s S) : MI b bs t ts g s S :=
  ⟨h.pb, h.lb, h.sb, (by rw [encT_snoc]; exact List.prefix_append _ _ : encT ts <+: encT (ts ++ [r])).trans h.pt,
    h.lt, h.lg, h.ps, h.ls⟩

theorem u36_eq {b t g s : Buf} (hb : b.length < 2 ^ 44) (ht : t.length < 2 ^ 42) (hg : g.length < 2 ^ 42)
    (hs : s.length < 2 ^ 42) :
    (u36 b t g s == 0) = !(decide (b.length < 2 ^ 40) && decide (t.length < 2 ^ 40) && decide (g.length < 2 ^ 40) &&
      decide (s.length < 2 ^ 40)) := by
  unfold u36
  have e : (1099511627776 : UInt64) = u (2 ^ 40) := rfl
  simp only [bsize_u, e, u_lt' (show b.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega),
    u_lt' (show t.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega),
    u_lt' (show g.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega),
    u_lt' (show s.length < 2 ^ 64 by omega) (show 2 ^ 40 < 2 ^ 64 by omega)]
  by_cases h1 : b.length < 2 ^ 40 <;> by_cases h2 : t.length < 2 ^ 40 <;> by_cases h3 : g.length < 2 ^ 40 <;>
    by_cases h4 : s.length < 2 ^ 40 <;> simp [h1, h2, h3, h4]

/-- sizes below 2^40 at a loop head -/
def SZ (b t g s : Buf) : Prop := b.length < 2 ^ 40 ∧ t.length < 2 ^ 40 ∧ g.length < 2 ^ 40 ∧ s.length < 2 ^ 40

theorem gm_top {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b : Buf} {bs : List (Nat × List Bool)} {t : Buf} {ts : List T3}
    {g s : Buf} {S : List UInt64} {k a a2 c gb : UInt64}
    (hI : MI b bs t (ts ++ [(k, a, a2)]) g s S)
    (H : SZ b t g s → ∀ y y1 y2, SC y y1 y2 → ∀ n,
      Q (M40 16777216 n x d b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb k a a2 y y1 y2)) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  intro y y1 y2 hsc n
  have htl := hI.pt.length_le
  simp only [encT_len, List.length_append, List.length_singleton] at htl
  have lt := hI.lt
  cases n with
  | zero => exact hQ _ (by rw [u40_zero]; exact (show u 0 ≠ 1 by decide))
  | succ n =>
    have h0 : (u (ts.length + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
    have h36 := u36_eq hI.lb hI.lt hI.lg hI.ls
    by_cases hs : SZ b t g s
    · have h1 : (u36 b t g s == 0) = false := by rw [h36]; simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
      rw [u40_eq n x d b _ t _ c g s _ gb y y1 y2 h0 h1]
      obtain ⟨r1, r2, r3⟩ := top_rd hI.pt (by omega)
      rw [r1, r2, r3]; exact H hs y y1 y2 hsc n
    · have h1 : (u36 b t g s == 0) = true := by
        rw [h36]; unfold SZ at hs
        by_cases h1 : b.length < 2 ^ 40 <;> by_cases h2 : t.length < 2 ^ 40 <;> by_cases h3 : g.length < 2 ^ 40 <;> simp_all
      apply hQ; rw [u40_unf, h0, h1]; exact (show u 0 ≠ 1 by decide)

/- [NumP6] the main machine's tasks that do not read the tree: CLOSE, POPM, BINDM, COLSEQ, COLAT. -/
theorem M40_4 (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    M40 N n x d b bt t tt c g s st gb 4 a a2 y y1 y2 =
      if (u47 N (bpush (bpush (bpush g (st - gb - 1)) a) (bget s gb)) s (gb + 1) st).2 == 1 then
        u40 n x d b bt t (tt - 1) c (u47 N (bpush (bpush (bpush g (st - gb - 1)) a) (bget s gb)) s (gb + 1) st).1 s gb a2 y y1 y2
      else (((u47 N (bpush (bpush (bpush g (st - gb - 1)) a) (bget s gb)) s (gb + 1) st).1), (c, (0, (b, (t, (s, (y, (y1, y2)))))))) := by
  unfold M40; rw [ite_eq_left (keq (show ((4 : UInt64) == 4) = true from rfl))]
theorem M40_5 (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    M40 N n x d b bt t tt c g s st gb 5 a a2 y y1 y2 = u40 n x d b a t (tt - 1) c g s st gb y y1 y2 := by
  unfold M40; rw [ite_eq_right (kne (show ((5 : UInt64) == 4) = false from rfl)), ite_eq_left (keq (show ((5 : UInt64) == 5) = true from rfl))]
theorem M40_6 (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf)
    (R : LO) (hR : u31 x d b bt y y1 a2 = R) (R2 : Buf × (UInt64 × UInt64)) (hR2 : u26 R.1 bt R.2.1 0 R.2.2.1 a = R2) :
    M40 N n x d b bt t tt c g s st gb 6 a a2 y y1 y2 =
      if R.2.2.2.2.1 == 1 then
        (if R2.2.2 == 1 then u40 n x d R2.1 R2.2.1 t (tt - 1) c g s st gb R.2.1 R.2.2.2.2.2 y2
         else (g, (c, (0, (R2.1, (t, (s, (R.2.1, (R.2.2.2.2.2, y2)))))))))
      else (g, (c, (0, (R.1, (t, (s, (R.2.1, (R.2.2.2.2.2, y2)))))))) := by
  unfold M40
  rw [ite_eq_right (kne (show ((6 : UInt64) == 4) = false from rfl)), ite_eq_right (kne (show ((6 : UInt64) == 5) = false from rfl)),
    ite_eq_left (keq (show ((6 : UInt64) == 6) = true from rfl)), hR]
  clear hR
  obtain ⟨b1, v, vt, e, ok, w1⟩ := R
  replace hR2 : u26 b1 bt v 0 vt a = R2 := hR2
  show (if ok == 1 then (if (u26 b1 bt v 0 vt a).2.2 == 1 then u40 n x d (u26 b1 bt v 0 vt a).1 (u26 b1 bt v 0 vt a).2.1 t
    (tt - 1) c g s st gb v w1 y2 else (g, (c, (0, (((u26 b1 bt v 0 vt a).1), (t, (s, (v, (w1, y2))))))))) else
    (g, (c, (0, (b1, (t, (s, (v, (w1, y2))))))))) = _
  rw [hR2]
theorem M40_7 (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    M40 N n x d b bt t tt c g s st gb 7 a a2 y y1 y2 = (if a == 0 then u40 n x d b bt t (tt - 1) c g s st gb y y1 y2
     else u40 n x d b bt (u27 (bset t (3 * tt - 2) (a - 1)) tt 0 1 0) (tt + 1) c g s st gb y y1 y2) := by
  unfold M40; rw [ite_eq_right (kne (show ((7 : UInt64) == 4) = false from rfl)), ite_eq_right (kne (show ((7 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((7 : UInt64) == 6) = false from rfl)), ite_eq_left (keq (show ((7 : UInt64) == 7) = true from rfl))]
theorem M40_8 (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    M40 N n x d b bt t tt c g s st gb 8 a a2 y y1 y2 = u40 n x d b bt (u27 t (tt - 1) 0 1 0) tt a g s st gb y y1 y2 := by
  unfold M40; rw [ite_eq_right (kne (show ((8 : UInt64) == 4) = false from rfl)), ite_eq_right (kne (show ((8 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((8 : UInt64) == 6) = false from rfl)), ite_eq_right (kne (show ((8 : UInt64) == 7) = false from rfl)), ite_eq_left (keq (show ((8 : UInt64) == 8) = true from rfl))]
abbrev R12 := Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × (Buf × (Buf × Buf))))))))))
/-- the tasks that read the tree: k ∈ {0, 1, 2, 3, 9} -/
theorem M40_r (N n : Nat) (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (g s : Buf) (st gb k a a2 : UInt64)
    (y y1 y2 : Buf)
    (h4 : (k == 4) = false) (h5 : (k == 5) = false) (h6 : (k == 6) = false) (h7 : (k == 7) = false)
    (h8 : (k == 8) = false) (R : R12) (hR : u49 x d b bt t (tt - 1) c s st gb k a a2 y y1 y2 = R) :
    M40 N n x d b bt t tt c g s st gb k a a2 y y1 y2 =
      if R.2.2.2.2.2.2.2.2.1 == 1 then u40 n x d R.1 R.2.1 R.2.2.1 R.2.2.2.1 R.2.2.2.2.1 g R.2.2.2.2.2.1 R.2.2.2.2.2.2.1
        R.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.2.2.2.2
      else (g, (R.2.2.2.2.1, (0, (R.1, (R.2.2.1, (R.2.2.2.2.2.1, (R.2.2.2.2.2.2.2.2.2.1, (R.2.2.2.2.2.2.2.2.2.2.1, R.2.2.2.2.2.2.2.2.2.2.2)))))))) := by
  unfold M40
  rw [ite_eq_right (by simp [h4]), ite_eq_right (by simp [h5]), ite_eq_right (by simp [h6]), ite_eq_right (by simp [h7]), ite_eq_right (by simp [h8]), hR]

theorem u47_ok : ∀ (n : Nat) (L W g s : Buf), W ++ L <+: s → s.length < 2 ^ 62 →
    (u47 n g s (u W.length) (u (W.length + L.length))).2 = 1 → (u47 n g s (u W.length) (u (W.length + L.length))).1 = g ++ L
  | 0, _, _, _, _, _, _, h => by simp [u47] at h
  | n + 1, [], W, g, s, hv, _, _ => by
    have := hv.length_le
    have : (u W.length < u (W.length + 0)) = False := by rw [u_lt' (by simp at *; omega) (by simp at *; omega)]; simp
    simp [u47]
  | n + 1, w :: L, W, g, s, hv, hl, h => by
    have hl2 := hv.length_le; simp at hl2
    have c1 : (u W.length < u (W.length + (w :: L).length)) = True := by
      rw [u_lt' (by omega) (by simp; omega)]; simp
    have r1 : bget s (u W.length) = w := by
      rw [bget_pre hv (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD]
    have e2 : u W.length + 1 = u (W ++ [w]).length := by simp [u1, u_add]
    have e3 : u (W.length + (w :: L).length) = u ((W ++ [w]).length + L.length) := by
      simp only [List.length_cons, List.length_append, List.length_nil]; congr 1; omega
    simp only [u47] at h ⊢
    simp only [c1, ite_true] at h ⊢
    rw [r1, e2, e3] at h ⊢
    rw [u47_ok n L (W ++ [w]) _ s (by simpa using hv) hl h]; simp [bpush]

/-- POPM: back to an outer chain -/
theorem m_popm {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs bs0 t ts g s S a2 c gb}
    (h0 : bs0 <+: bs) (hI : MI b bs t (ts ++ [(5, u (encB bs0).length, a2)]) g s S)
    (hP : MI b bs0 t ts g s S → GM x d Q b (u (encB bs0).length) t (u ts.length) c g s (u S.length) gb) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply gm_top hQ hI
  intro _ y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  rw [M40_5, upred _ (by omega)]
  exact hP ⟨(encB_prefix h0).trans hI.pb, hI.lb, fun r hr => hI.sb r (h0.subset hr), hI.pop.pt, hI.lt, hI.lg, hI.ps, hI.ls⟩ y y1 y2 hsc n

/-- COLAT pos: COL 1 at pos -/
theorem m_colat {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s S a2 c gb} {pos : Nat}
    (hI : MI b bs t (ts ++ [(8, u pos, a2)]) g s S)
    (hP : ∀ t', MI b bs t' (ts ++ [(0, 1, 0)]) g s S →
      GM x d Q b (u (encB bs).length) t' (u (ts.length + 1)) (u pos) g s (u S.length) gb) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply gm_top hQ hI
  intro hsz y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  rw [M40_8, upred _ (by omega)]
  have hp := u27_ok hI.pop.pt (by have := hsz.2.1; omega) (by omega) 0 1 0
  have hl : (u27 t (u ts.length) 0 1 0).length < 2 ^ 42 := by
    have := hp.2; have := hsz.2.1; have := hI.pop.pt.length_le; rw [encT_len] at *; omega
  exact hP _ ⟨hI.pb, hI.lb, hI.sb, hp.1, hl, hI.lg, hI.ps, hI.ls⟩ y y1 y2 hsc n

/-- COLSEQ: none left -/
theorem m_colseq0 {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s S a2 c gb}
    (hI : MI b bs t (ts ++ [(7, u 0, a2)]) g s S)
    (hP : MI b bs t ts g s S → GM x d Q b (u (encB bs).length) t (u ts.length) c g s (u S.length) gb) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply gm_top hQ hI
  intro _ y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  rw [M40_7, ite_eq_left (keq (show (u 0 == 0) = true from rfl)), upred _ (by omega)]
  exact hP hI.pop y y1 y2 hsc n

/-- COLSEQ m+1: COL 1 on the next node, then COLSEQ m -/
theorem m_colseq1 {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s S a2 c gb} {m : Nat} (hm : m < 2 ^ 32)
    (hI : MI b bs t (ts ++ [(7, u (m + 1), a2)]) g s S)
    (hP : ∀ t', MI b bs t' (ts ++ [(7, u m, a2), (0, 1, 0)]) g s S →
      GM x d Q b (u (encB bs).length) t' (u (ts.length + 2)) c g s (u S.length) gb) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply gm_top hQ hI
  intro hsz y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  have hm0 : (u (m + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
  rw [M40_7, ite_eq_right (kne hm0)]
  obtain ⟨q1, q2⟩ := bset_top hI.pt (by have := hI.lt; omega) (u (m + 1) - 1)
  rw [upred _ (by omega)] at q1 q2 ⊢
  have hp := u27_ok (ts := ts ++ [(7, u m, a2)]) q1 (by have := hsz.2.1; omega) (by simp; omega) 0 1 0
  simp only [List.length_append, List.length_singleton] at hp
  rw [show u (ts.length + 1) + 1 = u (ts.length + 2) by rw [u1, u_add]]
  refine hP _ ⟨hI.pb, hI.lb, hI.sb, by simpa using hp.1, ?_, hI.lg, hI.ps, hI.ls⟩ y y1 y2 hsc n
  have h2 := hp.2; rw [q2] at h2; have h3 := hI.pt.length_le; simp [encT_len] at h3; have := hsz.2.1; omega

/-- CLOSE d gbp: the innermost open group becomes a group record -/
theorem m_close {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s c} {S0 : List UInt64} {ar : Bool} {SL : List Nat}
    {dd : Nat} {gbp : UInt64} (hdd : dd < 2 ^ 32)
    (hI : MI b bs t (ts ++ [(4, u dd, gbp)]) g s (S0 ++ w2 ar :: SL.map u))
    (hP : MI b bs t ts (g ++ encGr ⟨SL, dd, ar⟩) s S0 →
      GM x d Q b (u (encB bs).length) t (u ts.length) c (g ++ encGr ⟨SL, dd, ar⟩) s (u S0.length) gbp) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u (S0 ++ w2 ar :: SL.map u).length) (u S0.length) := by
  apply gm_top hQ hI
  intro hsz y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  have hSl := hI.ps.length_le; simp at hSl
  have hsl := hI.ls
  rw [M40_4]
  have e1 : u (S0 ++ w2 ar :: SL.map u).length - u S0.length - 1 = u SL.length := by
    simp only [List.length_append, List.length_cons, List.length_map]
    rw [u_sub (by omega) (by omega), u1, u_sub (by omega) (by omega)]; congr 1; omega
  have e2 : bget s (u S0.length) = w2 ar := by
    rw [bget_pre hI.ps (by simp) (by omega)]; simp [List.getD_eq_getElem?_getD]
  have e3 : u S0.length + 1 = u (S0 ++ [w2 ar]).length := by simp [u1, u_add]
  have e4 : u (S0 ++ w2 ar :: SL.map u).length = u ((S0 ++ [w2 ar]).length + (SL.map u).length) := by
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]; congr 1; omega
  rw [e1, e2, e3, e4]
  have hc := u47_ok 16777216 (SL.map u) (S0 ++ [w2 ar]) (bpush (bpush (bpush g (u SL.length)) (u dd)) (w2 ar)) s
    (by simpa using hI.ps) (by omega)
  generalize u47 16777216 _ s _ _ = R at hc ⊢
  obtain ⟨g1, ok⟩ := R
  by_cases hok : ok = 1
  · subst hok
    have hg := hc rfl
    simp only at hg
    rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))]
    have hge : g1 = g ++ encGr ⟨SL, dd, ar⟩ := by rw [hg]; simp [bpush, encGr]
    rw [hge, upred _ (by omega)]
    have hgl : (g ++ encGr ⟨SL, dd, ar⟩).length < 2 ^ 42 := by
      have := hsz.2.2.1; have := hsz.2.2.2; simp [encGr]; omega
    exact hP ⟨hI.pb, hI.lb, hI.sb, hI.pop.pt, hI.lt, hgl, (List.prefix_append _ _).trans hI.ps, hI.ls⟩ y y1 y2 hsc n
  · rw [ite_eq_right (by simpa using hok)]; exact hQ _ (show u 0 ≠ 1 by decide)

/-- BINDM slot pos: bind the slot to lw of the value at pos -/
theorem m_bindm {x d : Buf} {np : Nat} {ws : List Nat} (hC : LC x d ws) {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s S c gb}
    {f : Nat} {v : Nd} {rest : Buf} {pv sl : Nat} (hsl : sl < 2 ^ 32) (hf : v.ser.length ≤ f) (hnb : NB np v)
    (hx : x.drop pv = v.ser ++ rest) (hpv : 0 < pv)
    (hI : MI b bs t (ts ++ [(6, u sl, u pv)]) g s S)
    (hP : ∀ b', MI b' (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)]) t ts g s S →
      GM x d Q b' (u (encB (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)])).length) t (u ts.length) c g s (u S.length) gb) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply gm_top hQ hI
  intro hsz y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  have hR := u31_ok hC hf hnb hx hpv hI.pb (by have := hsz.1; omega) hI.sb hsc.1 hsc.2.1
  generalize hRe : u31 x d b (u (encB bs).length) y y1 (u pv) = R at hR
  obtain ⟨b1, vv, vt, e, ok, w1⟩ := R
  by_cases hok : ok = 1
  · subst hok
    obtain ⟨p1, p2, p3, p3', p4, -, p5⟩ := hR rfl
    simp only at p1 p2 p3 p3' p4 p5
    subst p4
    have hL := p3.length_le
    have hb1 := p1.length_le
    have hR2 := u26_ok (W := []) (L := (NumSpec.lw f ws (envOf bs) v).map w2) (by simpa using p3) p1 (by omega)
      (by simp only [List.length_map] at hL ⊢; omega) (by simp only [List.length_map, List.length_nil] at hL ⊢; omega) (u sl)
    simp only [List.length_nil, Nat.zero_add] at hR2
    generalize hR2e : u26 b1 (u (encB bs).length) vv (u 0) (u (List.map w2 (NumSpec.lw f ws (envOf bs) v)).length) (u sl) = R2 at hR2
    obtain ⟨b2, bt2, ok2⟩ := R2
    rw [M40_6 16777216 n x d b _ t _ c g s _ gb _ _ y y1 y2 _ hRe _ (show u26 b1 (u (encB bs).length) vv 0
      (u (List.map w2 (NumSpec.lw f ws (envOf bs) v)).length) (u sl) = (b2, bt2, ok2) from hR2e)]
    rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))]
    by_cases hok2 : ok2 = 1
    · subst hok2
      obtain ⟨q1, q2, q3⟩ := hR2 rfl
      simp only at q1 q2 q3
      have hbs := hI.pb.length_le
      have hb := hsz.1
      simp only [List.length_map] at q3 hL
      rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl)), upred _ (by omega)]
      have e2 : bt2 = u (encB (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)])).length := by
        rw [q2, encB_snoc, List.length_append, encR_len]; simp only [List.length_map]; exact congrArg u (by omega)
      rw [e2]
      refine hP _ ⟨?_, by simp only; omega, ?_, hI.pop.pt, hI.lt, hI.lg, hI.ps, hI.ls⟩ vv w1 y2 ⟨by omega, by omega, hsc.2.2⟩ n
      · rw [encB_snoc]; simpa [encR] using q1
      · intro r hr; rcases List.mem_append.1 hr with hr | hr
        · exact hI.sb r hr
        · simp at hr; subst hr; exact hsl
    · rw [ite_eq_right (by simpa using hok2)]; exact hQ _ (show u 0 ≠ 1 by decide)
  · rw [M40_6 16777216 n x d b _ t _ c g s _ gb _ _ y y1 y2 _ hRe _ rfl, ite_eq_right (by simpa using hok)]
    exact hQ _ (show u 0 ≠ 1 by decide)

/- [NumP7] the main machine walks `col` / `litG` / `cmpG` / `letG` (statements; COL cases). -/
/-- the def table: kinds and widths -/
structure LK (x d : Buf) (ks ws : List Nat) : Prop where
  lc : LC x d ws
  kl : ks.length = ws.length
  dk : ∀ i, i < ws.length → d.getD (2 * i) 0 = u (ks.getD i 0)
  kb : ∀ i, i < ws.length → ks.getD i 0 < 2 ^ 32

/-- the groups buffer grew by a permutation of `gs` -/
def GA (g g' : Buf) (gs : List NumSpec.G) : Prop := ∃ X, X.Perm gs ∧ g' = g ++ encG X

theorem GA.trans {g g1 g2 : Buf} {A B : List NumSpec.G} (h1 : GA g g1 A) (h2 : GA g1 g2 B) : GA g g2 (A ++ B) := by
  obtain ⟨X, hX, rfl⟩ := h1; obtain ⟨Y, hY, rfl⟩ := h2
  exact ⟨X ++ Y, hX.append hY, by simp [encG_app]⟩

theorem GA.perm {g g1 : Buf} {A B : List NumSpec.G} (h : GA g g1 A) (hp : A.Perm B) : GA g g1 B := by
  obtain ⟨X, hX, rfl⟩ := h; exact ⟨X, hX.trans hp, rfl⟩

theorem GA.nil (g : Buf) : GA g g [] := ⟨[], List.Perm.refl _, by simp [encG]⟩

theorem u49_0 (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    u49 x d b bt t tt c s st gb 0 a a2 y y1 y2 = u41 x d b bt t tt c s st gb a y y1 y2 := by
  unfold u49; rw [ite_eq_left (keq (show ((0 : UInt64) == 0) = true from rfl))]

theorem u41_eq {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb e : UInt64} {y y1 y2 : Buf}
    {b1 : Buf} {r : UInt64} {y3 y4 : Buf}
    (h : u32 x d b bt y y1 c = (b1, (r, (y3, y4)))) :
    u41 x d b bt t tt c s st gb e y y1 y2 =
      if r == 2 then u64 b1 t s y3 y4 y2
      else if r == 1 then (b1, (bt, (u27 (u27 t tt 4 e gb) (tt + 1) 1 0 0, (tt + 2, (c, (u20 s st 0, (st + 1, (st, (1, (y3, (y4, y2)))))))))))
      else u42 x d b1 bt t tt c s st gb e y3 y4 y2 := by
  unfold u41; rw [h]
  all_goals (try (unfold u65; rfl))

/-- the scratch buffers of a tree task's result -/
abbrev SCR (R : R12) : Prop := SC R.2.2.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.2.2.2.2

/-- a task that reads the tree, by its u49 result -/
theorem m_read {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s S} {k a a2 c gb : UInt64}
    (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9) (hI : MI b bs t (ts ++ [(k, a, a2)]) g s S)
    (hg : SZ b t g s → ∀ y y1 y2, SC y y1 y2 → ∀ R : R12,
      u49 x d b (u (encB bs).length) t (u ts.length) c s (u S.length) gb k a a2 y y1 y2 = R →
      R.2.2.2.2.2.2.2.2.1 = 1 →
      SCR R ∧ GM x d Q R.1 R.2.1 R.2.2.1 R.2.2.2.1 R.2.2.2.2.1 g R.2.2.2.2.2.1 R.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.1) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply gm_top hQ hI
  intro hsz y y1 y2 hsc n
  have hts := hI.lts; simp at hts
  have hk' : (k == 4) = false ∧ (k == 5) = false ∧ (k == 6) = false ∧ (k == 7) = false ∧ (k == 8) = false := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  have e1 : u (ts.length + 1) - 1 = u ts.length := upred _ (by omega)
  rw [M40_r 16777216 n x d b _ t _ c g s _ gb k a a2 y y1 y2 hk'.1 hk'.2.1 hk'.2.2.1 hk'.2.2.2.1 hk'.2.2.2.2 _ rfl, e1]
  have hR := hg hsz y y1 y2 hsc _ rfl
  generalize u49 x d b (u (encB bs).length) t (u ts.length) c s (u S.length) gb k a a2 y y1 y2 = R at hR ⊢
  by_cases hok : R.2.2.2.2.2.2.2.2.1 = 1
  · rw [ite_eq_left (by simp [hok])]; obtain ⟨h1, h2⟩ := hR hok; exact h2 _ _ _ h1 n
  · rw [ite_eq_right (by simpa using hok)]; exact hQ _ (show u 0 ≠ 1 by decide)

/-! ## the spec, one fuel step -/
theorem col_succ (f : Nat) (ks ws : List Nat) (env : List Bool) (dd : Nat) (e : Nd) : NumSpec.col (f + 1) ks ws env dd e =
    if NumSpec.isL f ws env e then
      (⟨(NumSpec.litG f ks ws env e).1.1, dd, (NumSpec.litG f ks ws env e).1.2⟩ :: (NumSpec.litG f ks ws env e).2.1, (NumSpec.litG f ks ws env e).2.2)
    else match e with
    | .bin op a b =>
      if NumSpec.isShift op then
        NumSpec.R.app ([], !NumSpec.isL f ws env a && !NumSpec.spineLet f a && !NumSpec.mixIte f ws env a &&
          !NumSpec.mixIte f ws env b && !NumSpec.spineLet f b) ((NumSpec.col f ks ws env 1 a).app (NumSpec.col f ks ws env 1 b))
      else
        let ls := NumSpec.leaves f e
        NumSpec.R.app ([], NumSpec.shapeOk f ws env ls) (ls.attach.foldr (fun ⟨l, _⟩ r => (NumSpec.col f ks ws env 1 l).app r) NumSpec.R.ok)
    | .ite c a b t el =>
      NumSpec.R.app ([], !(dd == 0 && NumSpec.mixIte f ws env (.ite c a b t el)))
        ((NumSpec.cmpG f ks ws env a b).app ((NumSpec.col f ks ws env 1 t).app (NumSpec.col f ks ws env 1 el)))
    | .letE s w v b => (NumSpec.letG f ks ws env s w v).app (NumSpec.col f ks ws (NumSpec.setW env s (NumSpec.lw f ws env v)) dd b)
    | .pair cs => cs.attach.foldr (fun ⟨c, _⟩ r => (NumSpec.col f ks ws env 1 c).app r) NumSpec.R.ok
    | .call id as => as.zipIdx.attach.foldr (fun ⟨(a, i), _⟩ r =>
        (NumSpec.col f ks ws env (if ks.getD id 0 == 1 && i == 0 then 2 else 1) a).app r) NumSpec.R.ok
    | .prim _ as => as.attach.foldr (fun ⟨a, _⟩ r => (NumSpec.col f ks ws env 1 a).app r) NumSpec.R.ok
    | .loop z s => (NumSpec.col f ks ws env 1 z).app (NumSpec.col f ks ws env 1 s)
    | .cont c => NumSpec.col f ks ws env 1 c
    | _ => NumSpec.R.ok := rfl


theorem litG_succ (f : Nat) (ks ws : List Nat) (env : List Bool) (e : Nd) : NumSpec.litG (f + 1) ks ws env e =
    match e with
    | .loc s _ => (([s], false), NumSpec.R.ok)
    | .bin _ a b =>
      (((NumSpec.litG f ks ws env a).1.1 ++ (NumSpec.litG f ks ws env b).1.1, true),
        (NumSpec.litG f ks ws env a).2.app (NumSpec.litG f ks ws env b).2)
    | .ite _ a b t e =>
      (((NumSpec.litG f ks ws env t).1.1 ++ (NumSpec.litG f ks ws env e).1.1,
        (NumSpec.litG f ks ws env t).1.2 || (NumSpec.litG f ks ws env e).1.2),
        (NumSpec.cmpG f ks ws env a b).app ((NumSpec.litG f ks ws env t).2.app (NumSpec.litG f ks ws env e).2))
    | .letE s w v b =>
      ((NumSpec.litG f ks ws (NumSpec.setW env s (NumSpec.lw f ws env v)) b).1,
        (NumSpec.letG f ks ws env s w v).app (NumSpec.litG f ks ws (NumSpec.setW env s (NumSpec.lw f ws env v)) b).2)
    | _ => (([], false), NumSpec.R.ok) := by
  cases e <;> rfl

theorem cmpG_succ (f : Nat) (ks ws : List Nat) (env : List Bool) (a b : Nd) : NumSpec.cmpG (f + 1) ks ws env a b =
    if NumSpec.isL f ws env a && NumSpec.isL f ws env b then
      NumSpec.R.app ([], NumSpec.shapeOk f ws env (NumSpec.leaves f a ++ NumSpec.leaves f b))
        ((⟨(NumSpec.litG f ks ws env a).1.1 ++ (NumSpec.litG f ks ws env b).1.1, 0,
            (NumSpec.litG f ks ws env a).1.2 || (NumSpec.litG f ks ws env b).1.2⟩ ::
          ((NumSpec.litG f ks ws env a).2.app (NumSpec.litG f ks ws env b).2).1,
          ((NumSpec.litG f ks ws env a).2.app (NumSpec.litG f ks ws env b).2).2))
    else NumSpec.R.app ([], NumSpec.shapeOk f ws env (NumSpec.leaves f a ++ NumSpec.leaves f b))
      ((NumSpec.col f ks ws env 1 a).app (NumSpec.col f ks ws env 1 b)) := rfl

/-- the continuation after COL / CMP / LETG: shape true, the groups grew by a permutation of the result's -/
def MCp (x d : Buf) (Q : MO → Prop) (bs : List (Nat × List Bool)) (ts : List T3) (g : Buf) (S : List UInt64) (gb : UInt64)
    (c' : Nat) (R : NumSpec.R) : Prop :=
  R.2 = true → ∀ b' t' g' s', MI b' bs t' ts g' s' S → GA g g' R.1 →
    GM x d Q b' (u (encB bs).length) t' (u ts.length) (u c') g' s' (u S.length) gb

/-- the continuation after LIT: the open group (flag at S0's end) got the slots and the arithmetic flag -/
def MLp (x d : Buf) (Q : MO → Prop) (bs : List (Nat × List Bool)) (ts : List T3) (g : Buf) (S0 : List UInt64) (a0 : Bool)
    (SL : List UInt64) (c' : Nat) (L : (List Nat × Bool) × NumSpec.R) : Prop :=
  L.2.2 = true → ∀ b' t' g' s', MI b' bs t' ts g' s' (S0 ++ w2 (a0 || L.1.2) :: (SL ++ L.1.1.map u)) → GA g g' L.2.1 →
    GM x d Q b' (u (encB bs).length) t' (u ts.length) (u c') g' s' (u (S0 ++ w2 (a0 || L.1.2) :: (SL ++ L.1.1.map u)).length)
      (u S0.length)

/-- COL d at fuel F -/
def MCOL (x d : Buf) (np : Nat) (ks ws : List Nat) (F : Nat) : Prop :=
  ∀ (e : Nd) (dd : Nat) (Q : MO → Prop) (bs : List (Nat × List Bool)) (ts : List T3) (c : Nat) (rest b t g s : Buf)
    (S : List UInt64) (gb : UInt64),
    e.ser.length + 1 ≤ F → NB np e → dd < 3 → QM Q → x.drop c = e.ser ++ rest → 0 < c →
    MI b bs t (ts ++ [(0, u dd, 0)]) g s S →
    MCp x d Q bs ts g S gb (c + e.ser.length) (NumSpec.col F ks ws (envOf bs) dd e) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb

/-- LIT at fuel F -/
def MLIT (x d : Buf) (np : Nat) (ks ws : List Nat) (F : Nat) : Prop :=
  ∀ (e : Nd) (Q : MO → Prop) (bs : List (Nat × List Bool)) (ts : List T3) (c : Nat) (rest b t g s : Buf)
    (S0 : List UInt64) (a0 : Bool) (SL : List UInt64),
    e.ser.length ≤ F → NB np e → QM Q → x.drop c = e.ser ++ rest → 0 < c →
    MI b bs t (ts ++ [(1, 0, 0)]) g s (S0 ++ w2 a0 :: SL) →
    MLp x d Q bs ts g S0 a0 SL (c + e.ser.length) (NumSpec.litG F ks ws (envOf bs) e) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u (S0 ++ w2 a0 :: SL).length) (u S0.length)

/-- CMP at fuel F: the operands a, e2 at the cursor -/
def MCMP (x d : Buf) (np : Nat) (ks ws : List Nat) (F : Nat) : Prop :=
  ∀ (a e2 : Nd) (Q : MO → Prop) (bs : List (Nat × List Bool)) (ts : List T3) (c : Nat) (rest b t g s : Buf)
    (S : List UInt64) (gb : UInt64),
    a.ser.length + 2 ≤ F → e2.ser.length + 2 ≤ F → NB np a → NB np e2 → QM Q → x.drop c = a.ser ++ (e2.ser ++ rest) →
    0 < c → MI b bs t (ts ++ [(2, 0, 0)]) g s S →
    MCp x d Q bs ts g S gb (c + a.ser.length + e2.ser.length) (NumSpec.cmpG F ks ws (envOf bs) a e2) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb

/-- LETG slot at fuel F: the value at the cursor -/
def MLETG (x d : Buf) (np : Nat) (ks ws : List Nat) (F : Nat) : Prop :=
  ∀ (v : Nd) (sl w : Nat) (Q : MO → Prop) (bs : List (Nat × List Bool)) (ts : List T3) (c : Nat) (rest b t g s : Buf)
    (S : List UInt64) (gb : UInt64),
    v.ser.length + 2 ≤ F → NB np v → sl < 2 ^ 32 → QM Q → x.drop c = v.ser ++ rest → 0 < c →
    MI b bs t (ts ++ [(3, u sl, 0)]) g s S →
    MCp x d Q bs ts g S gb (c + v.ser.length) (NumSpec.letG F ks ws (envOf bs) sl w v) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb

theorem GM.cast {x d Q b bt bt' t tt tt' c c' g s st st' gb gb'} (h : GM x d Q b bt t tt c g s st gb) (h0 : bt' = bt)
    (h1 : tt' = tt) (h2 : c' = c) (h3 : st' = st) (h4 : gb' = gb) : GM x d Q b bt' t tt' c' g s st' gb' := by
  subst h0 h1 h2 h3 h4; exact h

theorem MI.pushw {b bs t ts g s S} (h : MI b bs t ts g s S) {n : UInt64} (hn : n = u ts.length) (ht : t.length < 2 ^ 41)
    (k a c : UInt64) : MI b bs (u27 t n k a c) (ts ++ [(k, a, c)]) g s S ∧ (u27 t n k a c).length ≤ t.length + 3 := by
  subst hn
  have h3 := h.pt.length_le; rw [encT_len] at h3
  have := u27_ok h.pt (by omega) (by omega) k a c
  exact ⟨⟨h.pb, h.lb, h.sb, this.1, by omega, h.lg, h.ps, h.ls⟩, by omega⟩

theorem MI.spush {b bs t ts g s S} (h : MI b bs t ts g s S) (hs : s.length < 2 ^ 41) (w : UInt64) :
    MI b bs t ts g (u20 s (u S.length) w) (S ++ [w]) ∧ (u20 s (u S.length) w).length ≤ s.length + 1 := by
  have h1 := u20_push h.ps (by omega) w
  have h2 := h.ps.length_le
  exact ⟨⟨h.pb, h.lb, h.sb, h.pt, h.lt, h.lg, h1.1, by have := h1.2; omega⟩, by have := h1.2; omega⟩

end NumP

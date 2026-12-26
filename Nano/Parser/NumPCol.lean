/- Nano/Parser/NumPCol: COL: one case per node kind, then COL at fuel f + 1.
(one file for the former NumP8 … NumP15; each part keeps its header, marked [name].) -/
import Nano.Parser.NumPMain

/- [NumP8] COL at a literal-only node. -/
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

/-- COL at a literal-only node: open a group, LIT, CLOSE -/
theorem m_col_lit {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hLIT : MLIT x d np ks ws f)
    {e : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S : List UInt64} {gb : UInt64}
    (hf : e.ser.length ≤ f) (hnb : NB np e) (hdd : dd < 3) (hQ : QM Q) (hx : x.drop c = e.ser ++ rest) (hc : 0 < c)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) e = true)
    (hP : MCp x d Q bs ts g S gb (c + e.ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd e)) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_read hQ (Or.inl rfl) hI
  intro hsz y y1 y2 hsc R hR
  subst hR
  have hU := u32_ok hK.lc hf hnb hx hc hI.pb (by have := hsz.1; omega) hI.sb hsc.1 hsc.2.1
  generalize hUe : u32 x d b (u (encB bs).length) y y1 (u c) = U at hU
  obtain ⟨b1, r, y3, y4⟩ := U
  rw [u49_0, u41_eq hUe]
  by_cases hr2 : r = 2
  · subst hr2; rw [ite_eq_left (keq rfl)]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  obtain ⟨hr, hb1, hbl1, hy3, hy4⟩ := hU hr2
  simp only at hr hb1 hbl1 hy3 hy4
  rw [hl] at hr; subst hr
  rw [ite_eq_right (kne (show (w2 true == 2) = false from rfl)), ite_eq_left (keq (show (w2 true == 1) = true from rfl))]
  intro _
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hsc.2.2⟩, ?_⟩
  dsimp only
  have hts := hI.lts; simp at hts
  obtain ⟨h1, l1⟩ := hI.pop.pushw rfl (by have := hsz.2.1; omega) 4 (u dd) gb
  generalize ht1 : u27 t (u ts.length) 4 (u dd) gb = t1 at h1 l1
  obtain ⟨h2, l2⟩ := h1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 1 0 0
  generalize ht2 : u27 t1 (u ts.length + 1) 1 0 0 = t2 at h2 l2
  obtain ⟨h3, -⟩ := h2.spush (by have := hsz.2.2.2; omega) (w2 false)
  generalize hs1 : u20 s (u S.length) (w2 false) = s1 at h3
  have hI' : MI b1 bs t2 ((ts ++ [(4, u dd, gb)]) ++ [(1, 0, 0)]) g s1 (S ++ w2 false :: []) :=
    ⟨hb1, by omega, h3.sb, h3.pt, h3.lt, h3.lg, h3.ps, h3.ls⟩
  have e1 : u ts.length + 2 = u ((ts ++ [(4, u dd, gb)]).length + 1) := by simp [u2, u_add]
  have e2 : u S.length + 1 = u (S ++ w2 false :: []).length := by simp [u1, u_add]
  have e3 : u20 s (u S.length) 0 = s1 := hs1
  rw [e1, e2, e3]
  refine hLIT e Q bs (ts ++ [(4, u dd, gb)]) c rest b1 t2 g s1 S false [] hf hnb hQ hx hc hI' ?_
  intro hr2 b' t' g' s' hI2 hga
  generalize hL : NumSpec.litG f ks ws (envOf bs) e = L at hr2 hI2 hga ⊢
  rw [Bool.false_or, List.nil_append] at hI2 ⊢
  rw [List.length_append, List.length_singleton]
  refine m_close hQ (by omega) (S0 := S) (SL := L.1.1) hI2 ?_
  intro hI3
  rw [col_succ, ite_eq_left hl, hL] at hP
  refine hP hr2 _ _ _ _ hI3 ?_
  obtain ⟨X, hX, rfl⟩ := hga
  refine ⟨X ++ [⟨L.1.1, dd, L.1.2⟩], ?_, by simp [encG]⟩
  exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hX)

/- [NumP9] COLSEQ over a list of nodes (pair, prim, call arguments). -/
/-- `col 1` over a list, joined -/
def colL (f : Nat) (ks ws : List Nat) (env : List Bool) (cs : List Nd) : NumSpec.R :=
  cs.foldr (fun c r => (NumSpec.col f ks ws env 1 c).app r) NumSpec.R.ok

theorem colL_attach (f : Nat) (ks ws : List Nat) (env : List Bool) (cs : List Nd) :
    cs.attach.foldr (fun ⟨c, _⟩ r => (NumSpec.col f ks ws env 1 c).app r) NumSpec.R.ok = colL f ks ws env cs := by
  unfold colL
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.attach_cons, List.foldr_cons, List.foldr_map]; rw [← ih]

theorem MCp.app {x d Q bs ts g S gb c'} {A B : NumSpec.R} {g1 : Buf} (h : MCp x d Q bs ts g S gb c' (A.app B))
    (hA : A.2 = true) (hg : GA g g1 A.1) : MCp x d Q bs ts g1 S gb c' B := by
  intro hB b' t' g' s' hI hga
  exact h (by simp [NumSpec.R.app, hA, hB]) b' t' g' s' hI (hg.trans hga)

/-- COLSEQ over the nodes cs at the cursor -/
theorem m_colseq {x d : Buf} {np : Nat} {ks ws : List Nat} {f : Nat} (hCOL : MCOL x d np ks ws f) {Q : MO → Prop}
    (hQ : QM Q) : ∀ (cs : List Nd) (bs : List (Nat × List Bool)) (ts : List T3) (c : Nat) (rest b t g s : Buf)
    (S : List UInt64) (gb a2 : UInt64),
    (∀ e ∈ cs, e.ser.length + 1 ≤ f) → (∀ e ∈ cs, NB np e) → x.drop c = serL cs ++ rest → 0 < c → cs.length < 2 ^ 32 →
    MI b bs t (ts ++ [(7, u cs.length, a2)]) g s S →
    MCp x d Q bs ts g S gb (c + (serL cs).length) (colL f ks ws (envOf bs) cs) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb
  | [], bs, ts, c, rest, b, t, g, s, S, gb, a2, _, _, _, _, _, hI, hP => by
    apply m_colseq0 hQ hI
    intro hI'
    exact hP rfl b t g s hI' (GA.nil g) |>.cast rfl rfl (by simp [serL]) rfl rfl
  | e :: cs, bs, ts, c, rest, b, t, g, s, S, gb, a2, hf, hnb, hx, hc, hl, hI, hP => by
    simp only [List.length_cons] at hI hl
    apply m_colseq1 hQ (by omega) hI
    intro t' hI'
    have hx' : x.drop c = e.ser ++ (serL cs ++ rest) := by rw [hx]; simp [serL]
    refine (hCOL e 1 Q bs (ts ++ [(7, u cs.length, a2)]) c (serL cs ++ rest) b t' g s S gb (hf e (by simp))
      (hnb e (by simp)) (by omega) hQ hx' hc (by rw [show (u 1 : UInt64) = 1 from rfl]; simpa using hI') ?_).cast rfl (by simp) rfl rfl rfl
    intro hA b1 t1 g1 s1 hI1 hga
    have hx2 := drop_shift hx'
    have := m_colseq hCOL hQ cs bs ts (c + e.ser.length) rest b1 t1 g1 s1 S gb a2 (fun e he => hf e (by simp [he]))
      (fun e he => hnb e (by simp [he])) hx2 (by omega) (by omega) (by simpa using hI1)
      (by
        have h2 := MCp.app (A := NumSpec.col f ks ws (envOf bs) 1 e) (B := colL f ks ws (envOf bs) cs)
          (by simpa [colL] using hP) hA hga
        exact (by simpa [serL, Nat.add_assoc] using h2))
    exact this.cast rfl (by simp) rfl rfl rfl

/- [NumP10] the leaves of an operator tree as COLAT tasks (`u43`), and the COLAT chain. -/
def colat (p : List UInt64) : List T3 := p.reverse.map fun q => (8, q, 0)

theorem u43_ok (p : Buf) (hp : p.length < 2 ^ 62) : ∀ (n j : Nat) (ts : List T3) (t : Buf), j ≤ p.length → j < n →
    encT ts <+: t → t.length < 2 ^ 41 → 3 * (ts.length + j) < 2 ^ 41 →
    (u43 n t (u ts.length) p (u j)).2.2 = 1 ∧
    encT (ts ++ colat (p.take j)) <+: (u43 n t (u ts.length) p (u j)).1 ∧
    (∀ L, t.length ≤ L → 3 * (ts.length + j) ≤ L → (u43 n t (u ts.length) p (u j)).1.length ≤ L) ∧
    (u43 n t (u ts.length) p (u j)).2.1 = u (ts.length + j)
  | n, 0, ts, t, _, hn, ht, _, _ => by
    cases n with
    | zero => omega
    | succ n => simp [u43, show u 0 = 0 from rfl, colat, ht]; intro L h _; exact h
  | 0, j + 1, _, _, _, hn, _, _, _ => by omega
  | n + 1, j + 1, ts, t, hj, hn, ht, htl, hts => by
    have hj0 : (u (j + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
    have hrd : bget p (u (j + 1) - 1) = p.getD j 0 := by rw [upred _ (by omega), bget_u _ (by omega)]
    have h1 := u27_ok ht (by omega) (by omega) 8 (p.getD j 0) 0
    have h2 := h1.2
    have e1 : u ts.length + 1 = u (ts ++ [(8, p.getD j 0, 0)]).length := by simp [u1, u_add]
    have hj1 : j ≤ p.length := by omega
    have hn1 : j < n := by omega
    have ht1 : (u27 t (u ts.length) 8 (p.getD j 0) 0).length < 2 ^ 41 := by
      have : 3 * ts.length + 3 < 2 ^ 41 := by omega
      have := Nat.le_trans h2 (Nat.max_le.2 ⟨Nat.le_of_lt htl, Nat.le_of_lt this⟩); omega
    have ih := u43_ok p hp n j (ts ++ [(8, p.getD j 0, 0)]) _ hj1 hn1 h1.1 ht1 (by simp; omega)
    simp only [u43, hj0, Bool.false_eq_true, ite_false]
    rw [hrd, upred _ (by omega), e1]
    have et : colat (p.take (j + 1)) = (8, p.getD j 0, 0) :: colat (p.take j) := by
      have : p.take (j + 1) = p.take j ++ [p.getD j 0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < p.length by omega)]
      simp [colat, this]
    refine ⟨ih.1, by rw [et]; simpa using ih.2.1, ?_, by rw [ih.2.2.2]; congr 1; simp; omega⟩
    intro L hL1 hL2
    refine ih.2.2.1 L (Nat.le_trans h2 (Nat.max_le.2 ⟨hL1, by omega⟩)) (by simp; omega)

/-- where the cursor ends after the leaves -/
def lend (c : Nat) (ls : List (Nd × Nat)) : Nat := ls.foldl (fun _ q => q.2 + q.1.ser.length) c

theorem lend_append (c : Nat) (A B : List (Nd × Nat)) : lend c (A ++ B) = lend (lend c A) B := by
  simp [lend, List.foldl_append]

theorem lend_cons (c : Nat) (q : Nd × Nat) (ls : List (Nd × Nat)) : lend c (q :: ls) = lend (q.2 + q.1.ser.length) ls := rfl

theorem lvP_ne : ∀ (f : Nat) (e : Nd) (pos : Nat), lvP f e pos ≠ []
  | 0, e, pos => by cases e <;> simp [lvP]
  | f + 1, e, pos => by
    cases e with
    | bin op a b =>
      simp only [lvP]; split
      · simp
      · simp [lvP_ne f a]
    | _ => simp [lvP]

theorem lend_ne (z z' : Nat) : ∀ (B : List (Nd × Nat)), B ≠ [] → lend z B = lend z' B
  | [], h => absurd rfl h
  | q :: B, _ => by rw [lend_cons, lend_cons]

theorem lvP_lend : ∀ (f : Nat) (e : Nd) (pos z : Nat), lend z (lvP f e pos) = pos + e.ser.length
  | 0, e, pos, z => by cases e <;> simp [lvP, lend]
  | f + 1, e, pos, z => by
    cases e with
    | bin op a b =>
      simp only [lvP]; split
      · simp [lend]
      · rw [lend_append, lend_ne _ (b.ser.length + 0) _ (lvP_ne f b _), ← lend_ne 0 _ _ (lvP_ne f b _), lvP_lend f b]
        simp [Nd.ser]; omega
    | _ => simp [lvP, lend]

/-- the leaves are subtrees at their positions -/
theorem lvP_sp {x : Buf} {np : Nat} : ∀ (f : Nat) (e : Nd) (pos : Nat) (r : Buf), x.drop pos = e.ser ++ r → NB np e →
    0 < pos → ∀ q ∈ lvP f e pos, (∃ r', x.drop q.2 = q.1.ser ++ r') ∧ q.1.ser.length ≤ e.ser.length ∧ NB np q.1 ∧ 0 < q.2
  | 0, e, pos, r, hx, hnb, hp, q, hq => by
    have : q = (e, pos) := by cases e <;> simpa [lvP] using hq
    subst this; exact ⟨⟨r, hx⟩, Nat.le_refl _, hnb, hp⟩
  | f + 1, e, pos, r, hx, hnb, hp, q, hq => by
    cases e with
    | bin op a b =>
      simp only [lvP] at hq
      split at hq
      · simp at hq; subst hq; exact ⟨⟨r, hx⟩, Nat.le_refl _, hnb, hp⟩
      · obtain ⟨-, hna, hnb1⟩ := hnb
        have hx2 : x.drop (pos + 2) = a.ser ++ (b.ser ++ r) := by
          have h0 : x.drop pos = [3, u op] ++ (a.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
          simpa using drop_shift h0
        have hx3 := drop_shift hx2
        have hl : (Nd.bin op a b).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨h1, h2, h3, h4⟩ := lvP_sp f a _ _ hx2 hna (by omega) q hq; exact ⟨h1, by omega, h3, h4⟩
        · obtain ⟨h1, h2, h3, h4⟩ := lvP_sp f b _ _ hx3 hnb1 (by omega) q hq; exact ⟨h1, by omega, h3, h4⟩
    | _ => simp [lvP] at hq; subst hq; exact ⟨⟨r, hx⟩, Nat.le_refl _, hnb, hp⟩

/-- the leaves of a non-shift operator are proper subtrees -/
theorem lvP_lt {x : Buf} {np : Nat} {f : Nat} {op : Nat} {a b : Nd} {pos : Nat} {r : Buf}
    (hx : x.drop pos = (Nd.bin op a b).ser ++ r) (hnb : NB np (Nd.bin op a b)) (hp : 0 < pos)
    (hsh : NumSpec.isShift op = false) :
    ∀ q ∈ lvP (f + 1) (Nd.bin op a b) pos, q.1.ser.length < (Nd.bin op a b).ser.length := by
  intro q hq
  simp only [lvP, hsh, Bool.false_eq_true, ite_false] at hq
  obtain ⟨-, hna, hnb1⟩ := hnb
  have hx2 : x.drop (pos + 2) = a.ser ++ (b.ser ++ r) := by
    have h0 : x.drop pos = [3, u op] ++ (a.ser ++ (b.ser ++ r)) := by rw [hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx3 := drop_shift hx2
  have hl : (Nd.bin op a b).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
  rcases List.mem_append.1 hq with hq | hq
  · have := (lvP_sp f a _ _ hx2 hna (by omega) q hq).2.1; omega
  · have := (lvP_sp f b _ _ hx3 hnb1 (by omega) q hq).2.1; omega

/-- the COLAT chain: COL 1 at each leaf, the first on top -/
theorem m_colats {x d : Buf} {np : Nat} {ks ws : List Nat} {f : Nat} (hCOL : MCOL x d np ks ws f) {Q : MO → Prop}
    (hQ : QM Q) (bs : List (Nat × List Bool)) (ts : List T3) (S : List UInt64) (gb : UInt64) :
    ∀ (ls : List (Nd × Nat)) (c : Nat) (b t g s : Buf),
    (∀ q ∈ ls, (∃ r, x.drop q.2 = q.1.ser ++ r) ∧ q.1.ser.length + 1 ≤ f ∧ NB np q.1 ∧ 0 < q.2) →
    MI b bs t (ts ++ colat (ls.map fun q => u q.2)) g s S →
    MCp x d Q bs ts g S gb (lend c ls) (colL f ks ws (envOf bs) (ls.map Prod.fst)) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + ls.length)) (u c) g s (u S.length) gb
  | [], c, b, t, g, s, _, hI, hP => by
    exact (hP rfl b t g s (by simpa [colat] using hI) (GA.nil g)).cast rfl (by simp) rfl rfl rfl
  | q :: ls, c, b, t, g, s, hls, hI, hP => by
    obtain ⟨⟨r, hx⟩, hf, hnb, hp⟩ := hls q (by simp)
    have hI1 : MI b bs t ((ts ++ colat (ls.map fun q => u q.2)) ++ [(8, u q.2, 0)]) g s S := by
      simpa [colat] using hI
    refine (m_colat hQ (c := u c) (gb := gb) hI1 ?_).cast rfl (congrArg u (by simp [colat]; omega)) rfl rfl rfl
    intro t' hI'
    refine (hCOL q.1 1 Q bs _ q.2 r b t' g s S gb hf hnb (by omega) hQ hx hp
      (by rw [show (u 1 : UInt64) = 1 from rfl]; exact hI') ?_)
    intro hA b1 t1 g1 s1 hI1 hga
    have := m_colats hCOL hQ bs ts S gb ls (q.2 + q.1.ser.length) b1 t1 g1 s1 (fun q hq => hls q (by simp [hq])) hI1
      (MCp.app (A := NumSpec.col f ks ws (envOf bs) 1 q.1) (B := colL f ks ws (envOf bs) (ls.map Prod.fst))
          (by simpa [colL, lend_cons] using hP) hA hga)
    exact this.cast rfl (by simp [colat]) rfl rfl rfl

/- [NumP11] COL at a node that is not literal-only: the dispatch to `u42`, the simple tags. -/
/-- zeta-reduce only (no match/projection conversions: those make the kernel evaluate the fuel-2^24 loops) -/
macro "zeta_only" : tactic =>
  `(tactic| dsimp (config := {iota := false, proj := false, etaStruct := .none, beta := false, eta := false}) only)

section
variable {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb e : UInt64} {y y1 y2 : Buf}

theorem u42_2 (hg : bget x c = 2) : u42 x d b bt t tt c s st gb e y y1 y2 = (b, (bt, (t, (tt, (c + 3, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((2 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((2 : UInt64) == 4) = false from rfl)),
    ite_eq_right (kne (show ((2 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((2 : UInt64) == 6) = false from rfl)),
    ite_eq_right (kne (show ((2 : UInt64) == 8) = false from rfl)), ite_eq_right (kne (show ((2 : UInt64) == 9) = false from rfl)),
    ite_eq_right (kne (show ((2 : UInt64) == 10) = false from rfl)), ite_eq_right (kne (show ((2 : UInt64) == 11) = false from rfl)),
    ite_eq_right (kne (show ((2 : UInt64) == 1) = false from rfl)), ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u42_6 (hg : bget x c = 6) :
    u42 x d b bt t tt c s st gb e y y1 y2 = (b, (bt, (u27 t tt 7 (bget x (c + 1)) 0, (tt + 1, (c + 2, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((6 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((6 : UInt64) == 4) = false from rfl)),
    ite_eq_right (kne (show ((6 : UInt64) == 5) = false from rfl)), ite_eq_left (keq (show ((6 : UInt64) == 6) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u42_9 (hg : bget x c = 9) :
    u42 x d b bt t tt c s st gb e y y1 y2 = (b, (bt, (u27 t tt 7 (g33 (bget x (c + 1))) 0, (tt + 1, (c + 2, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((9 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((9 : UInt64) == 4) = false from rfl)),
    ite_eq_right (kne (show ((9 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((9 : UInt64) == 6) = false from rfl)),
    ite_eq_right (kne (show ((9 : UInt64) == 8) = false from rfl)), ite_eq_left (keq (show ((9 : UInt64) == 9) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u42_10 (hg : bget x c = 10) :
    u42 x d b bt t tt c s st gb e y y1 y2 = (b, (bt, (u27 (u27 t tt 0 1 0) (tt + 1) 0 1 0, (tt + 2, (c + 1, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((10 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((10 : UInt64) == 4) = false from rfl)),
    ite_eq_right (kne (show ((10 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((10 : UInt64) == 6) = false from rfl)),
    ite_eq_right (kne (show ((10 : UInt64) == 8) = false from rfl)), ite_eq_right (kne (show ((10 : UInt64) == 9) = false from rfl)),
    ite_eq_left (keq (show ((10 : UInt64) == 10) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u42_11 (hg : bget x c = 11) :
    u42 x d b bt t tt c s st gb e y y1 y2 = (b, (bt, (u27 t tt 0 1 0, (tt + 1, (c + 1, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((11 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((11 : UInt64) == 4) = false from rfl)),
    ite_eq_right (kne (show ((11 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((11 : UInt64) == 6) = false from rfl)),
    ite_eq_right (kne (show ((11 : UInt64) == 8) = false from rfl)), ite_eq_right (kne (show ((11 : UInt64) == 9) = false from rfl)),
    ite_eq_right (kne (show ((11 : UInt64) == 10) = false from rfl)), ite_eq_left (keq (show ((11 : UInt64) == 11) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u42_5 (hg : bget x c = 5) :
    u42 x d b bt t tt c s st gb e y y1 y2 = (b, (bt, (u27 (u27 (u27 (u27 t tt 5 bt 0) (tt + 1) 0 e 0) (tt + 2) 6 (bget x (c + 1)) (c + 3))
      (tt + 3) 3 (bget x (c + 1)) 0, (tt + 4, (c + 3, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((5 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((5 : UInt64) == 4) = false from rfl)),
    ite_eq_left (keq (show ((5 : UInt64) == 5) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u42_8 (hg : bget x c = 8) :
    u42 x d b bt t tt c s st gb e y y1 y2 = if bget x (c + 2) == 0 then (b, (bt, (t, (tt, (c + 3, (s, (st, (gb, (1, (y, (y1, y2)))))))))))
      else (b, (bt, (u27 (u27 t tt 7 (bget x (c + 2) - 1) 0) (tt + 1) 0
        (if 2 * bget x (c + 1) < bsize d then (if bget d (2 * bget x (c + 1)) == 1 then 2 else 1) else 1) 0,
        (tt + 2, (c + 3, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u42; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((8 : UInt64) == 3) = false from rfl)), ite_eq_right (kne (show ((8 : UInt64) == 4) = false from rfl)),
    ite_eq_right (kne (show ((8 : UInt64) == 5) = false from rfl)), ite_eq_right (kne (show ((8 : UInt64) == 6) = false from rfl)),
    ite_eq_left (keq (show ((8 : UInt64) == 8) = true from rfl))]
  all_goals (try (unfold u65; rfl))

end

/-- COL at a node that is not literal-only: `u32` says 0, then `u42` -/
theorem m_col_nl {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat}
    {e : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S : List UInt64} {gb : UInt64}
    (hf : e.ser.length ≤ f) (hnb : NB np e) (hQ : QM Q) (hx : x.drop c = e.ser ++ rest) (hc : 0 < c)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) e = false)
    (H : ∀ b1 : Buf, encB bs <+: b1 → b1.length < 2 ^ 42 → SZ b t g s →
      ∀ y y1 y2, SC y y1 y2 → ∀ R : R12,
      u42 x d b1 (u (encB bs).length) t (u ts.length) (u c) s (u S.length) gb (u dd) y y1 y2 = R → R.2.2.2.2.2.2.2.2.1 = 1 →
      SCR R ∧ GM x d Q R.1 R.2.1 R.2.2.1 R.2.2.2.1 R.2.2.2.2.1 g R.2.2.2.2.2.1 R.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.1) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_read hQ (Or.inl rfl) hI
  intro hsz y y1 y2 hsc R hR
  subst hR
  have hU := u32_ok hK.lc hf hnb hx hc hI.pb (by have := hsz.1; omega) hI.sb hsc.1 hsc.2.1
  generalize hUe : u32 x d b (u (encB bs).length) y y1 (u c) = U at hU
  obtain ⟨b1, r, y3, y4⟩ := U
  rw [u49_0, u41_eq hUe]
  by_cases hr2 : r = 2
  · subst hr2; rw [ite_eq_left (keq rfl)]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  obtain ⟨hr, hb1, hbl1, hy3, hy4⟩ := hU hr2
  simp only at hr hb1 hbl1 hy3 hy4
  rw [hl] at hr; subst hr
  rw [ite_eq_right (kne (show (w2 false == 2) = false from rfl)), ite_eq_right (kne (show (w2 false == 1) = false from rfl))]
  exact H b1 hb1 hbl1 hsz y3 y4 y2 ⟨by omega, by omega, hsc.2.2⟩ _ rfl

theorem MI.withb {b bs t ts g s S} (h : MI b bs t ts g s S) {b1 : Buf} (h1 : encB bs <+: b1) (h2 : b1.length < 2 ^ 42) :
    MI b1 bs t ts g s S := ⟨h1, by omega, h.sb, h.pt, h.lt, h.lg, h.ps, h.ls⟩

/-- the common hypotheses of a COL case at fuel f + 1 -/
structure CH (x d : Buf) (np : Nat) (f : Nat) (e : Nd) (Q : MO → Prop) (c : Nat) (rest : Buf) : Prop where
  hf : e.ser.length ≤ f
  hnb : NB np e
  hQ : QM Q
  hx : x.drop c = e.ser ++ rest
  hc : 0 < c

theorem CH.tag {x d np f e Q c rest} (h : CH x d np f e Q c rest) (hl : x.length < 2 ^ 62) :
    bget x (u c) = (hdr e).getD 0 0 := tag_rd h.hx hl

/-- a leaf that is not literal-only: a slot (a constant is literal-only) -/
theorem m_col_loc {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} {sl w : Nat}
    {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.loc sl w) Q c rest)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.loc sl w) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.loc sl w).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.loc sl w))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR _
  rw [u42_2 (by rw [hH.tag (by have := hK.lc.xl; omega)]; rfl)] at hR
  subst hR
  refine ⟨hsc, ?_⟩
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  exact (hP rfl b1 t g s (hI.pop.withb hb1 hbl1) (GA.nil g)).cast rfl rfl (by simp [Nd.ser, u3, u_add]) rfl rfl

theorem m_col_const {ws : List Nat} {f : Nat} {v : UInt64} {env : List Bool} (hf : (Nd.const v).ser.length ≤ f)
    (hl : NumSpec.isL f ws env (.const v) = false) : False := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Nd.ser] at hf; omega⟩
  simp [NumSpec.isL, NumSpec.lw] at hl

/-- CONTINUE: COL 1 on the operand -/
theorem m_col_cont {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {a : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.cont a) Q c rest)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.cont a) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.cont a).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.cont a))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR _
  rw [u42_11 (by rw [hH.tag (by have := hK.lc.xl; omega)]; rfl)] at hR
  subst hR
  refine ⟨hsc, ?_⟩
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  have hts := hI.lts; simp at hts
  obtain ⟨h1, -⟩ := (hI.pop.withb hb1 hbl1).pushw rfl (by have := hsz.2.1; omega) 0 1 0
  have hx1 : x.drop (c + 1) = a.ser ++ rest := by
    have h0 : x.drop c = [11] ++ (a.ser ++ rest) := by rw [hH.hx]; simp [Nd.ser]
    simpa using drop_shift h0
  have hf := hH.hf; simp [Nd.ser] at hf
  refine (hCOL a 1 Q bs ts (c + 1) rest b1 _ g s S gb (by omega) hH.hnb.2 (by omega) hH.hQ hx1 (by omega)
    (by rw [show (u 1 : UInt64) = 1 from rfl]; simpa using h1) ?_).cast rfl (by simp [u1, u_add]) (by simp [u1, u_add]) rfl rfl
  exact (show MCp x d Q bs ts g S gb (c + 1 + a.ser.length) (NumSpec.col f ks ws (envOf bs) 1 a) by
    simpa [Nd.ser, Nat.add_assoc, Nat.add_comm 1] using hP)

/- [NumP12] COL at a loop, a tuple, a prim, a call. -/
theorem u1e : (u 1 : UInt64) = 1 := rfl

/-- LOOP: COL 1 on z, then on s -/
theorem m_col_loop {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {z sv : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.loop z sv) Q c rest)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.loop z sv) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.loop z sv).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.loop z sv))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR _
  rw [u42_10 (by rw [hH.tag (by have := hK.lc.xl; omega)]; rfl)] at hR
  subst hR
  refine ⟨hsc, ?_⟩
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  have hts := hI.lts; simp at hts
  obtain ⟨h1, l1⟩ := (hI.pop.withb hb1 hbl1).pushw rfl (by have := hsz.2.1; omega) 0 1 0
  obtain ⟨h2, -⟩ := h1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0 1 0
  have hx1 : x.drop (c + 1) = z.ser ++ (sv.ser ++ rest) := by
    have h0 : x.drop c = [10] ++ (z.ser ++ (sv.ser ++ rest)) := by rw [hH.hx]; simp [Nd.ser]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  have hf := hH.hf; simp [Nd.ser] at hf
  have hnb := hH.hnb
  refine (hCOL z 1 Q bs (ts ++ [(0, 1, 0)]) (c + 1) _ b1 _ g s S gb (by omega) hnb.1 (by omega) hH.hQ hx1 (by omega)
    (by rw [u1e]; simpa using h2) ?_).cast rfl (by simp [u2, u_add]) (by simp [u1, u_add]) rfl rfl
  intro hA b2 t2 g2 s2 hI2 hga
  refine (hCOL sv 1 Q bs ts (c + 1 + z.ser.length) rest b2 t2 g2 s2 S gb (by omega) hnb.2 (by omega) hH.hQ hx2 (by omega)
    (by rw [u1e]; simpa using hI2) ?_).cast rfl (by simp) rfl rfl rfl
  exact MCp.app (by simpa [Nd.ser, Nat.add_assoc, Nat.add_comm 1] using hP) hA hga

theorem tag2 {x : Buf} {e : Nd} {r : Buf} {q : Nat} (hx : x.drop q = e.ser ++ r) (hl : x.length < 2 ^ 62)
    (h : 2 < (hdr e).length) : bget x (u q + 2) = (hdr e).getD 2 0 := by rw [u2, u_add]; exact rdh hx hl h

theorem serL_mem_len {cs : List Nd} {e : Nd} (h : e ∈ cs) : e.ser.length ≤ (serL cs).length := mem_serL_len h

/-- a node list behind a header of k words -/
theorem drop_hdr {x : Buf} {c k : Nat} {hd : List UInt64} {cs : List Nd} {rest : Buf} (hk : hd.length = k)
    (hx : x.drop c = (hd ++ serL cs) ++ rest) : x.drop (c + k) = serL cs ++ rest := by
  subst hk; rw [List.append_assoc] at hx; exact drop_shift hx

/-- a TUPLE: COLSEQ over the fields -/
theorem m_col_pair {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {cs : List Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.pair cs) Q c rest)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.pair cs) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.pair cs).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.pair cs))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR _
  rw [u42_6 (by rw [hH.tag (by have := hK.lc.xl; omega)]; rfl), NumP.tag1_rd hH.hx (by have := hK.lc.xl; omega) (by simp [hdr])] at hR
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at hR
  subst hR
  refine ⟨hsc, ?_⟩
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  rw [colL_attach] at hP
  have hts := hI.lts; simp at hts
  obtain ⟨h1, -⟩ := (hI.pop.withb hb1 hbl1).pushw rfl (by have := hsz.2.1; omega) 7 (u cs.length) 0
  have hx1 : x.drop (c + 2) = serL cs ++ rest := drop_hdr (hd := [6, u cs.length]) rfl (by rw [hH.hx]; simp [Nd.ser, toU])
  have hf := hH.hf; simp [Nd.ser] at hf
  have hnb := hH.hnb; simp only [NB] at hnb
  refine (m_colseq hCOL hH.hQ cs bs ts (c + 2) rest b1 _ g s S gb 0 (fun e he => by have := serL_mem_len he; omega)
    ((nbl_iff cs).1 hnb.2) hx1 (by omega) hnb.1 h1 ?_).cast rfl (by simp [u1, u_add]) (by simp [u2, u_add]) rfl rfl
  have e : c + 2 + (serL cs).length = c + (Nd.pair cs).ser.length := by simp [Nd.ser]; omega
  rw [e]; exact hP

/-- a PRIM: COLSEQ over the operands -/
theorem m_col_prim {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {pn : Nat} {cs : List Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.prim pn cs) Q c rest)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.prim pn cs) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.prim pn cs).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.prim pn cs))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR _
  have hnb := hH.hnb; simp only [NB] at hnb
  have hg : g33 (u pn) = u cs.length := by rw [hnb.2.1]; simp only [toU]; unfold u; simp
  rw [u42_9 (by rw [hH.tag (by have := hK.lc.xl; omega)]; rfl), NumP.tag1_rd hH.hx (by have := hK.lc.xl; omega) (by simp [hdr])] at hR
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, hg] at hR
  subst hR
  refine ⟨hsc, ?_⟩
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  rw [colL_attach] at hP
  have hts := hI.lts; simp at hts
  obtain ⟨h1, -⟩ := (hI.pop.withb hb1 hbl1).pushw rfl (by have := hsz.2.1; omega) 7 (u cs.length) 0
  have hx1 : x.drop (c + 2) = serL cs ++ rest := drop_hdr (hd := [9, u pn]) rfl (by rw [hH.hx]; simp [Nd.ser, toU])
  have hf := hH.hf; simp [Nd.ser] at hf
  have hcl : cs.length < 2 ^ 32 := by have := len_le_serL cs; have := hK.lc.xl; have := drop_len hH.hx (ser_pos _); simp [Nd.ser] at this; omega
  refine (m_colseq hCOL hH.hQ cs bs ts (c + 2) rest b1 _ g s S gb 0 (fun e he => by have := serL_mem_len he; omega)
    ((nbl_iff cs).1 hnb.2.2) hx1 (by omega) hcl h1 ?_).cast rfl (by simp [u1, u_add]) (by simp [u2, u_add]) rfl rfl
  have e : c + 2 + (serL cs).length = c + (Nd.prim pn cs).ser.length := by simp [Nd.ser]; omega
  rw [e]; exact hP

theorem call_rest (f : Nat) (ks ws : List Nat) (env : List Bool) (id : Nat) :
    ∀ (as : List Nd) (n : Nat), 1 ≤ n →
    (as.zipIdx n).attach.foldr (fun ⟨(a, i), _⟩ r =>
        (NumSpec.col f ks ws env (if ks.getD id 0 == 1 && i == 0 then 2 else 1) a).app r) NumSpec.R.ok =
      colL f ks ws env as
  | [], _, _ => rfl
  | a :: as, n, hn => by
    have ih := call_rest f ks ws env id as (n + 1) (by omega)
    have hn0 : (n == 0) = false := by simp; omega
    simp only [List.zipIdx_cons, List.attach_cons, List.foldr_cons, List.foldr_map, hn0, Bool.and_false,
      Bool.false_eq_true, ite_false, colL] at ih ⊢
    rw [ih]

theorem call_spec (f : Nat) (ks ws : List Nat) (env : List Bool) (id : Nat) (a : Nd) (as : List Nd) :
    ((a :: as).zipIdx.attach.foldr (fun ⟨(a, i), _⟩ r =>
        (NumSpec.col f ks ws env (if ks.getD id 0 == 1 && i == 0 then 2 else 1) a).app r) NumSpec.R.ok) =
      (NumSpec.col f ks ws env (if ks.getD id 0 == 1 then 2 else 1) a).app (colL f ks ws env as) := by
  have ih := call_rest f ks ws env id as 1 (Nat.le_refl 1)
  simp only [List.zipIdx_cons, List.attach_cons, List.foldr_cons, List.foldr_map, colL] at ih ⊢
  rw [ih]; simp

/-- the demand of a call's first argument, from the def table -/
theorem dem_eq {x d : Buf} {ks ws : List Nat} (hK : LK x d ks ws) {id : Nat} (hid : id < 2 ^ 32) :
    (if 2 * u id < bsize d then (if bget d (2 * u id) == 1 then (2 : UInt64) else 1) else 1) =
      u (if ks.getD id 0 == 1 then 2 else 1) := by
  have hdl := hK.lc.dl; have hwl := hK.lc.wl
  have e2 : (2 : UInt64) * u id = u (2 * id) := by rw [u2, u_mul]
  have hlt : (u (2 * id) < u d.length) = (2 * id < d.length) := u_lt' (by omega) (by omega)
  rw [e2, bsize_u]; simp only [hlt]
  by_cases hi : id < ws.length
  · rw [ite_eq_left (by omega), bget_u _ (by omega), hK.dk id hi, u1, u_beq (by have := hK.kb id hi; omega) (by omega)]
    by_cases hk : ks.getD id 0 = 1
    · rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact hk), ite_eq_left (by simp only [beq_iff_eq]; exact hk)]; rfl
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact hk), ite_eq_right (by simp only [beq_iff_eq]; exact hk)]
  · rw [ite_eq_right (by omega), getD_ge _ (by rw [hK.kl]; omega)]; rfl

/-- a CALL: COL at the first argument's demand, then COLSEQ over the others -/
theorem m_col_call {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {id : Nat} {cs : List Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.call id cs) Q c rest)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.call id cs) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.call id cs).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.call id cs))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR hok
  have hnb := hH.hnb; simp only [NB] at hnb
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u42_8 (by rw [hH.tag hxl]; rfl), NumP.tag1_rd hH.hx hxl (by simp [hdr]), tag2 hH.hx hxl (by simp [hdr])] at hR
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at hR
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  have hts := hI.lts; simp at hts
  have hf := hH.hf; simp [Nd.ser] at hf
  have hx1 : x.drop (c + 3) = serL cs ++ rest :=
    drop_hdr (hd := [8, u id, u cs.length]) rfl (by rw [hH.hx]; simp [Nd.ser, toU])
  have hI0 := hI.pop.withb hb1 hbl1
  cases cs with
  | nil =>
    rw [ite_eq_left (keq (show (u ([] : List Nd).length == 0) = true from rfl))] at hR
    subst hR
    refine ⟨hsc, ?_⟩
    exact (hP rfl b1 t g s hI0 (GA.nil g)).cast rfl rfl (by simp [Nd.ser, serL, u3, u_add]) rfl rfl
  | cons a as =>
    have h0 : (u (a :: as).length == 0) = false := by
      rw [u0, u_beq (by have := hnb.2.1; omega) (by omega)]; simp
    rw [ite_eq_right (kne h0), dem_eq hK hnb.1, show u (a :: as).length - 1 = u as.length from upred _ (by have := hnb.2.1; simp at this; omega)] at hR
    subst hR
    refine ⟨hsc, ?_⟩
    rw [call_spec] at hP
    obtain ⟨h1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 7 (u as.length) 0
    obtain ⟨h2, -⟩ := h1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0
      (u (if ks.getD id 0 == 1 then 2 else 1)) 0
    have hxa : x.drop (c + 3) = a.ser ++ (serL as ++ rest) := by rw [hx1]; simp [serL]
    have hxs := drop_shift hxa
    have hnbl := (nbl_iff _).1 hnb.2.2
    have hfa : a.ser.length + 1 ≤ f := by simp [serL] at hf; omega
    have hdd : (if ks.getD id 0 == 1 then 2 else 1) < 3 := by split <;> omega
    dsimp only
    refine (hCOL a (if ks.getD id 0 == 1 then 2 else 1) Q bs (ts ++ [(7, u as.length, 0)]) (c + 3) (serL as ++ rest) b1
      (u27 (u27 t (u ts.length) 7 (u as.length) 0) (u ts.length + 1) 0 (u (if ks.getD id 0 == 1 then 2 else 1)) 0) g s S gb
      hfa (hnbl a (by simp)) hdd hH.hQ hxa (by omega) h2 ?_).cast rfl (by simp [u2, u_add]) (by simp [u3, u_add])
      rfl rfl
    intro hA b2 t2 g2 s2 hI2 hga
    refine (m_colseq hCOL hH.hQ as bs ts (c + 3 + a.ser.length) rest b2 t2 g2 s2 S gb 0
      (fun e he => by have := serL_mem_len he; simp [serL] at hf; omega) (fun e he => hnbl e (by simp [he])) hxs
      (by omega) (by have := hnb.2.1; simp at this; omega) hI2 ?_).cast rfl (by simp) rfl rfl rfl
    have e : c + 3 + a.ser.length + (serL as).length = c + (Nd.call id (a :: as)).ser.length := by
      simp [Nd.ser, serL]; omega
    rw [e]; exact MCp.app hP hA hga

/- [NumP13] COL at an operator node (shift; operator tree). -/
/-- reduce matches on constructors only -/
macro "iota_only" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| dsimp (config := {zeta := false, proj := false, etaStruct := .none, eta := false}) only $(loc)?)

theorem u42_3 {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb e : UInt64} {y y1 y2 : Buf}
    (hg : bget x c = 3) (R : R12) (hR : u42 x d b bt t tt c s st gb e y y1 y2 = R) :
    ((if u34 x c == 1 then
      (let (b1, z) := u32 x d b bt y y1 (c + 2);
       let (r, z1) := z;
       let (y3, y4) := z1;
       if r == 0 then
         (let (y5, h) := u17 x y4 (c + 2);
          let (b2, z2) := u70 x d b1 bt y3 y5 (c + 2);
          let (ma, z3) := z2;
          let (y6, y7) := z3;
          let (b3, z4) := u70 x d b2 bt y6 y7 (u15 x (c + 2));
          let (mb, z5) := z4;
          let (y8, y9) := z5;
          if h == 0 then
            (if ma == 0 then
              (if mb == 0 then
                (if u15 x (c + 2) == 0 then u64 b3 t s y8 y9 y2
                 else
                  (let (y10, hb) := u17 x y9 (u15 x (c + 2));
                   if hb == 0 then (b3, (bt, (u27 (u27 t tt 0 1 0) (tt + 1) 0 1 0, (tt + 2, (c + 2, (s, (st, (gb, (1, (y8, (y10, y2)))))))))))
                   else u64 b3 t s y8 y10 y2))
               else u64 b3 t s y8 y9 y2)
             else u64 b3 t s y8 y9 y2)
          else u64 b3 t s y8 y9 y2)
       else u64 b1 t s y3 y4 y2)
     else
      (let (p, z) := u16 x y2 0 y1 c;
       let (pt, z1) := z;
       let (y4, ok) := z1;
       if ok == 1 then
         (let (b1, z2) := u33 16777216 x d b bt p 0 pt 0 y y4;
          let (h, z3) := z2;
          let (y3, y5) := z3;
          if h == 1 then
            (let (t1, z4) := u43 16777216 t tt p pt;
             let (tt1, ok1) := z4;
             (b1, (bt, (t1, (tt1, (c, (s, (st, (gb, (ok1, (y3, (y5, p))))))))))))
          else u64 b1 t s y3 y5 p)
       else u64 b t s y y4 p)) : R12) = R := by
  rw [← hR]; unfold u42; rw [hg]; zeta_only; unfold u65; zeta_only
  rw [ite_eq_left (keq (show ((3 : UInt64) == 3) = true from rfl))]

/-- a SHIFT: the left operand must be neither literal-only nor a spine let, the amount not a spine let; COL 1 on both operands -/
theorem m_col_shift {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {op : Nat} {a bb : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.bin op a bb) Q c rest)
    (hsh : NumSpec.isShift op = true)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.bin op a bb) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.bin op a bb).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.bin op a bb))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  have hR' := u42_3 (by rw [hH.tag hxl]; rfl) R hR
  rw [u34_ok hH.hx hxl hH.hnb, show shN (.bin op a bb) = true from hsh,
    ite_eq_left (keq (show (w2 true == 1) = true from rfl))] at hR'
  have hnb := hH.hnb; simp only [NB] at hnb
  have hx1 : x.drop (c + 2) = a.ser ++ (bb.ser ++ rest) := by
    have h0 : x.drop c = [3, u op] ++ (a.ser ++ (bb.ser ++ rest)) := by rw [hH.hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  have hf := hH.hf; simp [Nd.ser] at hf
  have e2 : u c + 2 = u (c + 2) := by rw [u2, u_add]
  rw [e2] at hR'
  have hU := u32_ok hK.lc (f := f) (by omega) hnb.2.1 hx1 (by omega) hb1 hbl1 hI.sb hsc.1 hsc.2.1
  generalize hUe : u32 x d b1 (u (encB bs).length) y y1 (u (c + 2)) = U at hU hR'
  obtain ⟨b2, r, y3, y4⟩ := U
  simp only at hU
  dsimp only at hR'
  by_cases hr2 : r = 2
  · subst hr2; rw [ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl))] at hR'
    subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  obtain ⟨hr, hb2, hbl2, hy3, hy4⟩ := hU hr2
  subst hr
  cases hla : NumSpec.isL f ws (envOf bs) a
  · rw [hla, ite_eq_left (keq (show (w2 false == 0) = true from rfl))] at hR'
    have hx23 : x.length < 2 ^ 23 := hK.lc.xl
    obtain ⟨hy5, h17⟩ := u17_ok (f := f) hx23 hx1 (by omega) hnb.2.1 (by omega) (w := y4) (by omega)
    generalize hVe : u17 x y4 (u (c + 2)) = V at hy5 h17 hR'
    obtain ⟨y5, hv⟩ := V
    dsimp only at hR' hy5 h17
    have hM1 := u70_ok hK.lc (f := f) (by omega) hnb.2.1 hx1 (by omega) hb2 hbl2 hI.sb (v := y3) (w := y5) (by omega) hy5
    generalize hM1e : u70 x d b2 (u (encB bs).length) y3 y5 (u (c + 2)) = M1 at hM1 hR'
    obtain ⟨b3, ma, y6, y7⟩ := M1
    dsimp only at hR' hM1
    have hcl := drop_len hx2 (ser_pos bb)
    rcases u15_ok (by omega) hx1 hnb.2.1 with h15 | ⟨h15, -⟩
    · generalize u70 _ _ _ _ _ _ _ = M2 at hR'
      obtain ⟨b4, mb, y8, y9⟩ := M2
      dsimp only at hR'
      rw [h15] at hR'
      by_cases h0 : hv = 0
      · by_cases h1 : ma = 0
        · by_cases h2 : mb = 0
          · subst h0 h1 h2; simp only [show ((0 : UInt64) == 0) = true from rfl, ite_true] at hR'
            subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
          · rw [ite_eq_left (by simp [h0]), ite_eq_left (by simp [h1]), ite_eq_right (by simpa using h2)] at hR'
            subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
        · rw [ite_eq_left (by simp [h0]), ite_eq_right (by simpa using h1)] at hR'
          subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
      · rw [ite_eq_right (by simpa using h0)] at hR'
        subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    have hne : (u (c + 2 + a.ser.length) == 0) = false := by
      rw [u0, u_beq (by omega) (by omega)]; exact decide_eq_false (by omega)
    rw [h15] at hR'
    rcases h17 with h17 | h17
    · generalize u70 _ _ _ _ _ _ _ = M2 at hR'
      obtain ⟨b4, mb, y8, y9⟩ := M2
      dsimp only at hR'
      rw [h17, ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    cases hsa : NumSpec.spineLet f a
    rotate_left
    · generalize u70 _ _ _ _ _ _ _ = M2 at hR'
      obtain ⟨b4, mb, y8, y9⟩ := M2
      dsimp only at hR'
      rw [h17, hsa, ite_eq_right (kne (show (w2 true == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    rw [h17, hsa, ite_eq_left (keq (show (w2 false == 0) = true from rfl))] at hR'
    by_cases hm12 : ma = 2
    · generalize u70 _ _ _ _ _ _ _ = M2 at hR'
      obtain ⟨b4, mb, y8, y9⟩ := M2
      dsimp only at hR'
      rw [hm12, ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    obtain ⟨hma, hb3, hbl3, hy6, hy7⟩ := hM1 hm12
    have hM2 := u70_ok hK.lc (f := f) (by omega) hnb.2.2 hx2 (by omega) hb3 hbl3 hI.sb (v := y6) (w := y7) hy6 hy7
    generalize hM2e : u70 x d b3 (u (encB bs).length) y6 y7 (u (c + 2 + a.ser.length)) = M2 at hM2 hR'
    obtain ⟨b4, mb, y8, y9⟩ := M2
    dsimp only at hR' hM2
    cases hmA : NumSpec.mixIte f ws (envOf bs) a
    rotate_left
    · rw [hma, hmA, ite_eq_right (kne (show (w2 true == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    rw [hma, hmA, ite_eq_left (keq (show (w2 false == 0) = true from rfl))] at hR'
    by_cases hm22 : mb = 2
    · rw [hm22, ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    obtain ⟨hmb, hb4, hbl4, hy8, hy9⟩ := hM2 hm22
    cases hmB : NumSpec.mixIte f ws (envOf bs) bb
    rotate_left
    · rw [hmb, hmB, ite_eq_right (kne (show (w2 true == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    rw [hmb, hmB, ite_eq_left (keq (show (w2 false == 0) = true from rfl)), ite_eq_right (kne hne)] at hR'
    obtain ⟨hy10, h17b⟩ := u17_ok (f := f) hx23 hx2 (by omega) hnb.2.2 (by omega) (w := y9) (by omega)
    generalize hVbe : u17 x y9 (u (c + 2 + a.ser.length)) = Vb at hy10 h17b hR'
    obtain ⟨y10, hvb⟩ := Vb
    dsimp only at hR' hy10 h17b
    rcases h17b with h17b | h17b
    · rw [h17b, ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    cases hsb : NumSpec.spineLet f bb
    rotate_left
    · rw [h17b, hsb, ite_eq_right (kne (show (w2 true == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    rw [h17b, hsb, ite_eq_left (keq (show (w2 false == 0) = true from rfl))] at hR'
    subst hR'
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hsc.2.2⟩, ?_⟩
    rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
    rw [ite_eq_left hsh, hla, hsa, hmA, hmB, hsb] at hP
    have hts := hI.lts; simp at hts
    obtain ⟨h1, l1⟩ := (hI.pop.withb hb4 hbl4).pushw rfl (by have := hsz.2.1; omega) 0 1 0
    obtain ⟨h2, -⟩ := h1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0 1 0
    dsimp only
    refine (hCOL a 1 Q bs (ts ++ [(0, 1, 0)]) (c + 2) _ b4 _ g s S gb (by omega) hnb.2.1 (by omega) hH.hQ hx1
      (by omega) (by rw [u1e]; simpa using h2) ?_).cast rfl (by simp [u2, u_add]) rfl rfl rfl
    intro hA b5 t3 g3 s3 hI3 hga
    refine (hCOL bb 1 Q bs ts (c + 2 + a.ser.length) rest b5 t3 g3 s3 S gb (by omega) hnb.2.2 (by omega) hH.hQ hx2
      (by omega) (by rw [u1e]; simpa using hI3) ?_).cast rfl (by simp) rfl rfl rfl
    have hP2 := MCp.app (A := ([], true)) hP rfl (GA.nil g)
    have e : c + 2 + a.ser.length + bb.ser.length = c + (Nd.bin op a bb).ser.length := by simp [Nd.ser]; omega
    rw [e]; exact MCp.app hP2 hA hga
  · rw [hla, ite_eq_right (kne (show (w2 true == 0) = false from rfl))] at hR'
    subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)

theorem lvP_len : ∀ (f : Nat) (e : Nd) (pos : Nat), (lvP f e pos).length ≤ e.ser.length
  | 0, e, pos => by have := ser_pos e; cases e <;> simp [lvP] <;> omega
  | f + 1, e, pos => by
    cases e with
    | bin op a b =>
      simp only [lvP]; split
      · simp [Nd.ser]
      · have := lvP_len f a (pos + 2); have := lvP_len f b (pos + 2 + a.ser.length); simp [Nd.ser]; omega
    | _ => simp [lvP]; exact ser_pos _

/-- an OPERATOR TREE: the leaves, the shape rules, COLAT at each leaf -/
theorem m_col_tree {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    {op : Nat} {a bb : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.bin op a bb) Q c rest)
    (hsh : NumSpec.isShift op = false)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.bin op a bb) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.bin op a bb).ser.length) (NumSpec.col (f + 1) ks ws (envOf bs) dd (.bin op a bb))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  have hR' := u42_3 (by rw [hH.tag hxl]; rfl) R hR
  rw [u34_ok hH.hx hxl hH.hnb, show shN (.bin op a bb) = false from hsh,
    ite_eq_right (kne (show (w2 false == 1) = false from rfl))] at hR'
  have hf := hH.hf
  have hV := u16_ok (f := f) (by have := hK.lc.xl; omega) (P := []) (p := y2) (w := y1) hH.hx hf hH.hnb hH.hc
    List.nil_prefix hsc.2.2 hsc.2.1
  have hVl := u16_len x y2 0 y1 (u c) hsc.2.2 hsc.2.1
  rw [show u ([] : Buf).length = (0 : UInt64) from rfl] at hV
  generalize hVe : u16 x y2 0 y1 (u c) = V at hV hVl hR'
  obtain ⟨p, pt, y4, ok⟩ := V
  iota_only at hR' hV
  dsimp only at hVl
  by_cases hok1 : ok = 1
  rotate_left
  · rw [ite_eq_right (by simpa using hok1)] at hR'; subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  subst hok1
  rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at hR'
  obtain ⟨hp, hpt⟩ := hV rfl
  simp only [List.nil_append] at hp hpt
  generalize hls : lvP f (Nd.bin op a bb) c = ls at *
  have hpt' : pt = u ls.length := by rw [hpt, List.length_map]
  subst hpt'
  have hsp := lvP_sp (x := x) (np := np) f (Nd.bin op a bb) c rest hH.hx hH.hnb hH.hc
  rw [hls] at hsp
  have hlen : ls.length ≤ (Nd.bin op a bb).ser.length := by rw [← hls]; exact lvP_len _ _ _
  have hcl := drop_len hH.hx (ser_pos _)
  have hx23 := hK.lc.xl
  have h33 := u33_ok hK.lc (f := f) hI.sb (p := p) hVl.1 16777216 ls [] false b1 y y4 (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := hsp q hq; exact ⟨h1, by omega, h3, h4⟩) hb1 hbl1 (by simp; omega) (by simpa using hp)
      hsc.1 hVl.2
  simp only [List.length_nil, Nat.zero_add] at h33
  generalize hWe : u33 16777216 x d b1 (u (encB bs).length) p 0 (u ls.length) 0 y y4 = W at hR'
  have hW : u33 16777216 x d b1 (u (encB bs).length) p (u 0) (u ls.length) (w2 false) y y4 = W := hWe
  rw [hW] at h33
  obtain ⟨b2, h, y3, y5⟩ := W
  iota_only at hR' h33
  by_cases hh : h = 1
  rotate_left
  · rw [ite_eq_right (by simpa using hh)] at hR'; subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  subst hh
  obtain ⟨hshp, hb2, hbl2, hy3, hy5⟩ := h33 rfl
  simp only at hb2 hbl2 hy3 hy5
  rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at hR'
  have hts := hI.pop.pt.length_le; rw [encT_len] at hts
  have hpl := hp.length_le; simp only [List.length_map] at hpl
  have h43 := u43_ok p hVl.1 16777216 ls.length ts t hpl (by omega) hI.pop.pt
    (by have := hsz.2.1; omega) (by have := hsz.2.1; omega)
  have htk : p.take ls.length = ls.map fun q => u q.2 := by
    have := List.prefix_iff_eq_take.1 hp; rw [List.length_map] at this; exact this.symm
  rw [htk] at h43
  generalize hXe : u43 16777216 t (u ts.length) p (u ls.length) = X at h43 hR'
  obtain ⟨t1, tt1, ok1⟩ := X
  iota_only at hR' h43
  obtain ⟨q1, q2, q3, q4⟩ := h43
  dsimp only at q1 q2 q3 q4
  subst q1 q4
  subst hR'
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  have hI1 : MI b2 bs t1 (ts ++ colat (ls.map fun q => u q.2)) g s S :=
    ⟨hb2, by omega, hI.sb, q2, by have := q3 (2 ^ 41) (by have := hsz.2.1; omega) (by have := hsz.2.1; omega); omega,
      hI.lg, hI.ps, hI.ls⟩
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  rw [ite_eq_right (by simp [hsh]), colL_attach, ← lvP_fst f _ c, hls] at hP
  have hshape : NumSpec.shapeOk f ws (envOf bs) (ls.map Prod.fst) = true := shapeOk_of hshp
  rw [hshape] at hP
  have hP2 := MCp.app (A := ([], true)) hP rfl (GA.nil g)
  have hend : lend c ls = c + (Nd.bin op a bb).ser.length := by rw [← hls]; exact lvP_lend _ _ _ _
  rw [← hend] at hP2
  dsimp only
  have hf1 : 1 ≤ f := by have := ser_pos (Nd.bin op a bb); omega
  have hlt := lvP_lt (f := f - 1) (x := x) hH.hx hH.hnb hH.hc hsh
  rw [show f - 1 + 1 = f by omega, hls] at hlt
  refine m_colats hCOL hH.hQ bs ts S gb ls c b2 t1 g s (fun q hq => ?_) hI1 hP2
  obtain ⟨h1, h2, h3, h4⟩ := hsp q hq
  exact ⟨h1, by have := hlt q hq; omega, h3, h4⟩

/- [NumP14] COL at an if and at a let. -/
theorem u42_4 {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb e : UInt64} {y y1 y2 : Buf}
    (hg : bget x c = 4) (R : R12) (hR : u42 x d b bt t tt c s st gb e y y1 y2 = R) :
    ((if e == 0 then
      (let (b1, z) := u70 x d b bt y y1 c;
       let (mx, z1) := z;
       let (y3, y4) := z1;
       if mx == 0 then
         (b1, (bt, (u27 (u27 (u27 t tt 0 1 0) (tt + 1) 0 1 0) (tt + 2) 2 0 0, (tt + 3, (c + 2, (s, (st, (gb, (1, (y3, (y4, y2)))))))))))
       else u64 b1 t s y3 y4 y2)
     else (b, (bt, (u27 (u27 (u27 t tt 0 1 0) (tt + 1) 0 1 0) (tt + 2) 2 0 0, (tt + 3, (c + 2, (s, (st, (gb, (1, (y, (y1, y2)))))))))))) :
      R12) = R := by
  rw [← hR]; unfold u42; rw [hg]; zeta_only; unfold u65; zeta_only
  rw [ite_eq_right (kne (show ((4 : UInt64) == 3) = false from rfl)), ite_eq_left (keq (show ((4 : UInt64) == 4) = true from rfl))]

theorem w2_eq1 (p : Bool) : (w2 p == 1) = p := by cases p <;> rfl

/-- an IF: the mixIte rule at demand 0; CMP on the condition, COL 1 on both branches -/
theorem m_col_ite {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hCMP : MCMP x d np ks ws f)
    {cm : Nat} {a bb tb eb : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.ite cm a bb tb eb) Q c rest) (hdd : dd < 3)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.ite cm a bb tb eb) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.ite cm a bb tb eb).ser.length)
      (NumSpec.col (f + 1) ks ws (envOf bs) dd (.ite cm a bb tb eb))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  have hx23 := hK.lc.xl
  have hR' := u42_4 (by rw [hH.tag hxl]; rfl) R hR
  have hnb := hH.hnb; simp only [NB] at hnb
  obtain ⟨-, na, nb, nt, ne⟩ := hnb
  have hf := hH.hf; simp [Nd.ser] at hf
  have hx1 : x.drop (c + 2) = a.ser ++ (bb.ser ++ (tb.ser ++ (eb.ser ++ rest))) := by
    have h0 : x.drop c = [4, u cm] ++ (a.ser ++ (bb.ser ++ (tb.ser ++ (eb.ser ++ rest)))) := by
      rw [hH.hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  have hx3 := drop_shift hx2
  have hx4 := drop_shift hx3
  have hcl := drop_len hH.hx (ser_pos _); simp [Nd.ser] at hcl
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  -- the pushed state
  have hgo : ∀ b3 y5 y8 : Buf, encB bs <+: b3 → b3.length < 2 ^ 42 → SC y5 y8 y2 →
      ((b3, (u (encB bs).length, (u27 (u27 (u27 t (u ts.length) 0 1 0) (u ts.length + 1) 0 1 0) (u ts.length + 2) 2 0 0,
      (u ts.length + 3, (u c + 2, (s, (u S.length, (gb, (1, (y5, (y8, y2))))))))))) : R12) = R →
      (!(dd == 0 && NumSpec.mixIte f ws (envOf bs) (.ite cm a bb tb eb))) = true →
      SCR R ∧ GM x d Q R.1 R.2.1 R.2.2.1 R.2.2.2.1 R.2.2.2.2.1 g R.2.2.2.2.2.1 R.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.1 := by
    intro b3 y5 y8 hb3 hbl3 hsc3 h r5; subst h
    refine ⟨hsc3, ?_⟩
    dsimp only
    rw [show u c + 2 = u (c + 2) by rw [u2, u_add]]
    have hP1 := MCp.app hP r5 (GA.nil g)
    have hts := hI.lts; simp at hts
    have hI0 := hI.pop.withb hb3 hbl3
    obtain ⟨k1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 0 1 0
    obtain ⟨k2, l2⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0 1 0
    obtain ⟨k3, -⟩ := k2.pushw (n := u ts.length + 2) (by simp [u2, u_add]) (by have := hsz.2.1; omega) 2 0 0
    refine (hCMP a bb Q bs (ts ++ [(0, 1, 0), (0, 1, 0)]) (c + 2) (tb.ser ++ (eb.ser ++ rest)) b3 _ g s S gb (by omega)
      (by omega) na nb hH.hQ hx1 (by omega) (by simpa using k3) ?_).cast rfl (by simp [u3, u_add]) rfl rfl rfl
    intro hA b4 t4 g4 s4 hI4 hga
    have hP2 := MCp.app hP1 hA hga
    refine (hCOL tb 1 Q bs (ts ++ [(0, 1, 0)]) (c + 2 + a.ser.length + bb.ser.length) (eb.ser ++ rest) b4 t4 g4 s4 S gb
      (by omega) nt (by omega) hH.hQ hx3 (by omega) (by rw [u1e]; simpa using hI4) ?_).cast rfl (by simp) rfl rfl rfl
    intro hB b5 t5 g5 s5 hI5 hgb
    have hP3 := MCp.app hP2 hB hgb
    refine (hCOL eb 1 Q bs ts (c + 2 + a.ser.length + bb.ser.length + tb.ser.length) rest b5 t5 g5 s5 S gb
      (by omega) ne (by omega) hH.hQ hx4 (by omega) (by rw [u1e]; simpa using hI5) ?_).cast rfl (by simp) rfl rfl rfl
    have e : c + 2 + a.ser.length + bb.ser.length + tb.ser.length + eb.ser.length = c + (Nd.ite cm a bb tb eb).ser.length := by
      simp [Nd.ser]; omega
    rw [e]; exact hP3
  by_cases hd0 : dd = 0
  · subst hd0
    rw [ite_eq_left (keq (show (u 0 == 0) = true from rfl))] at hR'
    have hM := u70_ok hK.lc (f := f) hH.hf hH.hnb hH.hx hH.hc hb1 hbl1 hI.sb hsc.1 hsc.2.1
    generalize u70 x d b1 (u (encB bs).length) y y1 (u c) = M at hM hR'
    obtain ⟨b3, mx, y5, y8⟩ := M
    dsimp only at hM hR'
    by_cases hm2 : mx = 2
    · subst hm2; rw [ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    obtain ⟨hm, hb3, hbl3, hy5, hy8⟩ := hM hm2
    cases hX : NumSpec.mixIte f ws (envOf bs) (.ite cm a bb tb eb)
    · rw [hm, hX, ite_eq_left (keq (show (w2 false == 0) = true from rfl))] at hR'
      exact hgo b3 y5 y8 hb3 hbl3 ⟨hy5, hy8, hsc.2.2⟩ hR' (by simp [hX])
    · rw [hm, hX, ite_eq_right (kne (show (w2 true == 0) = false from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  · rw [ite_eq_right (kne (by rw [u0, u_beq (by omega) (by omega)]; simp [hd0]))] at hR'
    exact hgo b1 y y1 hb1 hbl1 hsc hR' (by simp [hd0])

/-- a LET: LETG on the value, BINDM, COL dd on the body, POPM -/
theorem m_col_let {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hLETG : MLETG x d np ks ws f)
    {sl w : Nat} {v bd : Nd} {dd : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64} (hH : CH x d np f (.letE sl w v bd) Q c rest) (hdd : dd < 3)
    (hI : MI b bs t (ts ++ [(0, u dd, 0)]) g s S) (hl : NumSpec.isL f ws (envOf bs) (.letE sl w v bd) = false)
    (hP : MCp x d Q bs ts g S gb (c + (Nd.letE sl w v bd).ser.length)
      (NumSpec.col (f + 1) ks ws (envOf bs) dd (.letE sl w v bd))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_col_nl hK hH.hf hH.hnb hH.hQ hH.hx hH.hc hI hl
  intro b1 hb1 hbl1 hsz y y1 y2 hsc R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u42_5 (by rw [hH.tag hxl]; rfl), NumP.tag1_rd hH.hx hxl (by simp [hdr])] at hR
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at hR
  rw [show u c + 3 = u (c + 3) by rw [u3, u_add]] at hR
  subst hR
  refine ⟨hsc, ?_⟩
  dsimp only
  have hnb := hH.hnb; simp only [NB] at hnb
  obtain ⟨hsl, -, nv, nbd⟩ := hnb
  have hf := hH.hf; simp [Nd.ser] at hf
  have hx1 : x.drop (c + 3) = v.ser ++ (bd.ser ++ rest) := by
    have h0 : x.drop c = [5, u sl, u w] ++ (v.ser ++ (bd.ser ++ rest)) := by rw [hH.hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  rw [col_succ, ite_eq_right (by simp [hl])] at hP; dsimp only at hP
  have hts := hI.lts; simp at hts
  have hI0 := hI.pop.withb hb1 hbl1
  obtain ⟨k1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 5 (u (encB bs).length) 0
  obtain ⟨k2, l2⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0 (u dd) 0
  obtain ⟨k3, l3⟩ := k2.pushw (n := u ts.length + 2) (by simp [u2, u_add]) (by have := hsz.2.1; omega) 6 (u sl) (u (c + 3))
  obtain ⟨k4, -⟩ := k3.pushw (n := u ts.length + 3) (by simp [u3, u_add]) (by have := hsz.2.1; omega) 3 (u sl) 0
  refine (hLETG v sl w Q bs (ts ++ [(5, u (encB bs).length, 0), (0, u dd, 0), (6, u sl, u (c + 3))]) (c + 3)
    (bd.ser ++ rest) b1 _ g s S gb (by omega) nv hsl hH.hQ hx1 (by omega) (by simpa using k4) ?_).cast rfl
    (by simp only [List.length_append, List.length_cons, List.length_nil]; rw [show (4 : UInt64) = u 4 from rfl, u_add])
    rfl rfl rfl
  intro hA b2 t2 g2 s2 hI2 hga
  have hP1 := MCp.app hP hA hga
  refine (m_bindm hK.lc hH.hQ (f := f) (v := v) (pv := c + 3) hsl (by omega) nv hx1 (by omega)
    (ts := ts ++ [(5, u (encB bs).length, 0), (0, u dd, 0)]) (by simpa using hI2) ?_).cast rfl (by simp) rfl rfl rfl
  intro b3 hI3
  have hI3' : MI b3 (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)]) t2 ((ts ++ [(5, u (encB bs).length, 0)]) ++ [(0, u dd, 0)])
      g2 s2 S := by simpa using hI3
  refine (hCOL bd dd Q (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)]) (ts ++ [(5, u (encB bs).length, 0)])
    (c + 3 + v.ser.length) rest b3 t2 g2 s2 S gb (by omega) nbd hdd hH.hQ hx2 (by omega) hI3' ?_).cast rfl
    (by simp) rfl rfl rfl
  intro hB b4 t4 g4 s4 hI4 hgb
  rw [envOf_snoc] at hB hgb
  refine (m_popm hH.hQ (bs0 := bs) (List.prefix_append _ _) hI4 ?_).cast rfl (by simp) rfl rfl rfl
  intro hI5
  have e : c + 3 + v.ser.length + bd.ser.length = c + (Nd.letE sl w v bd).ser.length := by simp [Nd.ser]; omega
  rw [e]
  exact hP1 hB b4 t4 g4 s4 hI5 hgb

/- [NumP15] COL at fuel f + 1 from the four statements at fuel f. -/
theorem m_col_succ {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hLIT : MLIT x d np ks ws f) (hCMP : MCMP x d np ks ws f) (hLETG : MLETG x d np ks ws f) :
    MCOL x d np ks ws (f + 1) := by
  intro e dd Q bs ts c rest b t g s S gb hfe hnb hdd hQ hx hc hI hP
  have hf : e.ser.length ≤ f := by omega
  have hH : CH x d np f e Q c rest := ⟨hf, hnb, hQ, hx, hc⟩
  cases hl : NumSpec.isL f ws (envOf bs) e
  · cases e with
    | const v => exact (m_col_const hf hl).elim
    | loc sl w => exact m_col_loc hK hH hI hl hP
    | bin op a bb =>
      cases hsh : NumSpec.isShift op
      · exact m_col_tree hK hCOL hH hsh hI hl hP
      · exact m_col_shift hK hCOL hH hsh hI hl hP
    | ite cm a bb tb eb => exact m_col_ite hK hCOL hCMP hH hdd hI hl hP
    | letE sl w v bd => exact m_col_let hK hCOL hLETG hH hdd hI hl hP
    | pair cs => exact m_col_pair hK hCOL hH hI hl hP
    | call id cs => exact m_col_call hK hCOL hH hI hl hP
    | prim pn cs => exact m_col_prim hK hCOL hH hI hl hP
    | loop z sv => exact m_col_loop hK hCOL hH hI hl hP
    | cont a => exact m_col_cont hK hCOL hH hI hl hP
  · exact m_col_lit hK hLIT hf hnb hdd hQ hx hc hI hl hP

end NumP

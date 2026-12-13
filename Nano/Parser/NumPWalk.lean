/- Nano/Parser/NumPWalk: LIT, CMP, LETG / LPSEQ, one def's walk (`u48`), bounds on the spec's groups.
(one file for the former NumP16 … NumP19 and NumP25; each part keeps its header, marked [name].) -/
import Nano.Parser.NumPCol
import Nano.Parser.NdSerLen

/- [NumP16] LIT (`litG`: the slots and the arithmetic flag of a literal-only expression). -/
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

theorem u49_1 (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    u49 x d b bt t tt c s st gb 1 a a2 y y1 y2 = u44 x b bt t tt c s st gb y y1 y2 := by
  unfold u49; rw [ite_eq_right (kne (show ((1 : UInt64) == 0) = false from rfl)), ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))]

section
variable {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb : UInt64} {y y1 y2 : Buf}

theorem u44_2 (hg : bget x c = 2) :
    u44 x b bt t tt c s st gb y y1 y2 = (b, (bt, (t, (tt, (c + 3, (u20 s st (bget x (c + 1)), (st + 1, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u44; rw [hg]; zeta_only; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u44_3 (hg : bget x c = 3) :
    u44 x b bt t tt c s st gb y y1 y2 = (b, (bt, (u27 (u27 t tt 1 0 0) (tt + 1) 1 0 0, (tt + 2, (c + 2, (bset s gb 1, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u44; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((3 : UInt64) == 2) = false from rfl)), ite_eq_left (keq (show ((3 : UInt64) == 3) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u44_4 (hg : bget x c = 4) :
    u44 x b bt t tt c s st gb y y1 y2 =
      (b, (bt, (u27 (u27 (u27 t tt 1 0 0) (tt + 1) 1 0 0) (tt + 2) 2 0 0, (tt + 3, (c + 2, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u44; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((4 : UInt64) == 2) = false from rfl)), ite_eq_right (kne (show ((4 : UInt64) == 3) = false from rfl)),
    ite_eq_left (keq (show ((4 : UInt64) == 4) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u44_5 (hg : bget x c = 5) :
    u44 x b bt t tt c s st gb y y1 y2 =
      (b, (bt, (u27 (u27 (u27 (u27 t tt 5 bt 0) (tt + 1) 1 0 0) (tt + 2) 6 (bget x (c + 1)) (c + 3)) (tt + 3) 3 (bget x (c + 1)) 0,
       (tt + 4, (c + 3, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u44; rw [hg]; zeta_only
  rw [ite_eq_right (kne (show ((5 : UInt64) == 2) = false from rfl)), ite_eq_right (kne (show ((5 : UInt64) == 3) = false from rfl)),
    ite_eq_right (kne (show ((5 : UInt64) == 4) = false from rfl)), ite_eq_left (keq (show ((5 : UInt64) == 5) = true from rfl))]
  all_goals (try (unfold u65; rfl))

theorem u44_skip {k : UInt64} (hg : bget x c = k) (h2 : (k == 2) = false) (h3 : (k == 3) = false) (h4 : (k == 4) = false)
    (h5 : (k == 5) = false) :
    u44 x b bt t tt c s st gb y y1 y2 = (b, (bt, (t, (tt, (u15 x c, (s, (st, (gb, ((if u15 x c == 0 then 0 else 1), (y, (y1, y2))))))))))) := by
  unfold u44; rw [hg]; zeta_only
  rw [ite_eq_right (kne h2), ite_eq_right (kne h3), ite_eq_right (kne h4), ite_eq_right (kne h5)]
  all_goals (try (unfold u65; rfl))

theorem u44_sc (h : SC y y1 y2) : SCR (u44 x b bt t tt c s st gb y y1 y2) := by
  unfold u44 u65; zeta_only
  repeat' split
  all_goals exact h

end

/-- LIT entry: the u44 result -/
theorem m_lit_read {x d : Buf} {Q : MO → Prop} (hQ : QM Q) {b bs t ts g s S} {c gb : UInt64}
    (hI : MI b bs t (ts ++ [(1, 0, 0)]) g s S)
    (H : SZ b t g s → ∀ y y1 y2, ∀ R : R12, u44 x b (u (encB bs).length) t (u ts.length) c s (u S.length) gb y y1 y2 = R →
      R.2.2.2.2.2.2.2.2.1 = 1 → GM x d Q R.1 R.2.1 R.2.2.1 R.2.2.2.1 R.2.2.2.2.1 g R.2.2.2.2.2.1 R.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.1) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) c g s (u S.length) gb := by
  apply m_read hQ (Or.inr (Or.inl rfl)) hI
  intro hsz y y1 y2 hsc R hR hok
  subst hR
  rw [u49_1] at hok ⊢
  exact ⟨u44_sc hsc, H hsz y y1 y2 _ rfl hok⟩

/-- the common hypotheses of a LIT case at fuel f + 1 -/
structure LH (x d : Buf) (np : Nat) (f : Nat) (e : Nd) (Q : MO → Prop) (c : Nat) (rest : Buf) : Prop where
  hf : e.ser.length ≤ f + 1
  hnb : NB np e
  hQ : QM Q
  hx : x.drop c = e.ser ++ rest
  hc : 0 < c

/-- LIT at a node that adds nothing (a constant; a node that is not literal-only): skip it -/
theorem m_lit_skip {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} {e : Nd}
    {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S0 : List UInt64} {a0 : Bool} {SL : List UInt64} (hH : LH x d np f e Q c rest)
    (hk2 : ((hdr e).getD 0 0 == 2) = false) (hk3 : ((hdr e).getD 0 0 == 3) = false)
    (hk4 : ((hdr e).getD 0 0 == 4) = false) (hk5 : ((hdr e).getD 0 0 == 5) = false)
    (hsk : NumSpec.litG (f + 1) ks ws (envOf bs) e = (([], false), NumSpec.R.ok))
    (hI : MI b bs t (ts ++ [(1, 0, 0)]) g s (S0 ++ w2 a0 :: SL))
    (hP : MLp x d Q bs ts g S0 a0 SL (c + e.ser.length) (NumSpec.litG (f + 1) ks ws (envOf bs) e)) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u (S0 ++ w2 a0 :: SL).length) (u S0.length) := by
  apply m_lit_read hH.hQ hI
  intro hsz y y1 y2 R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u44_skip (tag_rd hH.hx hxl) hk2 hk3 hk4 hk5] at hR
  rcases u15_ok (by omega) hH.hx hH.hnb with h1 | ⟨h1, -⟩
  · rw [h1] at hR; subst hR; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  have hcl := drop_len hH.hx (ser_pos e)
  have hne : (u (c + e.ser.length) == 0) = false := by
    rw [u0, u_beq (by omega) (by omega)]; exact decide_eq_false (by have := hH.hc; omega)
  rw [h1, ite_eq_right (kne hne)] at hR
  subst hR
  rw [hsk] at hP
  exact (hP rfl b t g s (by simpa using hI.pop) (GA.nil g)).cast rfl rfl rfl (by simp) rfl

/-- LIT at a slot: the slot joins the open group -/
theorem m_lit_loc {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} {sl w : Nat}
    {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S0 : List UInt64} {a0 : Bool} {SL : List UInt64} (hH : LH x d np f (.loc sl w) Q c rest)
    (hI : MI b bs t (ts ++ [(1, 0, 0)]) g s (S0 ++ w2 a0 :: SL))
    (hP : MLp x d Q bs ts g S0 a0 SL (c + (Nd.loc sl w).ser.length) (NumSpec.litG (f + 1) ks ws (envOf bs) (.loc sl w))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u (S0 ++ w2 a0 :: SL).length) (u S0.length) := by
  apply m_lit_read hH.hQ hI
  intro hsz y y1 y2 R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u44_2 (tag_rd hH.hx hxl), NumP.tag1_rd hH.hx hxl (by simp [hdr])] at hR
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at hR
  subst hR
  dsimp only
  rw [litG_succ] at hP; dsimp only at hP
  obtain ⟨h1, -⟩ := hI.pop.spush (by have := hsz.2.2.2; omega) (u sl)
  have e1 : u (S0 ++ w2 a0 :: SL).length + 1 = u (S0 ++ w2 (a0 || false) :: (SL ++ [sl].map u)).length := by
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, u1, u_add]; congr 1
  rw [e1]
  refine (hP rfl b t g _ ?_ (GA.nil g)).cast rfl rfl (by simp [Nd.ser, u3, u_add]) rfl rfl
  simpa using h1

theorem MI.castS {b bs t ts g s S S'} (h : MI b bs t ts g s S) (e : S = S') : MI b bs t ts g s S' := e ▸ h

/-- LIT at an operator: the group does arithmetic; LIT on both operands -/
theorem m_lit_bin {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hLIT : MLIT x d np ks ws f)
    {op : Nat} {a bb : Nd}
    {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S0 : List UInt64} {a0 : Bool} {SL : List UInt64} (hH : LH x d np f (.bin op a bb) Q c rest)
    (hI : MI b bs t (ts ++ [(1, 0, 0)]) g s (S0 ++ w2 a0 :: SL))
    (hP : MLp x d Q bs ts g S0 a0 SL (c + (Nd.bin op a bb).ser.length) (NumSpec.litG (f + 1) ks ws (envOf bs) (.bin op a bb))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u (S0 ++ w2 a0 :: SL).length) (u S0.length) := by
  apply m_lit_read hH.hQ hI
  intro hsz y y1 y2 R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u44_3 (tag_rd hH.hx hxl)] at hR
  subst hR
  dsimp only
  rw [litG_succ] at hP; dsimp only at hP
  have hnb := hH.hnb; simp only [NB] at hnb
  obtain ⟨-, na, nb⟩ := hnb
  have hf := hH.hf; simp [Nd.ser] at hf
  have hx1 : x.drop (c + 2) = a.ser ++ (bb.ser ++ rest) := by
    have h0 : x.drop c = [3, u op] ++ (a.ser ++ (bb.ser ++ rest)) := by rw [hH.hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  have hts := hI.lts; simp at hts
  have hI0 := hI.pop
  have hSl := hI0.ps.length_le
  have hs1 : bset s (u S0.length) 1 = s.set S0.length 1 := bset_u _ (by have := hI0.ls; simp at hSl; omega) _
  have hI1 : MI b bs t ts g (s.set S0.length 1) (S0 ++ w2 true :: SL) :=
    ⟨hI0.pb, hI0.lb, hI0.sb, hI0.pt, hI0.lt, hI0.lg, set_prefix hI0.ps _, by simpa using hI0.ls⟩
  obtain ⟨k1, l1⟩ := hI1.pushw rfl (by have := hsz.2.1; omega) 1 0 0
  obtain ⟨k2, -⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 1 0 0
  rw [hs1]
  refine (hLIT a Q bs (ts ++ [(1, 0, 0)]) (c + 2) (bb.ser ++ rest) b _ g _ S0 true SL (by omega) na hH.hQ hx1 (by omega)
    (by simpa using k2) ?_).cast rfl (by simp [u2, u_add]) (by simp [u2, u_add]) (by simp) rfl
  intro hA b2 t2 g2 s2 hI2 hga
  refine (hLIT bb Q bs ts (c + 2 + a.ser.length) rest b2 t2 g2 s2 S0 _ _ (by omega) nb hH.hQ hx2 (by omega)
    (by simpa using hI2) ?_).cast rfl (by simp) rfl rfl rfl
  intro hB b3 t3 g3 s3 hI3 hgb
  have e : c + 2 + a.ser.length + bb.ser.length = c + (Nd.bin op a bb).ser.length := by simp [Nd.ser]; omega
  rw [e]
  have hS : S0 ++ w2 (true || (NumSpec.litG f ks ws (envOf bs) a).1.2 || (NumSpec.litG f ks ws (envOf bs) bb).1.2) ::
      (SL ++ List.map u (NumSpec.litG f ks ws (envOf bs) a).1.1 ++ List.map u (NumSpec.litG f ks ws (envOf bs) bb).1.1) =
      S0 ++ w2 (a0 || true) :: (SL ++ List.map u ((NumSpec.litG f ks ws (envOf bs) a).1.1 ++
        (NumSpec.litG f ks ws (envOf bs) bb).1.1)) := by simp
  rw [hS] at hI3 ⊢
  exact hP (by simp [NumSpec.R.app, hA, hB]) b3 t3 g3 s3 hI3 (hga.trans hgb)

/-- LIT at an if: CMP on the condition (its own groups), LIT on both branches -/
theorem m_lit_ite {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hLIT : MLIT x d np ks ws f)
    (hCMP : MCMP x d np ks ws f) {cm : Nat} {a bb tb eb : Nd}
    {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S0 : List UInt64} {a0 : Bool} {SL : List UInt64} (hH : LH x d np f (.ite cm a bb tb eb) Q c rest)
    (hI : MI b bs t (ts ++ [(1, 0, 0)]) g s (S0 ++ w2 a0 :: SL))
    (hP : MLp x d Q bs ts g S0 a0 SL (c + (Nd.ite cm a bb tb eb).ser.length)
      (NumSpec.litG (f + 1) ks ws (envOf bs) (.ite cm a bb tb eb))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u (S0 ++ w2 a0 :: SL).length) (u S0.length) := by
  apply m_lit_read hH.hQ hI
  intro hsz y y1 y2 R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u44_4 (tag_rd hH.hx hxl)] at hR
  subst hR
  dsimp only
  rw [litG_succ] at hP; dsimp only at hP
  have hnb := hH.hnb; simp only [NB] at hnb
  obtain ⟨-, na, nb, nt, ne⟩ := hnb
  have hf := hH.hf; simp [Nd.ser] at hf
  have := ser_pos a; have := ser_pos bb; have := ser_pos tb; have := ser_pos eb
  have hx1 : x.drop (c + 2) = a.ser ++ (bb.ser ++ (tb.ser ++ (eb.ser ++ rest))) := by
    have h0 : x.drop c = [4, u cm] ++ (a.ser ++ (bb.ser ++ (tb.ser ++ (eb.ser ++ rest)))) := by
      rw [hH.hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  have hx3 := drop_shift hx2
  have hx4 := drop_shift hx3
  have hts := hI.lts; simp at hts
  have hI0 := hI.pop
  obtain ⟨k1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 1 0 0
  obtain ⟨k2, l2⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 1 0 0
  obtain ⟨k3, -⟩ := k2.pushw (n := u ts.length + 2) (by simp [u2, u_add]) (by have := hsz.2.1; omega) 2 0 0
  refine (hCMP a bb Q bs (ts ++ [(1, 0, 0), (1, 0, 0)]) (c + 2) (tb.ser ++ (eb.ser ++ rest)) b _ g s _ (u S0.length)
    (by omega) (by omega) na nb hH.hQ hx1 (by omega) (by simpa using k3) ?_).cast rfl (by simp [u3, u_add])
    (by simp [u2, u_add]) rfl rfl
  intro hA b2 t2 g2 s2 hI2 hga
  refine (hLIT tb Q bs (ts ++ [(1, 0, 0)]) (c + 2 + a.ser.length + bb.ser.length) (eb.ser ++ rest) b2 t2 g2 s2 S0 a0 SL
    (by omega) nt hH.hQ hx3 (by omega) (by simpa using hI2) ?_).cast rfl (by simp) (by simp) rfl rfl
  intro hB b3 t3 g3 s3 hI3 hgb
  refine (hLIT eb Q bs ts (c + 2 + a.ser.length + bb.ser.length + tb.ser.length) rest b3 t3 g3 s3 S0 _ _
    (by omega) ne hH.hQ hx4 (by omega) (by simpa using hI3) ?_).cast rfl (by simp) rfl rfl rfl
  intro hC b4 t4 g4 s4 hI4 hgc
  have e : c + 2 + a.ser.length + bb.ser.length + tb.ser.length + eb.ser.length =
      c + (Nd.ite cm a bb tb eb).ser.length := by simp [Nd.ser]; omega
  rw [e]
  have hS : ∀ (p q : Bool) (L1 L2 : List Nat), S0 ++ w2 (a0 || p || q) :: (SL ++ List.map u L1 ++ List.map u L2) =
      S0 ++ w2 (a0 || (p || q)) :: (SL ++ List.map u (L1 ++ L2)) := by intro p q L1 L2; simp [Bool.or_assoc]
  rw [hS] at hI4 ⊢
  exact hP (by simp [NumSpec.R.app, hA, hB, hC]) b4 t4 g4 s4 hI4 (hga.trans (hgb.trans hgc))

/-- LIT at a let: LETG on the value, BINDM, LIT on the body, POPM -/
theorem m_lit_let {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hLIT : MLIT x d np ks ws f)
    (hLETG : MLETG x d np ks ws f) {sl w : Nat} {v bd : Nd}
    {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat} {rest b t g s : Buf}
    {S0 : List UInt64} {a0 : Bool} {SL : List UInt64} (hH : LH x d np f (.letE sl w v bd) Q c rest)
    (hI : MI b bs t (ts ++ [(1, 0, 0)]) g s (S0 ++ w2 a0 :: SL))
    (hP : MLp x d Q bs ts g S0 a0 SL (c + (Nd.letE sl w v bd).ser.length)
      (NumSpec.litG (f + 1) ks ws (envOf bs) (.letE sl w v bd))) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u (S0 ++ w2 a0 :: SL).length) (u S0.length) := by
  apply m_lit_read hH.hQ hI
  intro hsz y y1 y2 R hR hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  rw [u44_5 (tag_rd hH.hx hxl), NumP.tag1_rd hH.hx hxl (by simp [hdr])] at hR
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero] at hR
  rw [show u c + 3 = u (c + 3) by rw [u3, u_add]] at hR
  subst hR
  dsimp only
  rw [litG_succ] at hP; dsimp only at hP
  have hnb := hH.hnb; simp only [NB] at hnb
  obtain ⟨hsl, -, nv, nbd⟩ := hnb
  have hf := hH.hf; simp [Nd.ser] at hf
  have := ser_pos v; have := ser_pos bd
  have hx1 : x.drop (c + 3) = v.ser ++ (bd.ser ++ rest) := by
    have h0 : x.drop c = [5, u sl, u w] ++ (v.ser ++ (bd.ser ++ rest)) := by rw [hH.hx]; simp [Nd.ser, toU]
    simpa using drop_shift h0
  have hx2 := drop_shift hx1
  have hts := hI.lts; simp at hts
  have hI0 := hI.pop
  obtain ⟨k1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 5 (u (encB bs).length) 0
  obtain ⟨k2, l2⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 1 0 0
  obtain ⟨k3, l3⟩ := k2.pushw (n := u ts.length + 2) (by simp [u2, u_add]) (by have := hsz.2.1; omega) 6 (u sl) (u (c + 3))
  obtain ⟨k4, -⟩ := k3.pushw (n := u ts.length + 3) (by simp [u3, u_add]) (by have := hsz.2.1; omega) 3 (u sl) 0
  refine (hLETG v sl w Q bs (ts ++ [(5, u (encB bs).length, 0), (1, 0, 0), (6, u sl, u (c + 3))]) (c + 3)
    (bd.ser ++ rest) b _ g s _ (u S0.length) (by omega) nv hsl hH.hQ hx1 (by omega) (by simpa using k4) ?_).cast rfl
    (by simp only [List.length_append, List.length_cons, List.length_nil]; rw [show (4 : UInt64) = u 4 from rfl, u_add])
    rfl rfl rfl
  intro hA b2 t2 g2 s2 hI2 hga
  refine (m_bindm hK.lc hH.hQ (f := f) (v := v) (pv := c + 3) hsl (by omega) nv hx1 (by omega)
    (ts := ts ++ [(5, u (encB bs).length, 0), (1, 0, 0)]) (by simpa using hI2) ?_).cast rfl (by simp) rfl rfl rfl
  intro b3 hI3
  have hI3' : MI b3 (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)]) t2 ((ts ++ [(5, u (encB bs).length, 0)]) ++ [(1, 0, 0)])
      g2 s2 (S0 ++ w2 a0 :: SL) := by simpa using hI3
  refine (hLIT bd Q (bs ++ [(sl, NumSpec.lw f ws (envOf bs) v)]) (ts ++ [(5, u (encB bs).length, 0)])
    (c + 3 + v.ser.length) rest b3 t2 g2 s2 S0 a0 SL (by omega) nbd hH.hQ hx2 (by omega) hI3' ?_).cast rfl
    (by simp) rfl rfl rfl
  intro hB b4 t4 g4 s4 hI4 hgb
  rw [envOf_snoc] at hB hgb hI4 ⊢
  refine (m_popm hH.hQ (bs0 := bs) (List.prefix_append _ _) hI4 ?_).cast rfl (by simp) rfl rfl rfl
  intro hI5
  have e : c + 3 + v.ser.length + bd.ser.length = c + (Nd.letE sl w v bd).ser.length := by simp [Nd.ser]; omega
  rw [e]
  exact hP (by simp [NumSpec.R.app, hA, hB]) b4 t4 g4 s4 hI5 (hga.trans hgb)

theorem m_lit_succ {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hLIT : MLIT x d np ks ws f)
    (hCMP : MCMP x d np ks ws f) (hLETG : MLETG x d np ks ws f) : MLIT x d np ks ws (f + 1) := by
  intro e Q bs ts c rest b t g s S0 a0 SL hf hnb hQ hx hc hI hP
  have hH : LH x d np f e Q c rest := ⟨hf, hnb, hQ, hx, hc⟩
  cases e with
  | const v => exact m_lit_skip hK hH rfl rfl rfl rfl rfl hI hP
  | loc sl w => exact m_lit_loc hK hH hI hP
  | bin op a bb => exact m_lit_bin hK hLIT hH hI hP
  | ite cm a bb tb eb => exact m_lit_ite hK hLIT hCMP hH hI hP
  | letE sl w v bd => exact m_lit_let hK hLIT hLETG hH hI hP
  | pair cs => exact m_lit_skip hK hH rfl rfl rfl rfl rfl hI hP
  | call id cs => exact m_lit_skip hK hH rfl rfl rfl rfl rfl hI hP
  | prim pn cs => exact m_lit_skip hK hH rfl rfl rfl rfl rfl hI hP
  | loop z sv => exact m_lit_skip hK hH rfl rfl rfl rfl rfl hI hP
  | cont a => exact m_lit_skip hK hH rfl rfl rfl rfl rfl hI hP

theorem m_lit_zero {x d : Buf} {np : Nat} {ks ws : List Nat} : MLIT x d np ks ws 0 := by
  intro e _ _ _ _ _ _ _ _ _ _ _ _ hf; have := ser_pos e; omega

/- [NumP17] CMP (`cmpG`: a comparison's operands). -/
theorem u49_2 (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    u49 x d b bt t tt c s st gb 2 a a2 y y1 y2 = u45 x d b bt t tt c s st gb y y1 y2 := by
  unfold u49; rw [ite_eq_right (kne (show ((2 : UInt64) == 0) = false from rfl)), ite_eq_right (kne (show ((2 : UInt64) == 1) = false from rfl)),
    ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))]

theorem u45_eq {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb : UInt64} {y y1 y2 : Buf}
    (R : R12) (hR : u45 x d b bt t tt c s st gb y y1 y2 = R) :
    ((if u15 x c == 0 then u64 b t s y y1 y2
     else
      (let (p1, z) := u16 x y2 0 y1 c;
       let (pt1, z1) := z;
       let (y3, o1) := z1;
       let (p2, z2) := u16 x p1 pt1 y3 (u15 x c);
       let (pt2, z3) := z2;
       let (y4, o2) := z3;
       if o1 == 1 then
         (if o2 == 1 then
           (let (b1, z4) := u33 16777216 x d b bt p2 0 pt2 0 y y4;
            let (h, z5) := z4;
            let (y5, y6) := z5;
            if h == 1 then
              (let (b2, z6) := u32 x d b1 bt y5 y6 c;
               let (la, z7) := z6;
               let (y7, y8) := z7;
               let (b3, z8) := u32 x d b2 bt y7 y8 (u15 x c);
               let (lb, z9) := z8;
               let (y9, y10) := z9;
               if la == 2 then u64 b3 t s y9 y10 p2
               else if lb == 2 then u64 b3 t s y9 y10 p2
               else if (la &&& lb) == 1 then
                 (b3, (bt, (u27 (u27 (u27 t tt 4 0 gb) (tt + 1) 1 0 0) (tt + 2) 1 0 0,
                   (tt + 3, (c, (u20 s st 0, (st + 1, (st, (1, (y9, (y10, p2)))))))))))
               else (b3, (bt, (u27 (u27 t tt 0 1 0) (tt + 1) 0 1 0, (tt + 2, (c, (s, (st, (gb, (1, (y9, (y10, p2))))))))))))
            else u64 b1 t s y5 y6 p2)
          else u64 b t s y y4 p2)
       else u64 b t s y y4 p2)) : R12) = R := by
  rw [← hR]; unfold u45; zeta_only; unfold u65; zeta_only

theorem m_cmp_succ {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hLIT : MLIT x d np ks ws f) : MCMP x d np ks ws (f + 1) := by
  intro a e2 Q bs ts c rest b t g s S gb ha he na ne hQ hx hc hI hP
  apply m_read hQ (Or.inr (Or.inr (Or.inl rfl))) hI
  intro hsz y y1 y2 hsc R0 hR0
  subst hR0
  rw [u49_2]
  generalize hR : u45 x d b (u (encB bs).length) t (u ts.length) (u c) s (u S.length) gb y y1 y2 = R
  intro hok
  have hR' := u45_eq R hR
  have rej : ∀ b' t' s' y' y'' y''' : Buf, u64 b' t' s' y' y'' y''' = R → False := by
    intro b' t' s' y' y'' y''' h; subst h; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  have hx23 := hK.lc.xl
  have hxl : x.length < 2 ^ 62 := by omega
  have hxe := drop_shift hx
  have hcl := drop_len hxe (ser_pos _)
  rcases u15_ok (by omega) hx na with h1 | ⟨h1, -⟩
  · rw [h1, ite_eq_left (keq (show ((0 : UInt64) == 0) = true from rfl))] at hR'; exact (rej _ _ _ _ _ _ hR').elim
  have hpb : (u (c + a.ser.length) == 0) = false := by
    rw [u0, u_beq (by omega) (by omega)]; exact decide_eq_false (by omega)
  rw [h1, ite_eq_right (kne hpb)] at hR'
  have hV1 := u16_ok (f := f) hx23 (P := []) (p := y2) (w := y1) hx (by omega) na hc List.nil_prefix hsc.2.2 hsc.2.1
  have hV1l := u16_len x y2 0 y1 (u c) hsc.2.2 hsc.2.1
  rw [show u ([] : Buf).length = (0 : UInt64) from rfl] at hV1
  generalize hV1e : u16 x y2 0 y1 (u c) = V1 at hV1 hV1l hR'
  obtain ⟨p1, pt1, y3, o1⟩ := V1
  iota_only at hR'
  dsimp only at hV1 hV1l
  generalize hV2e : u16 x p1 pt1 y3 (u (c + a.ser.length)) = V2 at hR'
  have hV2l := u16_len x p1 pt1 y3 (u (c + a.ser.length)) hV1l.1 hV1l.2
  rw [hV2e] at hV2l
  obtain ⟨p2, pt2, y4, o2⟩ := V2
  iota_only at hR'
  dsimp only at hV2l
  by_cases ho1 : o1 = 1
  rotate_left
  · rw [ite_eq_right (by simpa using ho1)] at hR'; exact (rej _ _ _ _ _ _ hR').elim
  subst ho1
  rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at hR'
  obtain ⟨hp1, hpt1⟩ := hV1 rfl
  simp only [List.nil_append] at hp1 hpt1
  subst hpt1
  have hV2 := u16_ok (f := f) hx23 (P := (lvP f a c).map fun q => u q.2) (p := p1) (w := y3) hxe (by omega) ne (by omega)
    hp1 hV1l.1 hV1l.2
  rw [hV2e] at hV2
  dsimp only at hV2
  by_cases ho2 : o2 = 1
  rotate_left
  · rw [ite_eq_right (by simpa using ho2)] at hR'; exact (rej _ _ _ _ _ _ hR').elim
  subst ho2
  rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at hR'
  obtain ⟨hp2, hpt2⟩ := hV2 rfl
  rw [← List.map_append] at hp2 hpt2
  generalize hls : lvP f a c ++ lvP f e2 (c + a.ser.length) = ls at *
  have hpt2' : pt2 = u ls.length := by rw [hpt2, List.length_map]
  subst hpt2'
  have hsp : ∀ q ∈ ls, (∃ r', x.drop q.2 = q.1.ser ++ r') ∧ q.1.ser.length ≤ f ∧ NB np q.1 ∧ 0 < q.2 := by
    rw [← hls]; intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, h3, h4⟩ := lvP_sp f a c _ hx na hc q hq; exact ⟨h1, by omega, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := lvP_sp f e2 _ _ hxe ne (by omega) q hq; exact ⟨h1, by omega, h3, h4⟩
  have hlen : ls.length ≤ a.ser.length + e2.ser.length := by
    rw [← hls, List.length_append]; have := lvP_len f a c; have := lvP_len f e2 (c + a.ser.length); omega
  have hI0 := hI.pop
  have h33 := u33_ok hK.lc (f := f) hI.sb (p := p2) hV2l.1 16777216 ls [] false b y y4 hsp hI.pb (by have := hsz.1; omega)
    (by simp; omega) (by simpa using hp2) hsc.1 hV2l.2
  simp only [List.length_nil, Nat.zero_add] at h33
  generalize hWe : u33 16777216 x d b (u (encB bs).length) p2 0 (u ls.length) 0 y y4 = W at hR'
  have hW : u33 16777216 x d b (u (encB bs).length) p2 (u 0) (u ls.length) (w2 false) y y4 = W := hWe
  rw [hW] at h33
  obtain ⟨b1, h, y5, y6⟩ := W
  iota_only at hR'
  by_cases hh : h = 1
  rotate_left
  · rw [ite_eq_right (by simpa using hh)] at hR'; exact (rej _ _ _ _ _ _ hR').elim
  subst hh
  rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at hR'
  obtain ⟨hshp, hb1, hbl1, hy5, hy6⟩ := h33 rfl
  simp only at hb1 hbl1 hy5 hy6
  have hU1 := u32_ok hK.lc (f := f) (by omega) na hx hc hb1 hbl1 hI.sb hy5 hy6
  generalize hU1e : u32 x d b1 (u (encB bs).length) y5 y6 (u c) = U1 at hU1 hR'
  obtain ⟨b2, la, y7, y8⟩ := U1
  iota_only at hR'
  simp only at hU1
  generalize hU2e : u32 x d b2 (u (encB bs).length) y7 y8 (u (c + a.ser.length)) = U2 at hR'
  obtain ⟨b3, lb, y9, y10⟩ := U2
  iota_only at hR'
  by_cases hla : la = 2
  · subst hla; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at hR'; exact (rej _ _ _ _ _ _ hR').elim
  obtain ⟨ela, hb2, hbl2, hy7, hy8⟩ := hU1 hla
  have hU2 := u32_ok hK.lc (f := f) (by omega) ne hxe (by omega) hb2 hbl2 hI.sb (v := y7) (w := y8) (by omega) (by omega)
  rw [hU2e] at hU2; simp only at hU2
  rw [ite_eq_right (kne (by rw [ela]; exact NumP.w2_ne2 _))] at hR'
  by_cases hlb : lb = 2
  · subst hlb; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at hR'; exact (rej _ _ _ _ _ _ hR').elim
  obtain ⟨elb, hb3, hbl3, hy9, hy10⟩ := hU2 hlb
  rw [ite_eq_right (kne (by rw [elb]; exact NumP.w2_ne2 _)), ela, elb, w2_and, w2_eq1] at hR'
  -- the spec
  rw [cmpG_succ] at hP
  have hsh : NumSpec.shapeOk f ws (envOf bs) (NumSpec.leaves f a ++ NumSpec.leaves f e2) = true := by
    rw [← lvP_fst f a c, ← lvP_fst f e2 (c + a.ser.length), ← List.map_append, hls]; exact shapeOk_of hshp
  rw [hsh] at hP
  have hts := hI.lts; simp at hts
  have hI3 := hI0.withb hb3 hbl3
  have hf := ha
  cases hab : (NumSpec.isL f ws (envOf bs) a && NumSpec.isL f ws (envOf bs) e2)
  · rw [hab, ite_eq_right (by simp)] at hR'
    subst hR'
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    rw [ite_eq_right (by simp [hab])] at hP
    have hP1 := MCp.app (A := ([], true)) hP rfl (GA.nil g)
    dsimp only
    obtain ⟨k1, l1⟩ := hI3.pushw rfl (by have := hsz.2.1; omega) 0 1 0
    obtain ⟨k2, -⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0 1 0
    refine (hCOL a 1 Q bs (ts ++ [(0, 1, 0)]) c (e2.ser ++ rest) b3 _ g s S gb (by omega) na (by omega) hQ hx hc
      (by rw [u1e]; simpa using k2) ?_).cast rfl (by simp [u2, u_add]) rfl rfl rfl
    intro hA b4 t4 g4 s4 hI4 hga
    refine (hCOL e2 1 Q bs ts (c + a.ser.length) rest b4 t4 g4 s4 S gb (by omega) ne (by omega) hQ hxe (by omega)
      (by rw [u1e]; simpa using hI4) ?_).cast rfl (by simp) rfl rfl rfl
    exact MCp.app hP1 hA hga
  · rw [hab, ite_eq_left rfl] at hR'
    subst hR'
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    rw [ite_eq_left (by simp [hab])] at hP
    have hP1 := MCp.app (A := ([], true)) hP rfl (GA.nil g)
    dsimp only
    obtain ⟨k1, l1⟩ := hI3.pushw rfl (by have := hsz.2.1; omega) 4 0 gb
    obtain ⟨k2, l2⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 1 0 0
    obtain ⟨k3, -⟩ := k2.pushw (n := u ts.length + 2) (by simp [u2, u_add]) (by have := hsz.2.1; omega) 1 0 0
    obtain ⟨k4, -⟩ := k3.spush (by have := hsz.2.2.2; omega) (w2 false)
    refine (hLIT a Q bs (ts ++ [(4, 0, gb), (1, 0, 0)]) c (e2.ser ++ rest) b3 _ g _ S false [] (by omega) na hQ hx hc
      (by simpa [w2] using k4) ?_).cast rfl (by simp [u3, u_add]) rfl (by simp [u1, u_add]) rfl
    intro hA b4 t4 g4 s4 hI4 hga
    refine (hLIT e2 Q bs (ts ++ [(4, 0, gb)]) (c + a.ser.length) rest b4 t4 g4 s4 S _ _ (by omega) ne hQ hxe (by omega)
      (by simpa using hI4) ?_).cast rfl (by simp) rfl rfl rfl
    intro hB b5 t5 g5 s5 hI5 hgb
    generalize hLa : NumSpec.litG f ks ws (envOf bs) a = La at *
    generalize hLb : NumSpec.litG f ks ws (envOf bs) e2 = Lb at *
    have hS : S ++ w2 (false || La.1.2 || Lb.1.2) :: ([] ++ List.map u La.1.1 ++ List.map u Lb.1.1) =
        S ++ w2 (La.1.2 || Lb.1.2) :: (La.1.1 ++ Lb.1.1).map u := by simp
    rw [hS] at hI5 ⊢
    have hI5' : MI b5 bs t5 (ts ++ [(4, u 0, gb)]) g5 s5 (S ++ w2 (La.1.2 || Lb.1.2) :: (La.1.1 ++ Lb.1.1).map u) := hI5
    refine (m_close hQ (by omega) hI5' ?_).cast rfl (by simp) rfl rfl rfl
    intro hI6
    refine hP1 (by simp [NumSpec.R.app, hA, hB]) _ _ _ _ hI6 ?_
    obtain ⟨X, hX, rfl⟩ := hga.trans hgb
    refine ⟨X ++ [⟨La.1.1 ++ Lb.1.1, 0, La.1.2 || Lb.1.2⟩], ?_, by simp [encG]⟩
    exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hX)

theorem m_cmp_zero {x d : Buf} {np : Nat} {ks ws : List Nat} : MCMP x d np ks ws 0 := by
  intro a _ _ _ _ _ _ _ _ _ _ _ _ ha; omega

/- [NumP18] LETG (`letG`) and LPSEQ (a tuple value's fields). -/
theorem u49_3 (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    u49 x d b bt t tt c s st gb 3 a a2 y y1 y2 = u46 x d b bt t tt c s st gb a y y1 y2 := by
  unfold u49; rw [ite_eq_right (kne (show ((3 : UInt64) == 0) = false from rfl)), ite_eq_right (kne (show ((3 : UInt64) == 1) = false from rfl)),
    ite_eq_right (kne (show ((3 : UInt64) == 2) = false from rfl)), ite_eq_left (keq (show ((3 : UInt64) == 3) = true from rfl))]

theorem u49_9 (x d b : Buf) (bt : UInt64) (t : Buf) (tt c : UInt64) (s : Buf) (st gb a a2 : UInt64) (y y1 y2 : Buf) :
    u49 x d b bt t tt c s st gb 9 a a2 y y1 y2 = u39 x d b bt t tt c s st gb a a2 y y1 y2 := by
  unfold u49; rw [ite_eq_right (kne (show ((9 : UInt64) == 0) = false from rfl)), ite_eq_right (kne (show ((9 : UInt64) == 1) = false from rfl)),
    ite_eq_right (kne (show ((9 : UInt64) == 2) = false from rfl)), ite_eq_right (kne (show ((9 : UInt64) == 3) = false from rfl)),
    ite_eq_left (keq (show ((9 : UInt64) == 9) = true from rfl))]

section
variable {x d b : Buf} {bt : UInt64} {t : Buf} {tt c : UInt64} {s : Buf} {st gb : UInt64} {y y1 y2 : Buf}

theorem u46_6 {l : UInt64} (hg : bget x c = 6) :
    u46 x d b bt t tt c s st gb l y y1 y2 =
      (b, (bt, (u27 t tt 9 l (bget x (c + 1)), (tt + 1, (c + 2, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u46; unfold u65; zeta_only; rw [hg, ite_eq_left (keq (show ((6 : UInt64) == 6) = true from rfl))]

theorem u46_n {l : UInt64} (hg : (bget x c == 6) = false) (R : R12) (hR : u46 x d b bt t tt c s st gb l y y1 y2 = R) :
    ((let (b1, z) := u32 x d b bt y y1 c;
      let (r, z1) := z;
      let (y3, y4) := z1;
      if r == 2 then u64 b1 t s y3 y4 y2
      else if r == 1 then
        (b1, (bt, (u27 (u27 t tt 4 0 gb) (tt + 1) 1 0 0,
          (tt + 2, (c, (u20 (u20 s st 0) (st + 1) l, (st + 2, (st, (1, (y3, (y4, y2)))))))))))
      else (b1, (bt, (u27 t tt 0 0 0, (tt + 1, (c, (s, (st, (gb, (1, (y3, (y4, y2)))))))))))) : R12) = R := by
  rw [← hR]; unfold u46 u66; unfold u65; zeta_only; rw [ite_eq_right (kne hg)]

theorem u39_0 {l : UInt64} : u39 x d b bt t tt c s st gb l 0 y y1 y2 = (b, (bt, (t, (tt, (c, (s, (st, (gb, (1, (y, (y1, y2))))))))))) := by
  unfold u39; unfold u65; zeta_only; rw [ite_eq_left (keq (show ((0 : UInt64) == 0) = true from rfl))]

theorem u39_s {l k : UInt64} (hk : (k == 0) = false) (R : R12) (hR : u39 x d b bt t tt c s st gb l k y y1 y2 = R) :
    ((let (b1, z) := u32 x d b bt y y1 c;
      let (r, z1) := z;
      let (y3, y4) := z1;
      if r == 2 then u64 b1 (u27 t tt 9 (l + 1) (k - 1)) s y3 y4 y2
      else if r == 1 then
        (b1, (bt, (u27 (u27 (u27 t tt 9 (l + 1) (k - 1)) (tt + 1) 4 0 gb) (tt + 2) 1 0 0,
          (tt + 3, (c, (u20 (u20 s st 0) (st + 1) l, (st + 2, (st, (1, (y3, (y4, y2)))))))))))
      else (b1, (bt, (u27 (u27 t tt 9 (l + 1) (k - 1)) (tt + 1) 0 0 0, (tt + 2, (c, (s, (st, (gb, (1, (y3, (y4, y2)))))))))))) : R12) = R := by
  have e1 : tt + 1 + 1 = tt + 2 := by rw [UInt64.add_assoc]; rfl
  have e2 : tt + 1 + 2 = tt + 3 := by rw [UInt64.add_assoc]; rfl
  rw [← hR]; unfold u39 u66; unfold u65; zeta_only; rw [ite_eq_right (kne hk), e1, e2]

end

/-- a tuple field of a let value -/
def lf (f : Nat) (ks ws : List Nat) (env : List Bool) (sl : Nat) (p : Nd × Nat) : NumSpec.R :=
  if NumSpec.isL f ws env p.1 then
    (⟨(sl + p.2) :: (NumSpec.litG f ks ws env p.1).1.1, 0, (NumSpec.litG f ks ws env p.1).1.2⟩ ::
      (NumSpec.litG f ks ws env p.1).2.1, (NumSpec.litG f ks ws env p.1).2.2)
  else NumSpec.col f ks ws env 0 p.1

def lpL (f : Nat) (ks ws : List Nat) (env : List Bool) (sl : Nat) (cs : List Nd) (i : Nat) : NumSpec.R :=
  (cs.zipIdx i).foldr (fun p r => (lf f ks ws env sl p).app r) NumSpec.R.ok

theorem lp_attach (f : Nat) (ks ws : List Nat) (env : List Bool) (sl : Nat) : ∀ (cs : List Nd) (i : Nat),
    (cs.zipIdx i).attach.foldr (fun ⟨(c, j), _⟩ r =>
        (if NumSpec.isL f ws env c then
          let (ic, rc) := NumSpec.litG f ks ws env c
          (⟨(sl + j) :: ic.1, 0, ic.2⟩ :: rc.1, rc.2)
        else NumSpec.col f ks ws env 0 c).app r) NumSpec.R.ok = lpL f ks ws env sl cs i
  | [], _ => rfl
  | c :: cs, i => by
    have ih := lp_attach f ks ws env sl cs (i + 1)
    simp only [List.zipIdx_cons, List.attach_cons, List.foldr_cons, List.foldr_map, lpL] at ih ⊢
    rw [ih]; rfl

theorem letG_succ (f : Nat) (ks ws : List Nat) (env : List Bool) (sl w : Nat) (v : Nd) :
    NumSpec.letG (f + 1) ks ws env sl w v =
      match v with
      | .pair cs => lpL f ks ws env sl cs 0
      | _ =>
        if NumSpec.isL f ws env v then
          (⟨sl :: (NumSpec.litG f ks ws env v).1.1, 0, (NumSpec.litG f ks ws env v).1.2⟩ :: (NumSpec.litG f ks ws env v).2.1,
            (NumSpec.litG f ks ws env v).2.2)
        else NumSpec.col f ks ws env 0 v := by
  cases v with
  | pair cs => exact lp_attach f ks ws env sl cs 0
  | _ => rfl

theorem lpL_cons (f : Nat) (ks ws : List Nat) (env : List Bool) (sl : Nat) (c : Nd) (cs : List Nd) (i : Nat) :
    lpL f ks ws env sl (c :: cs) i = (lf f ks ws env sl (c, i)).app (lpL f ks ws env sl cs (i + 1)) := rfl

/-- LPSEQ over the fields cs (slot sl + i for the first) -/
theorem m_lpseq {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hLIT : MLIT x d np ks ws f) {Q : MO → Prop} (hQ : QM Q) (bs : List (Nat × List Bool)) (sl : Nat) (S : List UInt64)
    (gb : UInt64) : ∀ (cs : List Nd) (i : Nat) (ts : List T3) (c : Nat) (rest b t g s : Buf),
    (∀ e ∈ cs, e.ser.length + 1 ≤ f) → (∀ e ∈ cs, NB np e) → x.drop c = serL cs ++ rest → 0 < c → cs.length < 2 ^ 32 →
    MI b bs t (ts ++ [(9, u (sl + i), u cs.length)]) g s S →
    MCp x d Q bs ts g S gb (c + (serL cs).length) (lpL f ks ws (envOf bs) sl cs i) →
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb
  | [], i, ts, c, rest, b, t, g, s, _, _, _, _, _, hI, hP => by
    apply m_read hQ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hI
    intro hsz y y1 y2 hsc R0 hR0
    subst hR0
    rw [u49_9, show u ([] : List Nd).length = 0 from rfl, u39_0]
    intro _
    refine ⟨hsc, ?_⟩
    exact (hP rfl b t g s hI.pop (GA.nil g)).cast rfl rfl (by simp [serL]) rfl rfl
  | e :: cs, i, ts, c, rest, b, t, g, s, hf, hnb, hx, hc, hl, hI, hP => by
    apply m_read hQ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hI
    intro hsz y y1 y2 hsc R0 hR0
    subst hR0
    rw [u49_9]
    simp only [List.length_cons] at hl
    have hk0 : (u (e :: cs).length == 0) = false := by
      rw [u0, u_beq (by simp; omega) (by omega)]; simp
    generalize hR : u39 x d b (u (encB bs).length) t (u ts.length) (u c) s (u S.length) gb (u (sl + i)) (u (e :: cs).length) y y1 y2 = R
    intro hok
    have hR' := u39_s hk0 R hR
    rw [show u (sl + i) + 1 = u (sl + (i + 1)) by rw [u1, u_add, Nat.add_assoc],
      show u (e :: cs).length - 1 = u cs.length from upred _ (by simp; omega)] at hR'
    have hx' : x.drop c = e.ser ++ (serL cs ++ rest) := by rw [hx]; simp [serL]
    have hx2 := drop_shift hx'
    have hfe := hf e (by simp)
    have hne := hnb e (by simp)
    have hU := u32_ok hK.lc (f := f) (by omega) hne hx' hc hI.pb (by have := hsz.1; omega) hI.sb hsc.1 hsc.2.1
    generalize hUe : u32 x d b (u (encB bs).length) y y1 (u c) = U at hU hR'
    obtain ⟨b1, r, y3, y4⟩ := U
    iota_only at hR'
    simp only at hU
    by_cases hr2 : r = 2
    · subst hr2; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at hR'
      subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
    obtain ⟨er, hb1, hbl1, hy3, hy4⟩ := hU hr2
    subst er
    rw [ite_eq_right (kne (NumP.w2_ne2 _))] at hR'
    rw [lpL_cons] at hP
    have hts := hI.lts; simp at hts
    have hI0 := hI.pop.withb hb1 hbl1
    obtain ⟨k1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 9 (u (sl + (i + 1))) (u cs.length)
    have hrec : ∀ (b2 t2 g2 s2 : Buf), MI b2 bs t2 (ts ++ [(9, u (sl + (i + 1)), u cs.length)]) g2 s2 S →
        (lf f ks ws (envOf bs) sl (e, i)).2 = true → GA g g2 (lf f ks ws (envOf bs) sl (e, i)).1 →
        GM x d Q b2 (u (encB bs).length) t2 (u (ts.length + 1)) (u (c + e.ser.length)) g2 s2 (u S.length) gb := by
      intro b2 t2 g2 s2 hI2 hA hga
      refine (m_lpseq hK hCOL hLIT hQ bs sl S gb cs (i + 1) ts (c + e.ser.length) rest b2 t2 g2 s2
        (fun e he => hf e (by simp [he])) (fun e he => hnb e (by simp [he])) hx2 (by omega) (by omega) hI2 ?_)
      have := MCp.app hP hA hga
      simpa [serL, Nat.add_assoc] using this
    cases hle : NumSpec.isL f ws (envOf bs) e
    · rw [hle, ite_eq_right (kne (show (w2 false == 1) = false from rfl))] at hR'
      subst hR'
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hsc.2.2⟩, ?_⟩
      dsimp only
      obtain ⟨k2, -⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 0 0 0
      refine (hCOL e 0 Q bs (ts ++ [(9, u (sl + (i + 1)), u cs.length)]) c (serL cs ++ rest) b1 _ g s S gb hfe hne
        (by omega) hQ hx' hc (by rw [← u0]; simpa using k2) ?_).cast rfl (by simp [u2, u_add]) rfl rfl rfl
      intro hA b2 t2 g2 s2 hI2 hga
      have hlf : lf f ks ws (envOf bs) sl (e, i) = NumSpec.col f ks ws (envOf bs) 0 e := by simp [lf, hle]
      exact (hrec b2 t2 g2 s2 (by simpa using hI2) (by rw [hlf]; exact hA) (by rw [hlf]; exact hga)).cast rfl
        (by simp) rfl rfl rfl
    · rw [hle, ite_eq_left (keq (show (w2 true == 1) = true from rfl))] at hR'
      subst hR'
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hsc.2.2⟩, ?_⟩
      dsimp only
      obtain ⟨k2, l2⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 4 0 gb
      obtain ⟨k3, -⟩ := k2.pushw (n := u ts.length + 2) (by simp [u2, u_add]) (by have := hsz.2.1; omega) 1 0 0
      obtain ⟨k4, l4⟩ := k3.spush (by have := hsz.2.2.2; omega) (w2 false)
      obtain ⟨k5, -⟩ := k4.spush (by have := hsz.2.2.2; omega) (u (sl + i))
      have e1 : u S.length + 1 = u (S ++ [w2 false]).length := by simp [u1, u_add]
      rw [e1]
      refine (hLIT e Q bs (ts ++ [(9, u (sl + (i + 1)), u cs.length), (4, 0, gb)]) c (serL cs ++ rest) b1 _ g _ S false
        [u (sl + i)] (by omega) hne hQ hx' hc (by simpa [w2] using k5) ?_).cast rfl (by simp [u3, u_add])
        rfl (by simp [u2, u_add]) (by simp)
      intro hA b2 t2 g2 s2 hI2 hga
      generalize hL : NumSpec.litG f ks ws (envOf bs) e = L at *
      have hS : S ++ w2 (false || L.1.2) :: ([u (sl + i)] ++ L.1.1.map u) = S ++ w2 L.1.2 :: ((sl + i) :: L.1.1).map u := by
        simp
      rw [hS] at hI2 ⊢
      have hI2' : MI b2 bs t2 ((ts ++ [(9, u (sl + (i + 1)), u cs.length)]) ++ [(4, u 0, gb)]) g2 s2
          (S ++ w2 L.1.2 :: ((sl + i) :: L.1.1).map u) := by rw [← u0]; simpa using hI2
      refine (m_close hQ (by omega) hI2' ?_).cast rfl (by simp) rfl rfl rfl
      intro hI3
      have hlf : lf f ks ws (envOf bs) sl (e, i) = (⟨(sl + i) :: L.1.1, 0, L.1.2⟩ :: L.2.1, L.2.2) := by
        simp [lf, hle, hL]
      refine (hrec _ _ _ _ (by simpa using hI3) (by rw [hlf]; exact hA) ?_).cast rfl (by simp) rfl rfl rfl
      rw [hlf]
      obtain ⟨X, hX, rfl⟩ := hga
      refine ⟨X ++ [⟨(sl + i) :: L.1.1, 0, L.1.2⟩], ?_, by simp [encG]⟩
      exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hX)

/-- LETG at a value that is not a tuple -/
theorem m_letg_np {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hLIT : MLIT x d np ks ws f) {v : Nd} {sl : Nat} {Q : MO → Prop} {bs : List (Nat × List Bool)} {ts : List T3} {c : Nat}
    {rest b t g s : Buf} {S : List UInt64} {gb : UInt64}
    (hv : v.ser.length + 2 ≤ f + 1) (nv : NB np v) (hQ : QM Q) (hx : x.drop c = v.ser ++ rest) (hc : 0 < c)
    (hg : ((hdr v).getD 0 0 == 6) = false)
    (hI : MI b bs t (ts ++ [(3, u sl, 0)]) g s S)
    (hP : MCp x d Q bs ts g S gb (c + v.ser.length)
      (if NumSpec.isL f ws (envOf bs) v then
          (⟨sl :: (NumSpec.litG f ks ws (envOf bs) v).1.1, 0, (NumSpec.litG f ks ws (envOf bs) v).1.2⟩ ::
            (NumSpec.litG f ks ws (envOf bs) v).2.1, (NumSpec.litG f ks ws (envOf bs) v).2.2)
        else NumSpec.col f ks ws (envOf bs) 0 v)) :
    GM x d Q b (u (encB bs).length) t (u (ts.length + 1)) (u c) g s (u S.length) gb := by
  apply m_read hQ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hI
  intro hsz y y1 y2 hsc R0 hR0
  subst hR0
  rw [u49_3]
  generalize hR : u46 x d b (u (encB bs).length) t (u ts.length) (u c) s (u S.length) gb (u sl) y y1 y2 = R
  intro hok
  have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
  have hR' := u46_n (by rw [tag_rd hx hxl]; exact hg) R hR
  have hU := u32_ok hK.lc (f := f) (by omega) nv hx hc hI.pb (by have := hsz.1; omega) hI.sb hsc.1 hsc.2.1
  generalize hUe : u32 x d b (u (encB bs).length) y y1 (u c) = U at hU hR'
  obtain ⟨b1, r, y3, y4⟩ := U
  iota_only at hR'
  simp only at hU
  by_cases hr2 : r = 2
  · subst hr2; rw [ite_eq_left (keq (show ((2 : UInt64) == 2) = true from rfl))] at hR'
    subst hR'; exact absurd hok (show (0 : UInt64) ≠ 1 by decide)
  obtain ⟨er, hb1, hbl1, hy3, hy4⟩ := hU hr2
  subst er
  rw [ite_eq_right (kne (NumP.w2_ne2 _))] at hR'
  have hts := hI.lts; simp at hts
  have hI0 := hI.pop.withb hb1 hbl1
  cases hle : NumSpec.isL f ws (envOf bs) v
  · rw [hle, ite_eq_right (kne (show (w2 false == 1) = false from rfl))] at hR'
    subst hR'
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hsc.2.2⟩, ?_⟩
    dsimp only
    rw [hle] at hP
    obtain ⟨k1, -⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 0 0 0
    exact (hCOL v 0 Q bs ts c rest b1 _ g s S gb (by omega) nv (by omega) hQ hx hc (by rw [← u0]; simpa using k1)
      hP).cast rfl (by simp [u1, u_add]) rfl rfl rfl
  · rw [hle, ite_eq_left (keq (show (w2 true == 1) = true from rfl))] at hR'
    subst hR'
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hsc.2.2⟩, ?_⟩
    dsimp only
    rw [hle] at hP
    obtain ⟨k1, l1⟩ := hI0.pushw rfl (by have := hsz.2.1; omega) 4 0 gb
    obtain ⟨k2, -⟩ := k1.pushw (n := u ts.length + 1) (by simp [u1, u_add]) (by have := hsz.2.1; omega) 1 0 0
    obtain ⟨k3, l3⟩ := k2.spush (by have := hsz.2.2.2; omega) (w2 false)
    obtain ⟨k4, -⟩ := k3.spush (by have := hsz.2.2.2; omega) (u sl)
    have e1 : u S.length + 1 = u (S ++ [w2 false]).length := by simp [u1, u_add]
    rw [e1]
    refine (hLIT v Q bs (ts ++ [(4, 0, gb)]) c rest b1 _ g _ S false [u sl] (by omega) nv hQ hx hc
      (by simpa [w2] using k4) ?_).cast rfl (by simp [u2, u_add]) rfl (by simp [u2, u_add]) (by simp)
    intro hA b2 t2 g2 s2 hI2 hga
    generalize hL : NumSpec.litG f ks ws (envOf bs) v = L at *
    have hS : S ++ w2 (false || L.1.2) :: ([u sl] ++ L.1.1.map u) = S ++ w2 L.1.2 :: (sl :: L.1.1).map u := by simp
    rw [hS] at hI2 ⊢
    have hI2' : MI b2 bs t2 (ts ++ [(4, u 0, gb)]) g2 s2 (S ++ w2 L.1.2 :: (sl :: L.1.1).map u) := by
      rw [← u0]; simpa using hI2
    refine (m_close hQ (by omega) hI2' ?_).cast rfl (by simp) rfl rfl rfl
    intro hI3
    refine hP hA _ _ _ _ hI3 ?_
    obtain ⟨X, hX, rfl⟩ := hga
    refine ⟨X ++ [⟨sl :: L.1.1, 0, L.1.2⟩], ?_, by simp [encG]⟩
    exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hX)

theorem m_letg_succ {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {f : Nat} (hCOL : MCOL x d np ks ws f)
    (hLIT : MLIT x d np ks ws f) : MLETG x d np ks ws (f + 1) := by
  intro v sl w Q bs ts c rest b t g s S gb hv nv hsl hQ hx hc hI hP
  rw [letG_succ] at hP
  cases v with
  | pair cs =>
    apply m_read hQ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hI
    intro hsz y y1 y2 hsc R0 hR0
    subst hR0
    have hxl : x.length < 2 ^ 62 := by have := hK.lc.xl; omega
    rw [u49_3, u46_6 (tag_rd hx hxl), NumP.tag1_rd hx hxl (by simp [hdr])]
    simp only [hdr, List.getD_cons_succ, List.getD_cons_zero]
    intro _
    refine ⟨hsc, ?_⟩
    simp only [NB] at nv
    have hf := hv; simp [Nd.ser] at hf
    have hx1 : x.drop (c + 2) = serL cs ++ rest :=
      drop_hdr (hd := [6, u cs.length]) rfl (by rw [hx]; simp [Nd.ser, toU])
    have hts := hI.lts; simp at hts
    obtain ⟨k1, -⟩ := hI.pop.pushw rfl (by have := hsz.2.1; omega) 9 (u sl) (u cs.length)
    refine (m_lpseq hK hCOL hLIT hQ bs sl S gb cs 0 ts (c + 2) rest b _ g s
      (fun e he => by have := serL_mem_len he; omega) ((nbl_iff cs).1 nv.2) hx1 (by omega) nv.1 (by simpa using k1)
      ?_).cast rfl (by simp [u1, u_add]) (by simp [u2, u_add]) rfl rfl
    have e : c + 2 + (serL cs).length = c + (Nd.pair cs).ser.length := by simp [Nd.ser]; omega
    rw [e]; exact hP
  | const v => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | loc a b' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | bin op a b' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | ite cm a b' t' e' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | letE a b' c' d' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | call a b' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | prim a b' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | loop a b' => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP
  | cont a => exact m_letg_np hK hCOL hLIT hv nv hQ hx hc rfl hI hP

theorem m_letg_zero {x d : Buf} {np : Nat} {ks ws : List Nat} : MLETG x d np ks ws 0 := by
  intro v _ _ _ _ _ _ _ _ _ _ _ _ _ hv; omega

theorem m_col_zero {x d : Buf} {np : Nat} {ks ws : List Nat} : MCOL x d np ks ws 0 := by
  intro e _ _ _ _ _ _ _ _ _ _ _ hf; omega

/-- **the main walk**: COL, LIT, CMP, LETG at every fuel -/
theorem m_all {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) : ∀ f,
    MCOL x d np ks ws f ∧ MLIT x d np ks ws f ∧ MCMP x d np ks ws f ∧ MLETG x d np ks ws f
  | 0 => ⟨m_col_zero, m_lit_zero, m_cmp_zero, m_letg_zero⟩
  | f + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := m_all hK f
    exact ⟨m_col_succ hK h1 h2 h3 h4, m_lit_succ hK h2 h3 h4, m_cmp_succ hK h1 h2, m_letg_succ hK h1 h2⟩

/- [NumP19] one def's walk (`u48`): the groups buffer is a permutation of `col`'s groups. -/
/-- the buffers between defs: sizes -/
structure BI (b t g s y y1 y2 : Buf) : Prop where
  lb : b.length < 2 ^ 44
  lt : t.length < 2 ^ 42
  lg : g.length < 2 ^ 42
  ls : s.length < 2 ^ 42
  sc : SC y y1 y2

/-- what the walk of a body returns (g0: the groups buffer before it) -/
def WQ (g0 : Buf) (gs : List NumSpec.G) (sh : Bool) (e : UInt64) (r : MO) : Prop :=
  r.2.2.1 = 1 → r.2.1 = e ∧ sh = true ∧ ∃ X, X.Perm gs ∧ r.1 = g0 ++ encG X ∧
    BI r.2.2.2.1 r.2.2.2.2.1 r.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2

theorem u40_walk {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {body : Nd} {rest : Buf} {i : Nat}
    (hx : x.drop i = body.ser ++ rest) (hi : 0 < i) (hnb : NB np body) (hf : body.ser.length + 1 ≤ 2 ^ 24)
    {b t g s y y1 y2 : Buf} (hB : BI b t g s y y1 y2) :
    WQ g (NumSpec.col (2 ^ 24) ks ws [] 1 body).1 (NumSpec.col (2 ^ 24) ks ws [] 1 body).2 (u (i + body.ser.length))
      (u40 16777216 x d b 0 (u27 t 0 0 1 0) 1 (u i) g s 0 0 y y1 y2) := by
  have hQ : QM (WQ g (NumSpec.col (2 ^ 24) ks ws [] 1 body).1 (NumSpec.col (2 ^ 24) ks ws [] 1 body).2
      (u (i + body.ser.length))) := fun r h h1 => absurd h1 h
  have hu := u27_ok (ts := []) (t := t) (by simp [encT]) (by have := hB.lt; omega) (by simp) 0 1 0
  have hI : MI b [] (u27 t 0 0 1 0) ([] ++ [(0, u 1, 0)]) g s [] :=
    ⟨by simp [encB], hB.lb, by simp, hu.1, by have h2 : (u27 t 0 0 1 0).length ≤ max t.length 3 := hu.2; have := hB.lt; omega,
      hB.lg, by simp, hB.ls⟩
  have hG := (m_all hK (2 ^ 24)).1 body 1 _ [] [] i rest b (u27 t 0 0 1 0) g s [] 0 hf hnb (by omega) hQ hx hi hI
    (by
      intro hsh b' t' g' s' hI' hga y' y1' y2' hsc n
      cases n with
      | zero => exact hQ _ (show u 0 ≠ 1 by decide)
      | succ n =>
        rw [u40_unf, ite_eq_left (keq (show (u ([] : List T3).length == 0) = true from rfl))]
        intro _
        obtain ⟨X, hX, rfl⟩ := hga
        exact ⟨rfl, hsh, X, hX, rfl, ⟨hI'.lb, by have := hI'.lt; omega, hI'.lg, hI'.ls, hsc⟩⟩)
  exact hG y y1 y2 hB.sc 16777216

theorem u48_ok {x d : Buf} {np : Nat} {ks ws : List Nat} (hK : LK x d ks ws) {body : Nd} {rest : Buf} {i : Nat}
    (hx : x.drop i = body.ser ++ rest) (hi : 0 < i) (hnb : NB np body) (hf : body.ser.length + 1 ≤ 2 ^ 24) (nn : UInt64)
    {b t g s y y1 y2 : Buf} (hB : BI b t g s y y1 y2) {A : List NumSpec.G} (hgA : g = encG A) :
    (u48 x d (u i) nn b t g s y y1 y2).2.2.2.2.2.2.1 = 1 → (u48 x d (u i) nn b t g s y y1 y2).1 = u (i + body.ser.length) ∧
      (NumSpec.col (2 ^ 24) ks ws [] 1 body).2 = true ∧
      ∃ X f h, X.Perm (NumSpec.col (2 ^ 24) ks ws [] 1 body).1 ∧ (encG A ++ encG X).length < 2 ^ 42 ∧
        f.length < 2 ^ 62 ∧ h.length < 2 ^ 62 ∧
        (u48 x d (u i) nn b t g s y y1 y2).2.2.2.2.2.2 = u50 (encG A ++ encG X) (bsize (encG A)) nn f h ∧
        (u48 x d (u i) nn b t g s y y1 y2).2.1 = encG A ++ encG X ∧
        (u48 x d (u i) nn b t g s y y1 y2).2.2.1.length < 2 ^ 44 ∧
        (u48 x d (u i) nn b t g s y y1 y2).2.2.2.1.length < 2 ^ 42 ∧
        (u48 x d (u i) nn b t g s y y1 y2).2.2.2.2.1.length < 2 ^ 42 ∧
        (u48 x d (u i) nn b t g s y y1 y2).2.2.2.2.2.1.length < 2 ^ 62 := by
  have hW := u40_walk hK hx hi hnb hf hB
  unfold u48
  zeta_only
  subst hgA
  generalize u40 16777216 x d b 0 (u27 t 0 0 1 0) 1 (u i) (encG A) s 0 0 y y1 y2 = W at hW ⊢
  obtain ⟨g1, e, ok, b1, t1, s1, y3, y4, y5⟩ := W
  iota_only
  by_cases hok : ok = 1
  · subst hok
    obtain ⟨h1, h2, X, hX, h3, hB1⟩ := hW rfl
    simp only at h1 h3 hB1
    subst h3
    rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))]
    intro _
    exact ⟨h1, h2, X, y3, y4, hX, hB1.lg, hB1.sc.1, hB1.sc.2.1, rfl, rfl, hB1.lb, hB1.lt, hB1.ls, hB1.sc.2.2⟩
  · rw [ite_eq_right (by simpa using hok)]
    intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)

/- [NumP25] bounds on the spec's groups (demands below 3, slots below 2^33). -/
def GB (gs : List NumSpec.G) : Prop := ∀ G ∈ gs, G.d < 3 ∧ ∀ v ∈ G.vs, v < 2 ^ 33

theorem GB.app {a b : NumSpec.R} (ha : GB a.1) (hb : GB b.1) : GB (a.app b).1 := by
  intro G hG; simp only [NumSpec.R.app, List.mem_append] at hG
  rcases hG with hG | hG
  · exact ha G hG
  · exact hb G hG

theorem GB.nil : GB ([] : List NumSpec.G) := by intro G hG; simp at hG

theorem GB.cons {G : NumSpec.G} {gs : List NumSpec.G} (h1 : G.d < 3) (h2 : ∀ v ∈ G.vs, v < 2 ^ 33) (h : GB gs) :
    GB (G :: gs) := by
  intro G' hG'; simp at hG'; rcases hG' with rfl | hG'
  · exact ⟨h1, h2⟩
  · exact h G' hG'

theorem colL_gb (f : Nat) (ks ws : List Nat) (env : List Bool) : ∀ (cs : List Nd),
    (∀ c ∈ cs, GB (NumSpec.col f ks ws env 1 c).1) → GB (colL f ks ws env cs).1
  | [], _ => GB.nil
  | c :: cs, h => GB.app (h c (by simp)) (colL_gb f ks ws env cs (fun c hc => h c (by simp [hc])))

theorem leaves_nb {np : Nat} : ∀ (f : Nat) (e : Nd), NB np e → ∀ l ∈ NumSpec.leaves f e, NB np l
  | 0, e, h, l, hl => by cases e <;> simp [NumSpec.leaves] at hl <;> subst hl <;> exact h
  | f + 1, e, h, l, hl => by
    cases e with
    | bin op a b =>
      simp only [NumSpec.leaves] at hl
      split at hl
      · simp at hl; subst hl; exact h
      · obtain ⟨-, ha, hb⟩ := h
        rcases List.mem_append.1 hl with hl | hl
        · exact leaves_nb f a ha l hl
        · exact leaves_nb f b hb l hl
    | _ => simp [NumSpec.leaves] at hl; subst hl; exact h

/-- the bounds at fuel f -/
def SB (np : Nat) (f : Nat) : Prop :=
  ∀ (e : Nd) (ks ws : List Nat) (env : List Bool), NB np e →
    (∀ dd, dd < 3 → GB (NumSpec.col f ks ws env dd e).1) ∧
    (∀ v ∈ (NumSpec.litG f ks ws env e).1.1, v < 2 ^ 32) ∧ GB (NumSpec.litG f ks ws env e).2.1 ∧
    (∀ sl w, sl < 2 ^ 32 → GB (NumSpec.letG f ks ws env sl w e).1) ∧
    (∀ b, NB np b → GB (NumSpec.cmpG f ks ws env e b).1)

theorem sb_zero (np : Nat) : SB np 0 := by
  intro e ks ws env _
  refine ⟨fun dd _ => ?_, ?_, ?_, fun sl w _ => ?_, fun b _ => ?_⟩ <;>
    simp [NumSpec.col, NumSpec.litG, NumSpec.letG, NumSpec.cmpG, GB]

theorem lpL_gb {np f : Nat} (ih : SB np f) (ks ws : List Nat) (env : List Bool) (sl : Nat) (hsl : sl < 2 ^ 32) :
    ∀ (cs : List Nd) (i : Nat), i + cs.length ≤ 2 ^ 32 → (∀ c ∈ cs, NB np c) → GB (lpL f ks ws env sl cs i).1
  | [], _, _, _ => GB.nil
  | c :: cs, i, hi, hc => by
    rw [lpL_cons]
    refine GB.app ?_ (lpL_gb ih ks ws env sl hsl cs (i + 1) (by simp at hi; omega) (fun c' h => hc c' (by simp [h])))
    obtain ⟨h1, h2, h3, -, -⟩ := ih c ks ws env (hc c (by simp))
    unfold lf
    split
    · refine GB.cons (by simp) ?_ h3
      intro v hv; simp at hv; rcases hv with rfl | hv
      · simp at hi; omega
      · have := h2 v hv; omega
    · exact h1 0 (by omega)

theorem call_gb {np f : Nat} (ih : SB np f) (ks ws : List Nat) (env : List Bool) (id : Nat) (as : List Nd)
    (has : ∀ c ∈ as, NB np c) :
    GB (as.zipIdx.attach.foldr (fun ⟨(a, i), _⟩ r =>
        (NumSpec.col f ks ws env (if ks.getD id 0 == 1 && i == 0 then 2 else 1) a).app r) NumSpec.R.ok).1 := by
  cases as with
  | nil => exact GB.nil
  | cons a as =>
    rw [call_spec]
    refine GB.app ((ih a ks ws env (has a (by simp))).1 _ (by split <;> omega)) ?_
    exact colL_gb f ks ws env as (fun c hc => (ih c ks ws env (has c (by simp [hc]))).1 1 (by omega))

theorem sb_succ {np f : Nat} (ih : SB np f) : SB np (f + 1) := by
  intro e ks ws env hnb
  have hcol : ∀ c, NB np c → ∀ env', GB (NumSpec.col f ks ws env' 1 c).1 := fun c hc env' =>
    (ih c ks ws env' hc).1 1 (by omega)
  -- litG
  have hlit : (∀ v ∈ (NumSpec.litG (f + 1) ks ws env e).1.1, v < 2 ^ 32) ∧ GB (NumSpec.litG (f + 1) ks ws env e).2.1 := by
    rw [litG_succ]
    cases e with
    | loc sl w => exact ⟨by simp; exact hnb.1, GB.nil⟩
    | bin op a b =>
      obtain ⟨-, na, nb⟩ := hnb
      obtain ⟨-, a2, a3, -, -⟩ := ih a ks ws env na
      obtain ⟨-, b2, b3, -, -⟩ := ih b ks ws env nb
      refine ⟨?_, GB.app a3 b3⟩
      intro v hv; simp at hv; rcases hv with hv | hv
      · exact a2 v hv
      · exact b2 v hv
    | ite cm a b t e =>
      obtain ⟨-, na, nb, nt, ne⟩ := hnb
      obtain ⟨-, -, -, -, a5⟩ := ih a ks ws env na
      obtain ⟨-, t2, t3, -, -⟩ := ih t ks ws env nt
      obtain ⟨-, e2, e3, -, -⟩ := ih e ks ws env ne
      refine ⟨?_, GB.app (a5 b nb) (GB.app t3 e3)⟩
      intro v hv; simp at hv; rcases hv with hv | hv
      · exact t2 v hv
      · exact e2 v hv
    | letE sl w v b =>
      obtain ⟨hsl, -, nv, nb⟩ := hnb
      obtain ⟨-, -, -, v4, -⟩ := ih v ks ws env nv
      obtain ⟨-, b2, b3, -, -⟩ := ih b ks ws (NumSpec.setW env sl (NumSpec.lw f ws env v)) nb
      exact ⟨b2, GB.app (v4 sl w hsl) b3⟩
    | _ => exact ⟨by simp, GB.nil⟩
  refine ⟨fun dd hdd => ?_, hlit.1, hlit.2, fun sl w hsl => ?_, fun b nb => ?_⟩
  · -- col
    rw [col_succ]
    split
    · obtain ⟨-, e2, e3, -, -⟩ := ih e ks ws env hnb
      exact GB.cons (by simpa using hdd) (fun v hv => by have := e2 v hv; omega) e3
    · cases e with
      | bin op a b =>
        have hn0 := hnb
        obtain ⟨-, na, nb⟩ := hnb
        dsimp only
        split
        · exact GB.app GB.nil (GB.app (hcol a na env) (hcol b nb env))
        · refine GB.app GB.nil ?_
          rw [colL_attach]
          exact colL_gb f ks ws env _ (fun c hc => hcol c (leaves_nb f _ hn0 c hc) env)
      | ite cm a b t e =>
        obtain ⟨-, na, nb, nt, ne⟩ := hnb
        exact GB.app GB.nil (GB.app ((ih a ks ws env na).2.2.2.2 b nb) (GB.app (hcol t nt env) (hcol e ne env)))
      | letE sl w v b =>
        obtain ⟨hsl, -, nv, nb⟩ := hnb
        exact GB.app ((ih v ks ws env nv).2.2.2.1 sl w hsl) ((ih b ks ws _ nb).1 dd hdd)
      | pair cs =>
        dsimp only; rw [colL_attach]
        exact colL_gb f ks ws env cs (fun c hc => hcol c ((nbl_iff cs).1 hnb.2 c hc) env)
      | call id as => exact call_gb ih ks ws env id as ((nbl_iff as).1 hnb.2.2)
      | prim pn as =>
        dsimp only; rw [colL_attach]
        exact colL_gb f ks ws env as (fun c hc => hcol c ((nbl_iff as).1 hnb.2.2 c hc) env)
      | loop z sv => exact GB.app (hcol z hnb.1 env) (hcol sv hnb.2 env)
      | cont a => exact hcol a hnb.2 env
      | _ => exact GB.nil
  · -- letG
    rw [letG_succ]
    cases e with
    | pair cs => exact lpL_gb ih ks ws env sl hsl cs 0 (by simp; exact Nat.le_of_lt hnb.1) ((nbl_iff cs).1 hnb.2)
    | _ =>
      dsimp only
      obtain ⟨h1, h2, h3, -, -⟩ := ih _ ks ws env hnb
      split
      · refine GB.cons (by simp) ?_ h3
        intro v hv; simp at hv; rcases hv with rfl | hv
        · omega
        · have := h2 v hv; omega
      · exact h1 0 (by omega)
  · -- cmpG
    rw [cmpG_succ]
    obtain ⟨a1, a2, a3, -, -⟩ := ih e ks ws env hnb
    obtain ⟨b1, b2, b3, -, -⟩ := ih b ks ws env nb
    split
    · refine GB.app GB.nil (GB.cons (by simp) ?_ (GB.app a3 b3))
      intro v hv; simp at hv; rcases hv with hv | hv
      · have := a2 v hv; omega
      · have := b2 v hv; omega
    · exact GB.app GB.nil (GB.app (a1 1 (by omega)) (b1 1 (by omega)))

theorem sb_all (np : Nat) : ∀ f, SB np f
  | 0 => sb_zero np
  | f + 1 => sb_succ (sb_all np f)

end NumP

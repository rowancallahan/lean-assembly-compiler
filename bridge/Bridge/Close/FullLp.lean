/- Bridge.Close.FullLp (PROGCK-ALT-C): the loop group's check `lpB` at the FULL table, split into its conjuncts
(`LpParts`). Each field is one conjunct of `lpB`; `lpB_of_parts` reassembles them. -/
import Bridge.Close.LoopGroup

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC)

/-- the conjuncts of `lpB tab2 eqs K sig kf L0 nS rest res z s iz isu sAux hint` -/
structure LpParts (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  -- at the group's table `A`
  aProd : (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m) (nm "Prod") ==
    some GenIte.prodHead
  aRest : rest.all (fun sh => tyOk (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m)
    eqs [] K (trS sh) (.sort L1)) = true
  aRes : tyOk (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m) eqs [] K (trS res)
    (.sort L1) = true
  aNokZ : nok sig kf K (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m) eqs
    (trName nS) iz (Sh.nt :: rest).reverse z = true
  aAuxZ : auxInB (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m) L0
    (auxRecs sig kf (trName nS) iz (Sh.nt :: rest).reverse z) = true
  aTyZ : tyOk (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m) eqs
    (((Sh.nt :: rest).reverse).map trS) K (N (trName nS) iz (Sh.nt :: rest).reverse z) (trS res) = true
  wfZ : EngineLam.wfk rest.length (tr z) = true
  wfZR : EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap rest.length z))) = true
  wfSR : EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS) (tr (sRemap nS rest.length s)))
    = true
  aDeq : deqB (tabOff tab2 fun m => (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).contains m) eqs K = true
  nF : (trName nS != falseName) = true
  nE : (trName nS != eqName) = true
  wfV : EngineLam.wfk 0 (loopValX nS rest res z s) = true
  wfT : EngineLam.wfk 0 (piV ((Sh.nt :: rest).map trS) (trS res)) = true
  eclV : ecl (loopValX nS rest res z s) = true
  eclT : ecl (piV ((Sh.nt :: rest).map trS) (trS res)) = true
  eqsN : eqs.all (fun p => noC (trName nS) p.1) = true
  -- at the full table `tab2`
  head : (match tab2 (trName nS) with
    | some h => h.ps.isEmpty && piV h.Ts h.B == piV ((Sh.nt :: rest).map trS) (trS res) && headSc h
    | none => true) = true
  lfT : letFree (piV ((Sh.nt :: rest).map trS) (trS res)) = true
  nodup : decide (gNames (RK.lp nS rest res z s iz isu sAux hint).toG).Nodup = true
  hdBs : (sAux.map RK.toG).all (fun g => g.all (hdB tab2)) = true
  sufS : allSufK tab2 eqs K sig kf (sAux.map RK.toG) sAux = true
  prod2 : (tab2 (nm "Prod") == some GenIte.prodHead) = true
  nokS : nok sig kf K tab2 eqs (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s = true
  tyS : tyOk tab2 eqs ((Sh.nt :: (Sh.nt :: rest).reverse).map trS) K
    (N (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s) (trS res) = true
  auxS : auxInB tab2 (sAux.map RK.toG) (auxRecs sig kf (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s) = true
  wfS : EngineLam.wfk (rest.length + 1) (tr s) = true
  noCS : noC (trName nS) (tr (sRemap nS rest.length s)) = true
  noCsS : noCs (fun m => (recNames (sAux.map RK.toG)).contains m) (tr (sRemap nS rest.length s)) = true
  deq2 : deqB tab2 eqs K = true
  rest2 : rest.all (fun sh => tyOk tab2 eqs [] K (trS sh) (.sort L1)) = true
  res2 : tyOk tab2 eqs [] K (trS res) (.sort L1) = true
  nokZ2 : nok sig kf K tab2 eqs (trName nS) iz (Sh.nt :: rest).reverse z = true
  tyZ2 : tyOk tab2 eqs (((Sh.nt :: rest).reverse).map trS) K (N (trName nS) iz (Sh.nt :: rest).reverse z) (trS res)
    = true
  zNone : (tab2 ((trName nS).str "zero") == none) = true
  sNone : (tab2 ((trName nS).str "succ") == none) = true
  scZ : sc (rest.length + 1) (N (trName nS) iz (Sh.nt :: rest).reverse z) = true
  scS : sc (rest.length + 2) (N (trName nS) isu (Sh.nt :: (Sh.nt :: rest).reverse) s) = true
  zF : ((trName nS).str "zero" != falseName) = true
  zE : ((trName nS).str "zero" != eqName) = true
  sF : ((trName nS).str "succ" != falseName) = true
  sE : ((trName nS).str "succ" != eqName) = true
  wfSZ : EngineLam.wfk 0 (stmtZ nS rest res z iz) = true
  wfSS : EngineLam.wfk 0 (stmtS nS rest res s isu) = true
  eclSZ : ecl (stmtZ nS rest res z iz) = true
  eclSS : ecl (stmtS nS rest res s isu) = true
  eqsZS : eqs.all (fun p => noC ((trName nS).str "zero") p.1 && noC ((trName nS).str "succ") p.1) = true

theorem lpB_of_parts {tab2 : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {L0 : List (List Ent)} {nS : String} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint} (h : LpParts tab2 eqs K sig kf L0 nS rest res z s iz isu sAux hint) :
    lpB tab2 eqs K sig kf L0 nS rest res z s iz isu sAux hint = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46,
    h47⟩ := h
  simp only [lpB, Bool.and_eq_true]
  simp only [beq_iff_eq] at h1 h22
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa using h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
    h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, by simpa using h23⟩, h24⟩, h25⟩, h26⟩,
    h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩, h35⟩, h36⟩, h37⟩, h38⟩, h39⟩, h40⟩, h41⟩, h42⟩, h43⟩, h44⟩, h45⟩,
    h46⟩, h47⟩

end Bridge.Close

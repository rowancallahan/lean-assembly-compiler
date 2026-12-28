/- Bridge.Close.FullLp (PROGCK-ALT-C): the loop group's check `lpB` at the FULL table, split into its conjuncts
(`LpParts`). Each field is one conjunct of `lpB`; `lpB_of_parts` reassembles them. -/
import Bridge.Close.LoopGroup

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC)

/-- the conjuncts of `lpB tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint` -/
structure LpParts (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  -- at the group's table `A`
  aProd : (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) (nm "Prod") ==
    some GenIte.prodHead
  aRest : rest.all (fun sh => tyOk (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m)
    eqs [] K (trS sh) (.sort L1)) = true
  aRes : tyOk (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs [] K (trS res)
    (.sort L1) = true
  aNokZ : nok sig kf K (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs
    (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z = true
  aAuxZ : auxInB (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) L0
    (auxRecs sig kf (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true
  aTyZ : tyOk (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs
    (((mv cj (Sh.nt :: rest)).reverse).map trS) K (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) (trS res) = true
  place : cj ≤ rest.length
  wfZ : EngineLam.wfk (rest.length + 1) (tr z) = true
  menZ : Gen.NoFuel.mentions (rest.length - cj) z = false
  wfZR : EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap cj rest.length z))) = true
  wfSR : EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS) (tr (sRemap nS cj rest.length s)))
    = true
  aDeq : deqB (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs K = true
  nF : (trName nS != falseName) = true
  nE : (trName nS != eqName) = true
  wfV : EngineLam.wfk 0 (loopValX nS cj rest res z s) = true
  wfT : EngineLam.wfk 0 (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true
  eclV : ecl (loopValX nS cj rest res z s) = true
  eclT : ecl (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true
  eqsN : eqs.all (fun p => noC (trName nS) p.1) = true
  -- at the full table `tab2`
  head : (match tab2 (trName nS) with
    | some h => h.ps.isEmpty && piV h.Ts h.B == piV ((mv cj (Sh.nt :: rest)).map trS) (trS res) && headSc h
    | none => true) = true
  lfT : letFree (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true
  nodup : decide (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).Nodup = true
  hdBs : (sAux.map RK.toG).all (fun g => g.all (hdB tab2)) = true
  sufS : allSufK tab2 eqs K sig kf (sAux.map RK.toG) sAux = true
  prod2 : (tab2 (nm "Prod") == some GenIte.prodHead) = true
  nokS : nok sig kf K tab2 eqs (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s = true
  tyS : tyOk tab2 eqs ((Sh.nt :: (mv cj (Sh.nt :: rest)).reverse).map trS) K
    (N (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s) (trS res) = true
  auxS : auxInB tab2 (sAux.map RK.toG) (auxRecs sig kf (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s) = true
  wfS : EngineLam.wfk (rest.length + 2) (tr s) = true
  menS : Gen.NoFuel.mentions (rest.length - cj + 1) s = false
  noCS : noC (trName nS) (tr (sRemap nS cj rest.length s)) = true
  noCsS : noCs (fun m => (recNames (sAux.map RK.toG)).contains m) (tr (sRemap nS cj rest.length s)) = true
  deq2 : deqB tab2 eqs K = true
  rest2 : rest.all (fun sh => tyOk tab2 eqs [] K (trS sh) (.sort L1)) = true
  res2 : tyOk tab2 eqs [] K (trS res) (.sort L1) = true
  nokZ2 : nok sig kf K tab2 eqs (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z = true
  tyZ2 : tyOk tab2 eqs (((mv cj (Sh.nt :: rest)).reverse).map trS) K (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) (trS res)
    = true
  zNone : (tab2 ((trName nS).str "zero") == none) = true
  sNone : (tab2 ((trName nS).str "succ") == none) = true
  scZ : sc (rest.length + 1) (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true
  scS : sc (rest.length + 2) (N (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s) = true
  zF : ((trName nS).str "zero" != falseName) = true
  zE : ((trName nS).str "zero" != eqName) = true
  sF : ((trName nS).str "succ" != falseName) = true
  sE : ((trName nS).str "succ" != eqName) = true
  wfSZ : EngineLam.wfk 0 (stmtZ nS cj rest res z iz) = true
  wfSS : EngineLam.wfk 0 (stmtS nS cj rest res s isu) = true
  eclSZ : ecl (stmtZ nS cj rest res z iz) = true
  eclSS : ecl (stmtS nS cj rest res s isu) = true
  eqsZS : eqs.all (fun p => noC ((trName nS).str "zero") p.1 && noC ((trName nS).str "succ") p.1) = true

theorem lpB_of_parts {tab2 : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {L0 : List (List Ent)} {nS : String} {cj : Nat} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint} (h : LpParts tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint) :
    lpB tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43,
    h44, h45, h46, h47, h48, h49, h50⟩ := h
  simp only [lpB, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa using h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, by simpa
    using h7⟩, h8⟩, by simpa using h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩,
    h22⟩, h23⟩, h24⟩, by simpa using h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, by simpa using h30⟩, h31⟩, h32⟩, h33⟩, h34⟩,
    h35⟩, h36⟩, h37⟩, h38⟩, h39⟩, h40⟩, h41⟩, h42⟩, h43⟩, h44⟩, h45⟩, h46⟩, h47⟩, h48⟩, h49⟩, h50⟩

structure LpPartsN (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  nF : (trName nS != falseName) = true
  nE : (trName nS != eqName) = true
  zF : ((trName nS).str "zero" != falseName) = true
  zE : ((trName nS).str "zero" != eqName) = true
  sF : ((trName nS).str "succ" != falseName) = true
  sE : ((trName nS).str "succ" != eqName) = true
  eqsN : eqs.all (fun p => noC (trName nS) p.1) = true
  eqsZS : eqs.all (fun p => noC ((trName nS).str "zero") p.1 && noC ((trName nS).str "succ") p.1) = true
  nodup : decide (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).Nodup = true
  zNone : (tab2 ((trName nS).str "zero") == none) = true
  sNone : (tab2 ((trName nS).str "succ") == none) = true
  head : (match tab2 (trName nS) with
    | some h => h.ps.isEmpty && piV h.Ts h.B == piV ((mv cj (Sh.nt :: rest)).map trS) (trS res) && headSc h
    | none => true) = true

structure LpPartsS (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  place : cj ≤ rest.length
  wfZ : EngineLam.wfk (rest.length + 1) (tr z) = true
  menZ : Gen.NoFuel.mentions (rest.length - cj) z = false
  wfZR : EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap cj rest.length z))) = true
  wfSR : EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS) (tr (sRemap nS cj rest.length s)))
    = true
  wfV : EngineLam.wfk 0 (loopValX nS cj rest res z s) = true
  wfT : EngineLam.wfk 0 (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true
  eclV : ecl (loopValX nS cj rest res z s) = true
  eclT : ecl (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true
  lfT : letFree (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true
  wfS : EngineLam.wfk (rest.length + 2) (tr s) = true
  menS : Gen.NoFuel.mentions (rest.length - cj + 1) s = false
  scZ : sc (rest.length + 1) (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true
  scS : sc (rest.length + 2) (N (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s) = true
  wfSZ : EngineLam.wfk 0 (stmtZ nS cj rest res z iz) = true
  wfSS : EngineLam.wfk 0 (stmtS nS cj rest res s isu) = true
  eclSZ : ecl (stmtZ nS cj rest res z iz) = true
  eclSS : ecl (stmtS nS cj rest res s isu) = true

structure LpPartsH (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  aProd : (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) (nm "Prod") ==
    some GenIte.prodHead
  aRest : rest.all (fun sh => tyOk (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m)
    eqs [] K (trS sh) (.sort L1)) = true
  aRes : tyOk (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs [] K (trS res)
    (.sort L1) = true
  aDeq : deqB (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs K = true
  prod2 : (tab2 (nm "Prod") == some GenIte.prodHead) = true
  deq2 : deqB tab2 eqs K = true
  rest2 : rest.all (fun sh => tyOk tab2 eqs [] K (trS sh) (.sort L1)) = true
  res2 : tyOk tab2 eqs [] K (trS res) (.sort L1) = true

structure LpPartsC (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  noCS : noC (trName nS) (tr (sRemap nS cj rest.length s)) = true
  noCsS : noCs (fun m => (recNames (sAux.map RK.toG)).contains m) (tr (sRemap nS cj rest.length s)) = true

structure LpPartsT (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  nokZ2 : nok sig kf K tab2 eqs (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z = true
  nokS : nok sig kf K tab2 eqs (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s = true
  tyZ2 : tyOk tab2 eqs (((mv cj (Sh.nt :: rest)).reverse).map trS) K (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) (trS res)
    = true
  tyS : tyOk tab2 eqs ((Sh.nt :: (mv cj (Sh.nt :: rest)).reverse).map trS) K
    (N (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s) (trS res) = true
  auxS : auxInB tab2 (sAux.map RK.toG) (auxRecs sig kf (trName nS) isu (Sh.nt :: (mv cj (Sh.nt :: rest)).reverse) s) = true

structure LpPartsA (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  aNokZ : nok sig kf K (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs
    (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z = true
  aAuxZ : auxInB (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) L0
    (auxRecs sig kf (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true
  aTyZ : tyOk (tabOff tab2 fun m => (gNames (RK.lp nS cj rest res z s iz isu sAux hint).toG).contains m) eqs
    (((mv cj (Sh.nt :: rest)).reverse).map trS) K (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) (trS res) = true

structure LpPartsK (tab2 : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK)
    (hint : ReducibilityHint) : Prop where
  hdBs : (sAux.map RK.toG).all (fun g => g.all (hdB tab2)) = true
  sufS : allSufK tab2 eqs K sig kf (sAux.map RK.toG) sAux = true

theorem lpParts_of_groups {tab2 : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {L0 : List (List Ent)} {nS : String} {cj : Nat} {rest : List Sh} {res : Sh} {z s : X} {iz isu : Nat}
    {sAux : List RK} {hint : ReducibilityHint}
    (hN : LpPartsN tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint)
    (hS : LpPartsS tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint)
    (hH : LpPartsH tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint)
    (hC : LpPartsC tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint)
    (hT : LpPartsT tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint)
    (hA : LpPartsA tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint)
    (hK : LpPartsK tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint) :
    LpParts tab2 eqs K sig kf L0 nS cj rest res z s iz isu sAux hint :=
  { nF := hN.nF,
    nE := hN.nE,
    zF := hN.zF,
    zE := hN.zE,
    sF := hN.sF,
    sE := hN.sE,
    eqsN := hN.eqsN,
    eqsZS := hN.eqsZS,
    nodup := hN.nodup,
    zNone := hN.zNone,
    sNone := hN.sNone,
    head := hN.head,
    place := hS.place,
    wfZ := hS.wfZ,
    menZ := hS.menZ,
    wfZR := hS.wfZR,
    wfSR := hS.wfSR,
    wfV := hS.wfV,
    wfT := hS.wfT,
    eclV := hS.eclV,
    eclT := hS.eclT,
    lfT := hS.lfT,
    wfS := hS.wfS,
    menS := hS.menS,
    scZ := hS.scZ,
    scS := hS.scS,
    wfSZ := hS.wfSZ,
    wfSS := hS.wfSS,
    eclSZ := hS.eclSZ,
    eclSS := hS.eclSS,
    aProd := hH.aProd,
    aRest := hH.aRest,
    aRes := hH.aRes,
    aDeq := hH.aDeq,
    prod2 := hH.prod2,
    deq2 := hH.deq2,
    rest2 := hH.rest2,
    res2 := hH.res2,
    noCS := hC.noCS,
    noCsS := hC.noCsS,
    nokZ2 := hT.nokZ2,
    nokS := hT.nokS,
    tyZ2 := hT.tyZ2,
    tyS := hT.tyS,
    auxS := hT.auxS,
    aNokZ := hA.aNokZ,
    aAuxZ := hA.aAuxZ,
    aTyZ := hA.aTyZ,
    hdBs := hK.hdBs,
    sufS := hK.sufS }

end Bridge.Close

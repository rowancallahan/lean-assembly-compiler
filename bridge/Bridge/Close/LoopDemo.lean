/- Bridge.Close.LoopDemo (CLOSE-B-LOOPS): the Bool side conditions of `loop_def_step` / `loop_eqs_step` hold on the
real fuel loop `lp` of `NanoF.oF`, and the step's value, type and statements ARE the generator's
(`Gen.genDef`'s value under `tr`, `GenNorm.defEqs`' two statements). `succCkB`: the Bool hypotheses of
`succTyped_fold` at the table of the loop's position. Failing-on-false `#guard`s. `lp`'s succ body has NO aux defs, so the
fold inside `succTyped_fold` is not exercised by this demo. -/
import Bridge.Close.LoopTemp
import Bridge.Real.NanoF

namespace Bridge.Close
open ConLeche ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)

/-- the syntactic checks of the two loop steps for the def `nS` of `o` -/
def loopCkB (kf : Nat) (o : List (String × X × X)) (nS : String) : Bool :=
  match o.lookup nS with
  | some (ty, val) =>
    match sigTy ty with
    | some (.nt :: rest, res) =>
      match strip (rest.length + 1) val with
      | some (.app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) z) (.lam _ s)) =>
        let v := loopValX nS rest res z s
        -- the step's value / type / statements are the generator's
        tr (genDef nS ty val).1.val == v &&
        tr (genDef nS ty val).1.ty == piV ((Sh.nt :: rest).map trS) (trS res) &&
        ((defEqs (sigOf o) kf (nS, ty, val)).take 2).map (·.stmt) == [stmtZ nS rest res z, stmtS nS rest res s] &&
        -- `z` and `s` do not mention the fuel; the minors are closed
        EngineLam.wfk rest.length (tr z) && EngineLam.wfk (rest.length + 1) (tr s) &&
        EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap rest.length z))) &&
        EngineLam.wfk 0 (Gen.lamV (Tiny.natC :: piV (rest.map trS) (trS res) :: rest.map trS)
          (tr (sRemap nS rest.length s))) &&
        EngineLam.wfk 0 v && ecl v &&
        sc (rest.length + 1) (N (Sh.nt :: rest).reverse z) && sc (rest.length + 2) (N (.nt :: (Sh.nt :: rest).reverse) s) &&
        EngineLam.wfk 0 (stmtZ nS rest res z) && EngineLam.wfk 0 (stmtS nS rest res s) &&
        ecl (stmtZ nS rest res z) && ecl (stmtS nS rest res s)
      | _ => false
    | _ => false
  | none => false

#guard loopCkB 50 NanoF.oF "lp"

/-- the Bool hypotheses of `succTyped_fold` for the def `nS` of `o`, at the table `fragTab (progHeadsF kf o)`
without the later defs' records;
`Ls`: the succ body's aux record kinds (CLOSE-B's `thmRK`, deps first) -/
def succCkB (K kf : Nat) (o : List (String × X × X)) (nS : String) : Bool :=
  -- the table at the loop's position: without the records of the later defs
  let after := (o.dropWhile (·.1 != nS)).drop 1
  let later := recNames ((after.flatMap (defRecs (sigOf o) kf)).map RK.toRec)
  let tabF := tabOff (Gen.fragTab (Gen.progHeadsF kf o)) (fun m => later.contains m)
  let eqs := Gen.fragEqs
  match o.lookup nS with
  | some (ty, val) =>
    match sigTy ty with
    | some (.nt :: rest, res) =>
      match strip (rest.length + 1) val with
      | some (.app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) _) (.lam _ s)) =>
        let Γs := Sh.nt :: (Sh.nt :: rest).reverse
        let Ls := dedupRK ((auxEqs (sigOf o) kf Γs s).reverse.filterMap thmRK)
        let R := Ls.map RK.toRec
        let T := piV ((Sh.nt :: rest).map trS) (trS res)
        let s' := tr (sRemap nS rest.length s)
        (match tabF (trName nS) with
          | some h => h.ps.isEmpty && piV h.Ts h.B == T && headSc h
          | none => false) &&
        trName nS != falseName && trName nS != eqName && EngineLam.wfk 0 T && ecl T && letFree T &&
        eqs.all (fun p => noC (trName nS) p.1) && decide (trName nS :: recNames R).Nodup && R.all (hdB tabF) &&
        allSuf tabF eqs K (sigOf o) kf R Ls && tabF (nm "Prod") == some GenIte.prodHead &&
        nok (sigOf o) kf K tabF eqs Γs s && tyOk tabF eqs (Γs.map trS) K (N Γs s) (trS res) &&
        (auxRecs (sigOf o) kf Γs s).all (fun p =>
          (match tabF p.1 with | some h => h.ps.isEmpty | none => false) &&
          R.any (fun r => r.k == p.1 && r.v == p.2)) &&
        EngineLam.wfk (rest.length + 1) (tr s) && noC (trName nS) s' &&
        noCs (fun m => (recNames R).contains m) s'
      | _ => false
    | _ => false
  | none => false

#guard succCkB 100000 1000 NanoF.oF "lp"

end Bridge.Close

namespace Bridge.Close
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
/-- the number of aux record kinds of the succ body of `nS` (for the tests' printout) -/
def succAuxCount (kf : Nat) (o : List (String × X × X)) (nS : String) : Nat :=
  match o.lookup nS with
  | some (ty, val) =>
    match sigTy ty with
    | some (.nt :: rest, _) =>
      match strip (rest.length + 1) val with
      | some (.app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) _) (.lam _ s)) =>
        (dedupRK ((auxEqs (sigOf o) kf (Sh.nt :: (Sh.nt :: rest).reverse) s).reverse.filterMap thmRK)).length
      | _ => 0
    | _ => 0
  | none => 0
end Bridge.Close

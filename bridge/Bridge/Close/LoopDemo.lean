/- Bridge.Close.LoopDemo (CLOSE-B-LOOPS): the Bool side conditions of `loop_def_step` / `loop_eqs_step` hold on the
real fuel loop `lp` of `NanoF.oF`, and the step's value, type and statements ARE the generator's
(`Gen.genDef`'s value under `tr`, `GenNorm.defEqs`' two statements). A failing-on-false `#guard`.
(The Bool form of `succTyped_fold`'s hypotheses was checked on `loop`/`loopl`/`loopi` at f32a6f0; it is removed here
until CLOSE-B's `Gen` (allSuf, defRecs) is stable again.) -/
import Bridge.Close.Loop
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
      | some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) =>
        let iz := loopZPos ls Mo fi
        let isu := loopSPos ls Mo fi z T0
        let v := loopValX nS rest res z s
        -- the step's value / type / statements are the generator's
        tr (genDef nS ty val).1.val == v &&
        tr (genDef nS ty val).1.ty == piV ((Sh.nt :: rest).map trS) (trS res) &&
        ((defEqs (sigOf o) kf (nS, ty, val)).take 2).map (·.stmt) == [stmtZ nS rest res z iz, stmtS nS rest res s isu] &&
        -- `z` and `s` do not mention the fuel; the minors are closed
        EngineLam.wfk rest.length (tr z) && EngineLam.wfk (rest.length + 1) (tr s) &&
        EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap rest.length z))) &&
        EngineLam.wfk 0 (Gen.lamV (Tiny.natC :: piV (rest.map trS) (trS res) :: rest.map trS)
          (tr (sRemap nS rest.length s))) &&
        EngineLam.wfk 0 v && ecl v &&
        sc (rest.length + 1) (N (trName nS) iz (Sh.nt :: rest).reverse z) && sc (rest.length + 2) (N (trName nS) isu (.nt :: (Sh.nt :: rest).reverse) s) &&
        EngineLam.wfk 0 (stmtZ nS rest res z iz) && EngineLam.wfk 0 (stmtS nS rest res s isu) &&
        ecl (stmtZ nS rest res z iz) && ecl (stmtS nS rest res s isu)
      | _ => false
    | _ => false
  | none => false

#guard loopCkB 50 NanoF.oF "NanoTest.lp"


end Bridge.Close

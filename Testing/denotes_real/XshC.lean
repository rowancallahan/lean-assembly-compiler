/- Program-side checks of Bridge.GenMain.general_frag on the compiler's own emitted program (ExprSpec.oC, 341 defs):
BodyOk (plain or fuel loop, with its sc conditions), the full-body xsh (ProgSh.defs), names (ProgSh.noPrim/noRes),
sigFlatB and the main's xsh check. Run from bridge/: lake build Nano.Expr.CExpr && lake env lean --run ../Testing/denotes_real/XshC.lean
(an #eval check, not kernel-checked). Result at a83fc32..f476081: defs 341  pass 341  fail 0; sigFlat true  main true. -/
import Bridge.GenMain
import Nano.Expr.CExpr
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR

def checkDef (o : List (String × X × X)) (kf : Nat) : String × X × X → Bool × String
  | (n, ty, body) =>
    match sigTy ty with
    | none => (false, s!"{n}: sigTy none")
    | some (ps, res) =>
      match strip ps.length body with
      | none => (false, s!"{n}: strip none")
      | some b =>
        let plain := noNC b && (xsh (sigOf o) kf ps.reverse b == some res)
        let loop := match b with
          | .app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv fi)) z) (.lam _ s) =>
              (fi + 1 == ps.length) && (ps.head? == some .nt) &&
              noNC z && noNC s && (xsh (sigOf o) kf ps.reverse z == some res) &&
                (xsh (sigOf o) kf (.nt :: ps.reverse) s == some res) &&
                Bridge.Real.Engine.sc ps.length (N ps.reverse z) && Bridge.Real.Engine.sc (ps.length + 1) (N (.nt :: ps.reverse) s)
          | _ => false
        let full := xsh (sigOf o) kf ps.reverse b == some res
        let names := (Bridge.Real.VType.primSig n).isNone && !(resNames.contains n)
        if (plain || loop) && full && names then (true, s!"{n}: ok")
        else (false, s!"{n}: FAIL plain={plain} loop={loop} full={full} names={names}")

def main : IO Unit := do
  let o := ExprSpec.oC
  let rs := o.map (checkDef o 100000)
  let bad := rs.filter (!·.1)
  IO.println s!"defs {o.length}  pass {rs.length - bad.length}  fail {bad.length}"
  for r in bad.take 20 do IO.println r.2
  IO.println s!"sigFlat {Bridge.GenMain.sigFlatB o}  main {xsh (sigOf o) 100000 [.ls] Bridge.Real.NanoTiny.mainX == some .ls}"

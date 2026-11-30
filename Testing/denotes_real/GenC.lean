/- The compiler C's own emitted program (`ExprSpec.oC`) through the generator (run from bridge/:
`lake env lean ../Testing/denotes_real/GenC.lean`, then the con-leche binary on _tmp/gen/genC*.ndjson).
Prelude: tinys.ndjson minus the test-program records + the buffer defs (Gen.BufPrelude). `genC_defs.ndjson`: the
stored defs only; `genC.ndjson`: defs + lifted equations. NOT proofs. -/
import Bridge.Gen.Write
import Bridge.Gen.LiftRef
import Bridge.Gen.BufPrelude
import Nano.Expr.CExpr
open ConLeche Bridge.Gen

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

def main' : IO Unit := do
  let o := ExprSpec.oC
  IO.println s!"oC: {o.length} defs; names {(o.take 5).map (·.1)} … {(o.drop (o.length - 3)).map (·.1)}"
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinys.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq", "f", "f_eq", "lp", "lp_zero", "lp_succ"])
  let pre ← ioE "dropDecls" (dropDecls lines ids)
  let heads : String → Option ExprSpec.X := fun n =>
    match progHeadsX o n with
    | some t => some t
    | none => (bufDefs.find? (·.name == n)).map (·.ty)
  let N : Norm := fun q ctx e => liftGo heads q [] ctx.reverse e
  let defsOnly := o.map fun (n, ty, val) => (genDef n ty val).1

  IO.FS.createDirAll "_tmp/gen_c"
  let out ← ioE "writeAll" (writeAll pre (bufDecls ++ gen 1000 defsOnly []))
  IO.FS.writeFile "_tmp/gen_c/genC_defs.ndjson" out
  match genProg N o with
  | none => IO.println "genProg: unsupported form"
  | some (defs, eqns) =>
    IO.println s!"genProg: {defs.length} defs, {eqns.length} eqns"
    let out ← ioE "writeAll" (writeAll pre (bufDecls ++ gen 1000 defs eqns))
    IO.FS.writeFile "_tmp/gen_c/genC.ndjson" out
#eval main'

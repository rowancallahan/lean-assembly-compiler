/- The compiler C's own emitted program (`ExprSpec.oC`) through the generator (run from bridge/:
`lake env lean ../Testing/denotes_real/GenC.lean`, then the con-leche binary on _tmp/gen/genC*.ndjson).
Prelude: tinyg.ndjson (the export of TinyG.lean) minus `m`. `genC_defs.ndjson`: the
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
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let pre ← ioE "dropDecls" (dropDecls lines ids)
  let heads : String → Option ExprSpec.X := fun n =>
    match progHeadsX o n with
    | some t => some t
    | none => (bufDefs.find? (·.name == n)).map (·.ty)
  let N : Norm := fun q ctx e => liftGo heads q [] ctx.reverse e
  let defsOnly := o.map fun (n, ty, val) => (genDef n ty val).1

  IO.FS.createDirAll "_tmp/gen_c"
  let out ← ioE "writeAll" (writeAll pre (gen 1000 defsOnly []))
  IO.FS.writeFile "_tmp/gen_c/genC_defs.ndjson" out
  match genProg N o with
  | none => IO.println "genProg: unsupported form"
  | some (defs, eqns) =>
    IO.println s!"genProg: {defs.length} defs, {eqns.length} eqns"
    let out ← ioE "writeAll" (writeAll pre (gen 1000 defs eqns))
    IO.FS.writeFile "_tmp/gen_c/genC.ndjson" out
        -- bisection: all defs + equations [a, a+25)
    for a in (List.range (eqns.length / 25 + 1)).map (· * 25) do
      IO.FS.writeFile s!"_tmp/gen_c/slice_{a}.ndjson" (← ioE "writeAll" (writeAll pre (gen 1000 defs ((eqns.drop a).take 25))))
    IO.FS.writeFile "_tmp/gen_c/eqnames.txt" ("\n".intercalate (eqns.map (·.name)))
#eval main'

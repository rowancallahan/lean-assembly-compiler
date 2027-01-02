/- The compiler C's own program (`ExprSpec.oC`) through `Gen.genFrag` on the general prelude tinyg.ndjson (run from
bridge/: `lake env lean ../Testing/denotes_real/GenCF.lean`, then the con-leche binary on _tmp/genc/genCF.ndjson).
Prints the `GenOkF` parts that do not need the parsed stream. NOT proofs. -/
import Bridge.Gen.Frag
import Bridge.Gen.Write
import Nano.Expr.CExpr
open ConLeche Bridge.Gen Bridge.GenNorm Bridge.Real.VType

def ioE {α} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: {e}")

def kf : Nat := 1000

def main' : IO Unit := do
  let o := ExprSpec.oC
  let txt ← IO.FS.readFile "../Testing/denotes_real/tinyg.ndjson"
  let lines := (txt.splitOn "\n").toArray
  let ids ← ioE "nameIds" (nameIds lines ["m", "m_eq"])
  let pre ← ioE "dropDecls" (dropDecls lines ids)
  let recs := genFrag kf o
  IO.println s!"oC: {o.length} defs; {(allEqs kf o).length} eqs; {recs.length} records"
  IO.println s!"sigFlatB {Bridge.GenMain.sigFlatB o}; entries ok {(o.filter (entryOkB (sigOf o) kf)).length}/{o.length}; prim {o.all (fun e => primSig e.1 == none)}; res {resNames.all (fun n => (o.lookup n).isNone)}; main {xsh (sigOf o) kf [.ls] Bridge.Real.NanoTiny.mainX == some .ls}"
  IO.println s!"defs with no eqs (sigTy/strip/shape fail): {(o.filter fun e => (defEqs (sigOf o) kf e).isEmpty).map (·.1) |>.take 20}"
  IO.FS.createDirAll "_tmp/genc"
  IO.FS.writeFile "_tmp/genc/genCF.ndjson" (← ioE "writeAll" (writeAll pre recs))
#eval main'

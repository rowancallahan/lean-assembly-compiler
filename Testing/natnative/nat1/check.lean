/- `check LISTFILE [INPUTS]`: per file `PATH VERDICT`: `ok` or the stage that rejects; with INPUTS (one per line, bytes in decimal) also ` = OUT;OUT;…`, what `NatSem.Sem` computes
(`cap`: the stop).  As Testing/nano/v2self/numrule/check.lean, with `Nat`. -/
import NatPass
import NatSem
def sem (as : List ParSpec.DefA) (inp : List UInt8) : String :=
  match NatSem.Sem NanoMain.κC as inp with
  | .ok o => " ".intercalate (o.map fun b => toString b.toNat)
  | .error .cap => "cap"
  | .error .stuck => "stuck"
def main (a : List String) : IO Unit := do
  let ins ← match a[1]? with
    | some (f : String) => pure ((← IO.FS.lines f).toList.map fun l => (l.splitOn " ").filterMap fun w => w.toNat?.map (·.toUInt8))
    | none => pure []
  for f in (← IO.FS.lines a[0]!) do
    match NatPass.front (← IO.FS.readBinFile f).toList with
    | .error e => IO.println s!"{f} {e}"
    | .ok (_, as) => IO.println s!"{f} ok{if ins.isEmpty then "" else " = " ++ ";".intercalate (ins.map (sem as))}"

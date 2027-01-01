/- doc_lean.lean: what real Lean makes of each program of `doc_probe.py`.  Input: a file with one program per line, bytes in decimal.  Output per line: `error`, or the
number in the body of `k` (65 or 66: which of the two texts Lean reads as code).  Run by `lean --run` with `Nano.Main.Prelude` on the path.  UNPROVEN test glue. -/
import Lean
open Lean
partial def nums (e : Expr) : List Nat := (e.find? fun x => x matches .lit (.natVal 65) | .lit (.natVal 66)) |>.elim [] fun | .lit (.natVal n) => [n] | _ => []
unsafe def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot); enableInitializersExecution
  let env ← importModules #[{ module := `Init }, { module := `Nano.Main.Prelude }] {} (loadExts := true)
  for l in (← IO.FS.lines a[0]!) do
    let s := String.fromUTF8! ⟨((l.splitOn " ").filterMap String.toNat?).toArray.map (·.toUInt8)⟩
    let (e, ms) ← Elab.process s env {}
    if ms.hasErrors then IO.println "error" else
      let some k := e.find? `k | IO.println "error"
      match nums k.value! with | [n] => IO.println s!"{n}" | _ => throw (IO.userError "k has no number")

/- Testing/nano/struct/StructE2E.lean DIR: the bridge's program check (`Close.ProgCkN`, `ProgCkE`: the conjuncts of the
Denotes link, by evaluation, NOT a proof; as Testing/denotes_real/CloseE2E.lean) on every lowered structure program
`DIR/*.low` written by Lower.lean.  From Main/ (or bridge/): `lake env lean --run ../Testing/nano/struct/StructE2E.lean DIR`.
UNPROVEN test glue. -/
import Bridge.Close.Final
import Bridge.Close.ProgCkEmit
open Bridge.Close

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let fs ← System.FilePath.readDir dir
  let names := (fs.filter fun e => e.fileName.endsWith ".low").map (·.fileName) |>.qsort (· < ·)
  for n in names do
    let src ← IO.FS.readBinFile (dir ++ "/" ++ n)
    match ExprSpec.emitXs src.toList with
    | .error e => IO.println s!"{n} emit failed: {e}"
    | .ok o =>
      let t0 ← IO.monoMsNow
      let a := ProgCkN 100000 1000 o
      let b := ProgCkE 100000 1000 o
      IO.println s!"{n} defs {o.length}; ProgCkN {a}; ProgCkE {b}; {(← IO.monoMsNow) - t0} ms"

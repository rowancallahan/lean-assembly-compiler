/- Testing/nano/struct/Lower.lean DIR: for every `*.src` in DIR, write `StructSpec.lower`'s text to `*.low` and print
`name ACCEPT` / `name REJECT lower` / `name REJECT <emitXs error>` (accepted = lowered and `ExprSpec.emitXs` accepts the
lowered text, i.e. the whole unchanged front end does).  Run: `cd Main && lake env lean --run ../Testing/nano/struct/Lower.lean DIR`.
UNPROVEN test glue. -/
import Nano.Parser.StructSpec
import Nano.Expr.ExprSpec

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let fs ← System.FilePath.readDir dir
  let names := (fs.filter fun e => e.fileName.endsWith ".src").map (·.fileName) |>.qsort (· < ·)
  for n in names do
    let src ← IO.FS.readBinFile (dir ++ "/" ++ n)
    let stem := String.ofList (n.toList.take (n.length - 4))
    match StructSpec.lower src.toList with
    | none => IO.println s!"{stem} REJECT lower"
    | some b =>
      IO.FS.writeBinFile (dir ++ "/" ++ stem ++ ".low") ⟨b.toArray⟩
      match ExprSpec.emitXs b with
      | .ok _ => IO.println s!"{stem} ACCEPT"
      | .error e => IO.println s!"{stem} REJECT {e}"

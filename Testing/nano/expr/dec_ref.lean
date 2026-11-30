import Nano.Expr.DecSpec
/- usage: Testing/scripts/lean_run.sh Testing/nano/expr/dec_ref.lean [-o DIR] SRC... : the decoder round trip per
source: emitXs SRC = o, decProg o = text, emitXs text = o' and o' = o. Prints one line per source and a summary;
with -o DIR, writes each decoded text to DIR/<i>.src. -/
open ExprSpec
def main (args : List String) : IO Unit := do
  let (out, files) := match args with | "-o" :: d :: r => (some d, r) | r => (none, r)
  let mut ok := 0; let mut bad := 0; let mut rej := 0
  for (f, i) in files.zipIdx do
    match emitXs (← IO.FS.readBinFile f).toList with
    | .error _ => rej := rej + 1
    | .ok o =>
      match decProg o with
      | none => bad := bad + 1; IO.println s!"{f}: not decodable"
      | some t =>
        if let some d := out then IO.FS.writeFile s!"{d}/{i}.src" t
        match emitXs t.toUTF8.toList with
        | .error e => bad := bad + 1; IO.println s!"{f}: decoded text rejected ({e})"
        | .ok o' =>
          if o' == o then ok := ok + 1
          else
            bad := bad + 1
            let d := (o.zip o').find? fun (a, b) => a != b
            IO.println s!"{f}: round trip differs at {(d.map (·.1.1)).getD "?"} (len {o.length} vs {o'.length})"
  IO.println s!"round trip: {ok} ok, {bad} differ, {rej} sources rejected by emitXs"

/- Testing/nano/lists/lstcode.lean: `lstcode LISTFILE`: per file the list stage's code (`C.t309`) against its rules (`LstSpec.lst`), on the words that reach the stage: `same`, `same, refused`, or
`DIFFERENT`; `no words`: refused before.  UNPROVEN test glue (`LstSound.lean` proves one direction: words of the code are words of the rules). -/
import Nano.Lexer.Typ
import Nano.Lexer.DsSpec
import Nano.Expr.ExprSpec
open DsSpec
def main (a : List String) : IO Unit := do
  for f in (← IO.FS.lines a[0]!) do
    let b := (← IO.FS.readBinFile f).toList
    let w := do let t ← ExprSpec.lexN b; let t ← PropSpec.props t; let t ← frame (t.length + 1) t 0 []; let t ← SmlSpec.sml t; let t ← DotSpec.dots t; let t ← PrjSpec.prj t; OpSpec.ops t
    match w with
    | none => IO.println s!"{f} no words"
    | some w =>
      let c := C.t309 w; let r := LstSpec.lst w
      IO.println s!"{f} {if r == some c then "same" else if r == none && c == [] then "same, refused" else "DIFFERENT"}"

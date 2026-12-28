/- Testing/nano/enumnative/code.lean: the desugaring in nano code (`C.t10`) against its rules (`DsSpec.ds`), run on texts.  UNPROVEN test glue.
`code LISTFILE`: per file `PATH same` (with `ok` or `reject`), or `PATH DIFFERS`.  Texts whose layout or tokens are refused are skipped. -/
import Nano.Lexer.Typ
import Nano.Lexer.NameC
import Nano.Lexer.NlSpec
import Nano.Lexer.TypSpec
import Nano.Expr.ExprSpec
def main (a : List String) : IO Unit := do
  for f in (← IO.FS.lines a[0]!) do
    match ExprSpec.lexN (← IO.FS.readBinFile f).toList with
    | none => IO.println s!"{f} skipped"
    | some ws =>
      let r := C.t10 ws
      let s := DsSpec.ds ws
      IO.println s!"{f} {if s == (if r.isEmpty then none else some r) then "same" else "DIFFERS"} {if s.isSome then "ok" else "reject"}{if r.isEmpty then "" else " code ok"}"

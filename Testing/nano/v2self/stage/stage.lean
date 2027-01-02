/- Testing/nano/v2self/stage/stage.lean: which stage of nano refuses a text.  UNPROVEN test glue (stages.py).
`stage LISTFILE`: per file `PATH STAGE`.  Up to the parser the first stage that refuses: `lexer`, the parts of `DsSpec.ds` (`start`, `text`, `mixed`: `&&` next to `∧`,
`scope`, `small`, `dots`, `result-field`, `operator`, `list`, `element`, `building`, `fun`, `counter`, `pipe`, `value`, `cond`, `match`, `clause`, `wild`, `hole`, `let`, `name`, `types`, `bytes`), `parser`, `main` (the last def is not `m`).
Then the three checks of the parsed program, ALL that refuse, joined with `+`: `number` (NumSpec), `owner` (C.o41), `layout` (LaySpec); then `codegen` (C.g41);
`ok` if none. -/
import Nano.Lexer.DsSpec
import Nano.Lexer.LaySpec
import Nano.Expr.ExprSpec
import Nano.Main.Sem
import Nano.Parser.NumSpec
open ExprSpec ParSpec DsSpec
def desugar (a : List UInt64) : Except String (List UInt64) := do
  if !StrSpec.start a then throw "start"
  let some b := StrSpec.strs a | throw "text"
  let some b := PropSpec.props b | throw "mixed"
  let some b := frame (b.length + 1) b 0 [] | throw "scope"
  let some b := SmlSpec.sml b | throw "small"
  let some b := DotSpec.dots b | throw "dots"
  let some b := PrjSpec.prj b | throw "result-field"
  let some b := OpSpec.ops b | throw "operator"
  let some b := LstSpec.lst b | throw "list"
  let some b := BldSpec.elms b | throw "element"
  let some b := BldSpec.bld b | throw "building"
  let some b := FunSpec.fnDs b | throw "fun"
  let some b := ctrDs b | throw "counter"
  let some b := PipeSpec.pipe b | throw "pipe"
  let some b := ValSpec.vals b | throw "value"
  let some b := cmpDs b | throw "cond"
  let some b := ds0 b | throw "match"
  let some b := dsS b | throw "clause"
  let some b := dsW b | throw "wild"
  let some b := holes (b.length + 1) b 0 | throw "hole"
  let some b := AscSpec.dsA b | throw "let"
  let some b := NameSpec.keep b | throw "name"
  let some b := TypSpec.tyDs (BldSpec.dot8 (b.length + 1) b) | throw "types"
  let some b := BytSpec.byts b | throw "bytes"
  pure b
def words (src : List UInt8) : Except String (List UInt64) := do
  let some a := lexN src | throw "lexer"
  if (desugar a).toOption != ds a then throw "NOT-THE-STAGES-OF-DsSpec.ds"
  desugar a
def stage (src : List UInt8) : Except String Unit := do
  let ts ← words src
  let some toks := tokens ts | throw "tokens"
  let some (ds, p) := pDefs (8 * toks.length + 8) (toks.length + 1) [] toks | throw "parser"
  unless (match ds.getLast? with | some d => isMain d | none => false) do throw "main"
  let own := C.o41 (serialize p)
  let bad := [("number", NumSpec.numOkP p), ("owner", own != []), ("layout", LaySpec.layOk src)].filterMap fun (n, ok) => if ok then none else some n
  unless bad.isEmpty do throw ("+".intercalate bad)
  if C.g41 src own == [] then throw "codegen"
def main (a : List String) : IO Unit := do
  for f in (← IO.FS.lines a[0]!) do
    IO.println s!"{f} {match stage (← IO.FS.readBinFile f).toList with | .ok _ => "ok" | .error e => e}"

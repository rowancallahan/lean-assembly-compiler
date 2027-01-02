/- Testing/nano/lists/lstcode.lean: `lstcode LISTFILE`: per file the list stage's code (`C.t309`) against its rules (`LstSpec.lst`), on the words that reach the stage: `same`, `same, refused`, or
`DIFFERENT`; `no words`: refused before.  UNPROVEN test glue (`LstSound.lean` proves one direction: words of the code are words of the rules). -/
import Nano.Lexer.Typ
import Nano.Lexer.Lay
import Nano.Lexer.DsSpec
import Nano.Expr.ExprSpec
open DsSpec
def main (a : List String) : IO Unit := do
  for f in (← IO.FS.lines a[0]!) do
    let b := (← IO.FS.readBinFile f).toList
    let w := do let t ← ExprSpec.lexN b; let t ← PropSpec.props t; let t ← frame (t.length + 1) t 0 []; let t ← SmlSpec.sml t; let t ← DotSpec.dots t; pure t
    let st (n : String) (c : List UInt64) (r : Option (List UInt64)) : IO Unit := unless r == some c || (r == none && c == []) do IO.println s!"{f} DIFFERENT {n} code {c.length} rules {(r.map (·.length))} at {(r.map fun r => ((c.zip r).takeWhile fun (a, b) => a == b).length)}: {(r.map fun r => let k := ((c.zip r).takeWhile fun (a, b) => a == b).length; (c.drop (k - 8) |>.take 20, r.drop (k - 8) |>.take 20))}"
    match w with
    | none => IO.println s!"{f} no words"
    | some w =>
      let lx := C.s10 b; unless ExprSpec.lexN b == some lx do IO.println s!"{f} DIFFERENT lexer"
      if PrjSpec.noPrj (w.length + 1) w == false then st "prj" (C.t169 16777216 w 0 []) (PrjSpec.prj w)
      match (PrjSpec.prj w).bind OpSpec.ops with
      | none => IO.println s!"{f} refused before"
      | some w => let r := LstSpec.lst w; st "lst" (C.t309 w) r
                  match r with
                  | none => IO.println s!"{f} refused lst"
                  | some w => let r := BldSpec.bld w; st "bld" (C.t430 w) r; IO.println s!"{f} {if r == none then "refused" else if r == some w then "unchanged" else "rewritten"}"

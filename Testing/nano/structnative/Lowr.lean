/- Test glue, proves nothing.  `lowr DIR`: for each DIR/n.src the RULES alone (no code of nano's): the lowered text n.low, or why it is refused.  For trying a change of
the rules before its code is written: `RULES=1` in chk.py compiles n.low with the compiler as it is.  Built by `ROOTMOD=Lowr build.sh`.
`lowr DIR code`: also fails unless the CODE of the layout check and of the types stage (`C.l10`, `C.t255`) gives the same as the rules: a test before the proof. -/
import Nano.Lexer.Typ
import Nano.Lexer.Lay
import Nano.Lexer.TypSpec
import Nano.Lexer.NlSpec
import Nano.Lexer.DsSpec
import Nano.Lexer.LaySpec
import Nano.Lexer.NameSpec
import Nano.Lexer.PropSpec
import Nano.Parser.ParSpec
namespace Flat
open ParSpec (Tok)
def rules (code : Bool) (x : List UInt8) : Except String (List UInt64) := do
  let some t0 := LexSpec.lexS x.length (x.length + 2) [] x | throw "lex"
  if code && (C.l10 x == 1) != LaySpec.layOk x then throw "DIFFERS layout"
  if !LaySpec.layOk x then throw "layout"
  let ts ← if LexSpec.bal t0 then pure t0 else match LexSpec.lexS x.length (x.length + (LaySpec.sites x).length + 2) (LaySpec.sites x) x with
    | some t => pure t | none => throw "sites"
  if !StrSpec.start ts then throw "start"
  let some a := StrSpec.strs ts | throw "texts"
  let some a := PropSpec.props a | throw "spellings"
  let some a := DsSpec.dsN a | throw "desugar"
  let some a := AscSpec.dsA a | throw "typedlet"
  let some a := NameSpec.keep a | throw "defnames"
  if code && C.t255 a != (TypSpec.tyDs a).getD [] then throw "DIFFERS types"
  let some o := TypSpec.tyDs a | throw "types"
  pure o
def spell (n : List Nat) : List UInt8 :=
  let odd := [(35, "h_"), (36, "d_"), (46, "__"), (64, "a_"), (37, "p_"), (38, "n_"), (58, "c_"), (32, "s_")]
  if n.any fun b => (odd.lookup b).isSome then "z_".toUTF8.toList ++ n.flatMap fun b => match odd.lookup b with | some s => s.toUTF8.toList | none => [b.toUInt8] else n.map (·.toUInt8)
def render (ts : List Tok) : List UInt8 := ts.flatMap fun t => match t with
  | .k 1 => "\ndef".toUTF8.toList
  | .k t => 32 :: ((LexSpec.opTable ++ LexSpec.kwTable).find? (fun e => e.2.toNat == t)).get!.1
  | .num n => 32 :: (toString n).toUTF8.toList
  | .id n => 32 :: spell n
end Flat
def main (a : List String) : IO Unit := do
  for d in (← System.FilePath.readDir a[0]!) do
    if d.path.extension == some "src" then
      match Flat.rules (a.length == 2) (← IO.FS.readBinFile d.path).toList with
      | .error e => if e.startsWith "DIFFERS" then throw (IO.userError s!"{d.path}: {e}") else IO.println s!"{d.path.fileStem.get!} REJECT {e}"
      | .ok o => match ParSpec.tokens o with
        | none => IO.println s!"{d.path.fileStem.get!} TOKENS"
        | some t => do IO.FS.writeBinFile (d.path.withExtension "low") ⟨(Flat.render t).toArray⟩; IO.println s!"{d.path.fileStem.get!} LOWERED"

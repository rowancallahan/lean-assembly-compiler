/- Test glue, proves nothing.  `flat DIR`: for each DIR/n.src runs nano's front end twice, once as the rules (LaySpec,
LexSpec, DsSpec, ParSpec, NumSpec, ExprSpec) and once as the code (`l10`, `s10`, `t10`), and prints one verdict line: ACCEPT,
REJECT stage, NOTERM (`emitXs` has no term, for a reason that the compiler does not check: it must refuse the program), `CODE refuses` (the rules accept, the code does not), or DISAGREE (a bug).  For an accepted program it writes n.low, the text the desugaring makes, spelled so that Lean reads it. -/
import Nano.Expr.ExprSpec
import Nano.Lexer.NlSpec
import Nano.Lexer.Typ
import Nano.Lexer.Lay
namespace Flat
open ParSpec (Tok)
def rules (x : List UInt8) : Except String (List UInt64) := do
  let some t0 := LexSpec.lexS x.length (x.length + 2) [] x | throw "lex"
  if !LaySpec.layOk x then throw "layout"
  let ts ← if LexSpec.bal t0 then pure t0 else match LexSpec.lexS x.length (x.length + (LaySpec.sites x).length + 2) (LaySpec.sites x) x with
    | some t => pure t | none => throw "sites"
  let some a := PropSpec.props ts | throw "spellings"
  let some a := DsSpec.dsN a | throw "desugar"
  let some a := AscSpec.dsA a | throw "typedlet"
  let some a := NameSpec.keep a | throw "defnames"
  let some o := TypSpec.tyDs a | throw "types"
  pure o
def code (x : List UInt8) : List UInt64 := if C.l10 x == 1 then C.t10 (C.s10 x) else []
def verdict (x : List UInt8) : String × List Tok :=
  let c := code x
  match rules x with
  | .error e => (if c == [] then s!"REJECT {e}" else s!"DISAGREE code accepts, rules: {e}", [])
  | .ok o =>
    if c == [] then ("CODE refuses", []) else if c != o then ("DISAGREE output", []) else
    match ParSpec.tokens o with
    | none => ("DISAGREE tokens", [])
    | some t => match ExprSpec.emitXs x with
      | .error e => if e ∈ ["parse", "main", "num"] then (s!"REJECT2 {e}", []) else (s!"NOTERM {e}", t)
      | .ok _ => ("ACCEPT", t)
/-- `$`, `.`, `@` and `#` in names spelled so that Lean reads them -/
def spell (n : List Nat) : List UInt8 :=
  if n.any (fun b => b = 35 || b = 36 || b = 46 || b = 64) then "z_".toUTF8.toList ++ n.flatMap fun b => if b = 36 then [100, 95] else if b = 46 then [95, 95] else if b = 64 then [97, 95] else if b = 35 then [104, 95] else [b.toUInt8] else n.map (·.toUInt8)
def render (ts : List Tok) : List UInt8 := ts.flatMap fun t => match t with
  | .k 1 => "\ndef".toUTF8.toList
  | .k t => 32 :: ((LexSpec.opTable ++ LexSpec.kwTable).find? (fun e => e.2.toNat == t)).get!.1
  | .num n => 32 :: (toString n).toUTF8.toList
  | .id n => 32 :: spell n
end Flat
def main (a : List String) : IO Unit := do
  for d in (← System.FilePath.readDir a[0]!) do
    if d.path.extension == some "src" then
      let (v, t) := Flat.verdict (← IO.FS.readBinFile d.path).toList
      if !t.isEmpty then
        IO.FS.writeBinFile (d.path.withExtension "low") ⟨(Flat.render t).toArray⟩
      IO.println s!"{d.path.fileStem.get!} {v}"

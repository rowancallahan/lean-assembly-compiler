/- Test glue, proves nothing.  `flat DIR`: for each DIR/n.src runs nano's front end twice, once as the rules (LaySpec,
LexSpec, DsSpec, ParSpec, NumSpec, ExprSpec) and once as the code (`l10`, `s10`, `t10`), and prints one verdict line: ACCEPT,
REJECT stage, NOTERM (`emitXs` has no term, for a reason that the compiler does not check: it must refuse the program), `CODE refuses` (the rules accept, the code does not), or DISAGREE (a bug).  For an accepted program it writes n.low, the text the desugaring makes, spelled so that Lean reads it, and n.rec, its type
records (Nano/Expr/TypeRec.lean): `name | field:type … | the pair that stands for it | encoding`, for an enum `name | constructor … [deriving DecidableEq or BEq] | UInt64 | encoding`. -/
import Nano.Expr.TypeRec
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
  if !StrSpec.start ts then throw "start"
  let some a := StrSpec.strs ts | throw "texts"
  let some a := PropSpec.props a | throw "spellings"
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
  let odd := [(35, "h_"), (36, "d_"), (46, "__"), (64, "a_"), (37, "p_"), (38, "n_"), (58, "c_"), (32, "s_")]
  if n.any fun b => (odd.lookup b).isSome then "z_".toUTF8.toList ++ n.flatMap fun b => match odd.lookup b with | some s => s.toUTF8.toList | none => [b.toUInt8] else n.map (·.toUInt8)
def render (ts : List Tok) : List UInt8 := ts.flatMap fun t => match t with
  | .k 1 => "\ndef".toUTF8.toList
  | .k t => 32 :: ((LexSpec.opTable ++ LexSpec.kwTable).find? (fun e => e.2.toNat == t)).get!.1
  | .num n => 32 :: (toString n).toUTF8.toList
  | .id n => 32 :: spell n
def str (n : List UInt64) : String := if n = [37] then "Bool" else String.ofList (n.map fun c => Char.ofNat c.toNat)   -- `%`: DotSpec.BOOL
def shape : ParSpec.Sh → String | .p a b => s!"({shape a} × {shape b})" | .uw => "UInt64" | .bf => "Buf" | .ls => "List UInt8" | .nt => "Nat" | .b8 => "UInt8" | .big => "a number from 256 on"
def showTy : TypeRec.FieldTy → String | .u64 => "UInt64" | .buf => "Buf" | .list => "List UInt8" | .bytes => "Bytes" | .nat => "Nat" | .named n => str n | .option t => "Option " ++ showTy t
def showRec (r : TypeRec.Rec) : String :=
  let q := fun (q : TypeRec.Equality) => if q = .decidableEq then ["deriving DecidableEq"] else if q = .beq then ["deriving BEq"] else []
  let f := match r.decl with
    | .struct fs => fs.map (fun (n, t) => str n ++ ":" ++ showTy t)
    | .enum cs e => cs.map str ++ q e
    | .bool => ["false", "true"]
    | .sum cs e => cs.map (fun (n, gs) => str n ++ "(" ++ ", ".intercalate (gs.flatMap fun g => g.fields.map fun x => str x.1 ++ ":" ++ showTy g.type) ++ ")") ++ q e
    | .option t => ["none", "some(val:" ++ showTy t ++ ")"]
  s!"{match r.decl with | .option t => showTy (.option t) | _ => str r.name} | {" ".intercalate f} | {shape r.stands} | {match r.encoding with | .undefined => "undefined"}\n"
end Flat
def main (a : List String) : IO Unit := do
  for d in (← System.FilePath.readDir a[0]!) do
    if d.path.extension == some "src" then
      let (v, t) := Flat.verdict (← IO.FS.readBinFile d.path).toList
      if !t.isEmpty then
        IO.FS.writeBinFile (d.path.withExtension "low") ⟨(Flat.render t).toArray⟩
      if v == "ACCEPT" then
        let some rs := TypeRec.typeRecs (← IO.FS.readBinFile d.path).toList | throw (IO.userError s!"{d.path}: accepted, but no type records")
        IO.FS.writeFile (d.path.withExtension "rec") (String.join (rs.map Flat.showRec))
      IO.println s!"{d.path.fileStem.get!} {v}"

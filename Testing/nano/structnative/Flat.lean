/- Test glue for Nano/Lexer/TypSpec.lean, the types stage, until the lexer and the layout check know its words: reads a
text with StructSpec's test lexer, runs the real desugar stages and the real types stage, then the checks of `emitXs`. -/
import StructSpec
import Nano.Expr.ExprSpec
import Nano.Lexer.TypSpec
import Nano.Lexer.Typ
namespace Flat
def toW : StructSpec.Tok → List UInt64
  | .k 100 => [100] | .k 101 => [82] | .k 102 => [83] | .k 103 => [84] | .k 104 => [85] | .k 105 => [86]
  | .k t => [t.toUInt64]
  | .num n => 5 :: (List.range 8).map fun i => ((n >>> (8 * i)) % 256).toUInt64
  | .id n => if n = StructSpec.STRUCTURE then [87] else if n = StructSpec.WHERE then [88] else
      14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0]
  | .sc o n => (if o then 48 else 49) :: 14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0]
open StructSpec in
/-- dotted names become one token; braces become `( ⟨'` … `⟩' )`; `{ p with` its own marker -/
def merge : Nat → List StructSpec.PT → List StructSpec.PT
  | 0, _ => []
  | f + 1, a :: b :: c :: r =>
    match a.t, b.t, c.t with
    | .id x, .k 100, .id y => if (y.map (·.toNat)).contains 46 then a :: merge f (b :: c :: r) else merge f ({ a with t := .id (x ++ 46 :: y) } :: r)
    | .id x, .k 100, .num y => merge f ({ a with t := .id (x ++ 46 :: (toString y).toUTF8.toList) } :: r)
    | _, _, _ => a :: merge f (b :: c :: r)
  | _, l => l
open StructSpec in
def norm : Nat → List StructSpec.PT → List StructSpec.PT
  | 0, _ => []
  | _, [] => []
  | f + 1, a :: r => match a.t with
    | .k 101 => (match r with
      | b :: c :: r' => (match b.t with
        | .id _ => if c.t = .id StructSpec.WITH then { a with t := .k 6 } :: { a with t := .k 105 } :: b :: norm f r' else { a with t := .k 6 } :: a :: norm f r
        | _ => { a with t := .k 6 } :: a :: norm f r)
      | _ => { a with t := .k 6 } :: a :: norm f r)
    | .k 103 => { a with t := .k 6 } :: a :: norm f r
    | .k 102 | .k 104 => a :: { a with t := .k 7 } :: norm f r
    | _ => a :: norm f r
/-- offsets: masked text position of each source offset is by column-preserving masking; sites of the masked text -/
def mask2 (bl : List (Nat × Nat)) (src : List UInt8) : List UInt8 × List Nat :=
  let rec go : Nat → List UInt8 → List UInt8 → List Nat → List UInt8 × List Nat
    | _, [], a, o => (a.reverse, o.reverse)
    | i, b :: r, a, o =>
      if bl.any (fun (s, e) => s ≤ i && i < e) then
        (if b = 10 then go (i + 1) r (10 :: a) (i :: o) else if LaySpec.cw b.toNat = 0 then go (i + 1) r a o else go (i + 1) r (32 :: a) (i :: o))
      else if b = 123 then go (i + 1) r (40 :: a) (i :: o)
      else if b = 125 then go (i + 1) r (41 :: a) (i :: o)
      else if b = 46 then go (i + 1) r (95 :: a) (i :: o)
      else if b = 226 ∧ r.take 2 = [159, 168] then go (i + 1) r (40 :: a) (i :: o)
      else if b = 226 ∧ r.take 2 = [159, 169] then go (i + 1) r (41 :: a) (i :: o)
      else if (b = 159 ∧ (r.head? = some 168 ∨ r.head? = some 169)) ∨ ((b = 168 ∨ b = 169)) then go (i + 1) r a o
      else go (i + 1) r (b :: a) (i :: o)
  go 0 src [] []
def withSites (sites : List Nat) (pts : List StructSpec.PT) : List StructSpec.PT :=
  pts.flatMap fun p => if sites.contains p.off then [{ p with t := .k 13 }, p] else [p]
def cnt (pts : List StructSpec.PT) (k : Nat) : Nat := (pts.filter fun p => p.t == .k k).length
open ParSpec (Tok)
def lower (src : List UInt8) : Except String (List Tok) := do
  let some pts := StructSpec.lexS (src.length + 1) src none 0 0 [] | throw "lex"
  let some bl := StructSpec.blocks pts | throw "blocks"
  let (mk, off) := mask2 bl src
  if !LaySpec.layOk mk then throw "layout"
  if !StructSpec.braceOk pts [] then throw "brace"
  let pts := if cnt pts 13 = cnt pts 2 then pts else withSites ((LaySpec.sites mk).map fun i => off.getD i 0) pts
  let pts := norm (2 * pts.length + 2) (merge (pts.length + 2) pts)
  if pts.any (fun p => p.t == .k 100) then throw "dot"
  let some ws := DsSpec.ds (pts.flatMap fun p => toW p.t) | throw "desugar"
  -- the stage's code and its rules must agree; the code may only refuse more
  let c := C.t255 ws
  let some o := TypSpec.tyDs ws | (if c = [] then throw "types" else throw "DISAGREE code accepts")
  if c = [] then throw "CODE refuses"
  if c ≠ o then throw s!"DISAGREE output at {(c.zip o).findIdx? (fun e => e.1 != e.2)}: code {(c.drop (((c.zip o).findIdx? (fun e => e.1 != e.2)).getD 0 - 12)).take 40} rules {(o.drop (((c.zip o).findIdx? (fun e => e.1 != e.2)).getD 0 - 12)).take 40}"
  let some toks := ParSpec.tokens o | throw "tokens"
  pure toks
def fin2 (toks : List Tok) : Except String Nat := do
  let some (ds, as) := ParSpec.pDefs (8 * toks.length + 8) (toks.length + 1) [] toks | throw "parse"
  unless (match ds.getLast? with | some d => ParSpec.isMain d | none => false) do throw "main"
  if !NumSpec.numOkP as then throw ("num " ++ " ".intercalate ((ds.zip as).filterMap fun (d, a) => if NumSpec.numOkD (as.map (·.kind)) (as.map (·.nres)) a then none else some (ExprSpec.nameS d.name)))
  let some o := ExprSpec.emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (ExprSpec.sideLets toks, ExprSpec.sideNils toks) | throw "emit"
  if (o.map (·.1)).any ExprSpec.reserved || (o.map (·.1)).eraseDups.length != o.length then throw "names"
  pure o.length
/-- printable text of the lowered program: `$` and `.` in names spelled so that Lean and B2 read them -/
def spell (n : List Nat) : List UInt8 :=
  if n.any (fun b => b = 36 || b = 46 || b = 35) then "z_".toUTF8.toList ++ n.flatMap fun b => if b = 36 then [100, 95] else if b = 46 then [95, 95] else if b = 35 then [104, 95] else [b.toUInt8] else n.map (·.toUInt8)
def render (ts : List Tok) : List UInt8 := ts.flatMap fun t => match t with
  | .k 1 => "\ndef".toUTF8.toList
  | .k t => 32 :: StructSpec.tokText (.k t)
  | .num n => 32 :: (toString n).toUTF8.toList
  | .id n => 32 :: spell n
end Flat
def main (a : List String) : IO Unit := do
  for d in (← System.FilePath.readDir a[0]!) do
    if d.path.extension == some "src" then
      let src := (← IO.FS.readBinFile d.path).toList
      let n := d.path.fileStem.get!
      match Flat.lower src with
      | .error e => IO.println s!"{n} REJECT {e}"
      | .ok t =>
        IO.FS.writeBinFile (d.path.withExtension "low") ⟨(Flat.render t).toArray⟩
        match Flat.fin2 t with
        | .ok _ => IO.println s!"{n} ACCEPT"
        | .error e => IO.println s!"{n} REJECT2 {e}"

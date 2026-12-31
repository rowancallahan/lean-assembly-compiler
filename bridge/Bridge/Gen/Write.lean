/- Bridge.Gen.Write: con-leche `Declaration`s (defs/theorems) → lean4export-format ndjson lines, appended after a
prelude stream. UNTRUSTED: the generator's output is read back by con-leche's own parser, and `GenOkF` compares the
parsed records with the expected ones, so nothing here is relied on. Fails loudly (`throw`) on any form it does not
write (fvar, letE, proj, strVal, other declaration kinds). -/
import Bridge.Sem
import Lean.Data.Json

namespace Bridge.Gen
open ConLeche
open Lean (Json)

structure WS where
  nIn : Nat
  nIl : Nat
  nIe : Nat
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Expr Nat := {}
  out : Array String := #[]

abbrev W := StateT WS (Except String)

def emitLine (j : Json) : W Unit := modify fun s => { s with out := s.out.push j.compress }

partial def wName : Name → W Nat
  | .anonymous => pure 0
  | n => do
    if let some i := (← get).names[n]? then return i
    let j ← match n with
      | .str p s => do let p ← wName p; pure (Json.mkObj [("pre", p), ("str", s)])
      | .num p k => do let p ← wName p; pure (Json.mkObj [("i", k), ("pre", p)])
      | .anonymous => throw "unreachable"
    let s ← get
    let i := s.nIn
    set { s with nIn := i + 1, names := s.names.insert n i }
    let key := match n with | .num .. => "num" | _ => "str"
    emitLine (Json.mkObj [("in", i), (key, j)])
    return i

partial def wLevel : Level → W Nat
  | .zero => pure 0
  | u => do
    if let some i := (← get).levels[u]? then return i
    let (k, v) ← match u with
      | .succ a => do pure ("succ", Json.num (← wLevel a : Nat))
      | .max a b => do pure ("max", Json.arr #[Json.num (← wLevel a : Nat), Json.num (← wLevel b : Nat)])
      | .imax a b => do pure ("imax", Json.arr #[Json.num (← wLevel a : Nat), Json.num (← wLevel b : Nat)])
      | .param n => do pure ("param", Json.num (← wName n))
      | .zero => throw "unreachable"
    let s ← get
    let i := s.nIl
    set { s with nIl := i + 1, levels := s.levels.insert u i }
    emitLine (Json.mkObj [("il", i), (k, v)])
    return i

def binderName : Name := .str .anonymous "x"

partial def wExpr (e : Expr) : W Nat := do
  if let some i := (← get).exprs[e]? then return i
  let (k, v) ← match e with
    | .bvar i => pure ("bvar", Json.num i)
    | .sort u => do pure ("sort", Json.num (← wLevel u))
    | .const n us => do
      let n ← wName n
      let us ← us.mapM wLevel
      pure ("const", Json.mkObj [("name", n), ("us", Json.arr (us.toArray.map (fun k : Nat => Json.num k)))])
    | .app f a => do
      let f ← wExpr f
      let a ← wExpr a
      pure ("app", Json.mkObj [("arg", a), ("fn", f)])
    | .lam t b => do
      let t ← wExpr t; let b ← wExpr b; let x ← wName binderName
      pure ("lam", Json.mkObj [("binderInfo", "default"), ("body", b), ("name", x), ("type", t)])
    | .forallE t b => do
      let t ← wExpr t; let b ← wExpr b; let x ← wName binderName
      pure ("forallE", Json.mkObj [("binderInfo", "default"), ("body", b), ("name", x), ("type", t)])
    | .lit (.natVal k) => pure ("natVal", Json.str (toString k))
    | .letE t v b => do
      let t ← wExpr t; let v ← wExpr v; let b ← wExpr b; let x ← wName binderName
      pure ("letE", Json.mkObj [("body", b), ("name", x), ("nondep", false), ("type", t), ("value", v)])
    | .proj s i a => do
      let s ← wName s; let a ← wExpr a
      pure ("proj", Json.mkObj [("idx", i), ("struct", a), ("typeName", s)])
    | .lit (.byteArrayVal _) => throw "wExpr: byte array"
    | .lit (.strVal str) => pure ("strVal", Json.str str)
    | .fvar .. => throw s!"wExpr: fvar"
  let s ← get
  let i := s.nIe
  set { s with nIe := i + 1, exprs := s.exprs.insert e i }
  emitLine (Json.mkObj [("ie", i), (k, v)])
  return i

def wDecl : Declaration → W Unit
  | .defnDecl cv v h => do
    let n ← wName cv.name; let ls ← cv.levelParams.mapM wName
    let t ← wExpr cv.type; let v ← wExpr v
    let hj : Json := match h with
      | .opaque => "opaque" | .abbrev => "abbrev" | .regular k => Json.mkObj [("regular", k)]
    emitLine (Json.mkObj [("def", Json.mkObj [("all", Json.arr #[n]), ("hints", hj),
      ("levelParams", Json.arr (ls.toArray.map (fun k : Nat => Json.num k))), ("name", n), ("safety", "safe"), ("type", t), ("value", v)])])
  | .thmDecl cv v => do
    let n ← wName cv.name; let ls ← cv.levelParams.mapM wName
    let t ← wExpr cv.type; let v ← wExpr v
    emitLine (Json.mkObj [("thm", Json.mkObj [("all", Json.arr #[n]),
      ("levelParams", Json.arr (ls.toArray.map (fun k : Nat => Json.num k))), ("name", n), ("type", t), ("value", v)])])
  | _ => throw "wDecl: only defs and theorems"

/-- the next free name/level/expr ids after a prelude stream's lines (ids are dense from 1/1/0) -/
def nextIds (lines : Array String) : Except String (Nat × Nat × Nat) := do
  let mut a := 1; let mut b := 1; let mut c := 0
  for l in lines do
    if l.isEmpty then continue
    let j ← Json.parse l
    if let .ok i := j.getObjValAs? Nat "in" then a := max a (i + 1)
    if let .ok i := j.getObjValAs? Nat "il" then b := max b (i + 1)
    if let .ok i := j.getObjValAs? Nat "ie" then c := max c (i + 1)
  return (a, b, c)

/-- the prelude's name ids of the given top-level names (single-component) -/
def nameIds (lines : Array String) (ns : List String) : Except String (List Nat) := do
  let mut r := []
  for l in lines do
    if l.isEmpty then continue
    let j ← Json.parse l
    if let .ok i := j.getObjValAs? Nat "in" then
      if let .ok s := j.getObjVal? "str" then
        if (s.getObjValAs? Nat "pre").toOption == some 0 then
          if let .ok str := s.getObjValAs? String "str" then
            if ns.contains str then r := i :: r
  return r

/-- drop the prelude's def/thm records whose name id is in `ids` -/
def dropDecls (lines : Array String) (ids : List Nat) : Except String (Array String) := do
  let mut r := #[]
  for l in lines do
    if l.isEmpty then continue
    let j ← Json.parse l
    let rec' := (j.getObjVal? "def").toOption <|> (j.getObjVal? "thm").toOption
    match rec' with
    | some d =>
      let n ← d.getObjValAs? Nat "name"
      if !ids.contains n then r := r.push l
    | none => r := r.push l
  return r

/-- the prelude lines followed by the declarations' records -/
def writeAll (prelude : Array String) (ds : List Declaration) : Except String String := do
  let (a, b, c) ← nextIds prelude
  let (_, s) ← (ds.forM wDecl).run { nIn := a, nIl := b, nIe := c }
  return "\n".intercalate (prelude ++ s.out).toList ++ "\n"

end Bridge.Gen

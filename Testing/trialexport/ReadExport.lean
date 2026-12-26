/- TRIAL PROTOTYPE (Testing/notes/TRIAL_EXPORT.md). Not proved, and not trusted by PtProof.lean: a wrong table or text only
makes that proof fail. Lean's export (`leanexport`, lean4export format 3.1.0; the format is read here, no code copied)
→ nano's table `ExprSpec.X` → nano text (`ExprSpec.decProg`) → re-read by `ExprSpec.emitXs`, which must give the same table.
usage: ReadExport EXPORT.ndjson OUT.nano OUT_table.lean NAMESPACE
Rules (D2/D3): a non-recursive one-constructor type = nested `Prod`; `S.mk` = `Prod.mk`; `.proj` and `S.casesOn` = `Prod.casesOn`;
a def with an `eq_def` theorem is read from its right side; matchers are unfolded; dots in names become `_`. -/
import Lean
import Nano.Expr.DecSpec
open Lean ExprSpec

structure Exp where
  names : Std.HashMap Nat Name := {(0, .anonymous)}
  lvls : Std.HashMap Nat Level := {(0, .zero)}
  exprs : Std.HashMap Nat Expr := {}
  defs : Std.HashMap Name (List Name × Expr × Expr) := {}  -- level names, type, value
  thms : Std.HashMap Name Expr := {}                       -- statement
  structs : Std.HashMap Name (Name × List Expr) := {}      -- constructor, field types

def nat! (j : Json) (k : String) : Nat := ((j.getObjValAs? Nat k).toOption).get!
def nats! (j : Json) (k : String) : List Nat := ((j.getObjValAs? (List Nat) k).toOption).get!

def piArgs : Expr → List Expr | .forallE _ t b _ => t :: piArgs b | _ => []

def Exp.line (s : Exp) (j : Json) : Exp := Id.run do
  let n (o : Json) (k : String) := s.names[nat! o k]!
  let e (o : Json) (k : String) := s.exprs[nat! o k]!
  if let .ok i := j.getObjValAs? Nat "in" then
    if let .ok o := j.getObjVal? "str" then
      return { s with names := s.names.insert i (.str (n o "pre") (o.getObjValAs? String "str").toOption.get!) }
    let o := (j.getObjVal? "num").toOption.get!
    return { s with names := s.names.insert i (.num (n o "pre") (nat! o "i")) }
  if let .ok i := j.getObjValAs? Nat "il" then
    let l := if let .ok k := j.getObjValAs? Nat "succ" then .succ s.lvls[k]!
      else if let .ok [a, b] := j.getObjValAs? (List Nat) "max" then .max s.lvls[a]! s.lvls[b]!
      else if let .ok [a, b] := j.getObjValAs? (List Nat) "imax" then .imax s.lvls[a]! s.lvls[b]!
      else .param (n j "param")
    return { s with lvls := s.lvls.insert i l }
  if let .ok i := j.getObjValAs? Nat "ie" then
    let x : Expr :=
      if let .ok k := j.getObjValAs? Nat "bvar" then .bvar k
      else if let .ok k := j.getObjValAs? Nat "sort" then .sort s.lvls[k]!
      else if let .ok o := j.getObjVal? "const" then .const (n o "name") ((nats! o "us").map (s.lvls[·]!))
      else if let .ok o := j.getObjVal? "app" then .app (e o "fn") (e o "arg")
      else if let .ok o := j.getObjVal? "lam" then .lam `a (e o "type") (e o "body") .default
      else if let .ok o := j.getObjVal? "forallE" then .forallE `a (e o "type") (e o "body") .default
      else if let .ok o := j.getObjVal? "letE" then .letE `a (e o "type") (e o "value") (e o "body") true
      else if let .ok o := j.getObjVal? "proj" then .proj (n o "typeName") (nat! o "idx") (e o "struct")
      else if let .ok k := j.getObjValAs? String "natVal" then .lit (.natVal k.toNat!)
      else .lit (.strVal "string literal")
    return { s with exprs := s.exprs.insert i x }
  if let .ok o := j.getObjVal? "def" then
    return { s with defs := s.defs.insert (n o "name") ((nats! o "levelParams").map (s.names[·]!), e o "type", e o "value") }
  if let .ok o := j.getObjVal? "thm" then return { s with thms := s.thms.insert (n o "name") (e o "type") }
  if let .ok o := j.getObjVal? "inductive" then
    let t := ((o.getObjValAs? (List Json) "types").toOption.get!)
    let c := ((o.getObjValAs? (List Json) "ctors").toOption.get!)
    if let ([t], [c]) := (t, c) then
      let fs := piArgs (e c "type"); let nm := n t "name"
      if nat! c "numParams" == 0 && !fs.isEmpty && !fs.any (·.find? (·.isConstOf nm) |>.isSome) then
        return { s with structs := s.structs.insert nm (n c "name", fs) }
  return s

/-- constants nano has itself (never translated) -/
def base : List Name := [``UInt64, ``UInt8, ``Nat, ``List, ``Prod, ``Bool]

abbrev M := StateT (Array (String × X × X) × List Name) (Except String)

def nmS (n : Name) : String := n.toString.replace "." "_"

def eqRhs : Expr → Option Expr
  | .forallE _ t b _ => do some (.lam `a t (← eqRhs b) .default)
  | e => e.eq?.map (·.2.2)

/-- unfold the matchers and beta-reduce -/
partial def norm (s : Exp) (e : Expr) : Expr :=
  let f := e.getAppFn; let as := e.getAppArgs
  match f with
  | .const (.str p x) us =>
    if x.startsWith "match_" then
      let (ls, _, v) := s.defs[Name.str p x]!
      norm s ((v.instantiateLevelParams ls us).beta as)
    else mkAppN f (as.map (norm s))
  | .lam .. => if as.isEmpty then (match f with | .lam n t b i => .lam n (norm s t) (norm s b) i | _ => e) else norm s (f.beta as)
  | .forallE n t b i => .forallE n (norm s t) (norm s b) i
  | .letE n t v b d => .letE n (norm s t) (norm s v) (norm s b) d
  | .proj n i x => mkAppN (.proj n i (norm s x)) (as.map (norm s))
  | _ => mkAppN f (as.map (norm s))

/-- `Prod.casesOn` chain: open the nested pair `x : T₁ × (T₂ × …)`; `k` sees the fields as the bvars n-1 … 0 of a body
with `2(n-1)` binders; `body` is written for exactly the n fields and is re-indexed -/
def openTup (r : X) : List X → X → X → X
  | [a, b], x, body => apps (.c "Prod.casesOn" [1, 0, 0]) [a, b, .lam (apps (.c "Prod" [0, 0]) [a, b]) r, x, .lam a (.lam b body)]
  | a :: ts, x, body =>
    let rec ty : List X → X | [t] => t | t :: ts => apps (.c "Prod" [0, 0]) [t, ty ts] | [] => .nat 0
    -- body : fields f₀ … f_{n-1}; after opening `x` as (f₀, rest), open `rest` (bvar 0) under one more binder
    apps (.c "Prod.casesOn" [1, 0, 0]) [a, ty ts, .lam (apps (.c "Prod" [0, 0]) [a, ty ts]) r, x,
      .lam a (.lam (ty ts) (openTup r ts (.bv 0) (body.lift 1 ts.length)))]
  | _, _, body => body

def tupX (mk : X → X → X) : List X → X | [a] => a | a :: as => mk a (tupX mk as) | [] => .nat 0

/-- the type and the term of a constructor application -/
def mkTup : List X → List X → X × X
  | [t], [x] => (t, x)
  | t :: ts, x :: xs => let (u, y) := mkTup ts xs; (apps (.c "Prod" [0, 0]) [t, u], apps (.c "Prod.mk" [0, 0]) [t, u, x, y])
  | _, _ => (.nat 0, .nat 0)

def stripE : Nat → Expr → Option Expr | 0, e => some e | k + 1, .lam _ _ b _ => stripE k b | _, _ => none

mutual
partial def tyX (s : Exp) (e : Expr) : M X := do
  if let .const n [] := e.getAppFn then
    if let some (_, fs) := s.structs[n]? then
      if !base.contains n then return tupX (fun a b => apps (.c "Prod" [0, 0]) [a, b]) (← fs.mapM (tyX s))
  goX s e

partial def goX (s : Exp) (e : Expr) : M X := do
  match e with
  | .bvar i => return .bv i
  | .lit (.natVal k) => return .nat k
  | .lam _ t b _ => return .lam (← tyX s t) (← goX s b)
  | .forallE _ t b _ => return .pi (← tyX s t) (← tyX s b)
  | .letE _ t v b _ => return .lt true (← tyX s t) (← goX s v) (← goX s b)
  | .proj n i x =>
    let some (_, fs) := s.structs[n]? | throw s!"proj of {n}"
    let ts ← fs.mapM (tyX s)
    if ts.length = 1 then goX s x else
    return openTup ts[i]! ts (← goX s x) (.bv (ts.length - 1 - i))
  | .app .. | .const .. =>
    let f := e.getAppFn; let as := e.getAppArgs.toList
    let .const n us := f | throw s!"head {f}"
    if let some (_, fs) := s.structs[n]? then if !base.contains n then let _ := fs; return ← tyX s e
    if let some (.str p k) := some n then
      if let some (c, fs) := s.structs[p]? then
        if n == c then
          let xs ← as.mapM (goX s); let ts ← fs.mapM (tyX s)
          if xs.length ≠ ts.length then throw s!"constructor {n} not applied"
          return (mkTup ts xs).2
        if k == "casesOn" then
          let [.lam _ _ r _, x, alt] := as | throw s!"{n} shape"
          let some b := stripE fs.length alt | throw s!"{n} arm"
          return openTup (← tyX s r) (← fs.mapM (tyX s)) (← goX s x) (← goX s b)
    let own := s.defs.contains n && !prelude n
    if own then need s n
    let ls ← us.mapM fun l => match l.toNat with | some k => pure k | none => throw s!"level {l}"
    return apps (.c (if own then nmS n else n.toString) ls) (← as.mapM (goX s))
  | e => throw s!"outside the fragment: {e}"

/-- a constant nano already has: its prelude, or a constant of the emitter's fragment -/
partial def prelude (n : Name) : Bool := reserved n.toString && !(n.toString.contains '.') || fragNames.contains n.toString
  || [`UInt64.instOfNat, `BEq.beq, `LT.lt, `UInt64.decLt, `Nat.decLt, `Std.PreorderPackage.toBEq].contains n

/-- emit the def `n` (after the defs it uses) -/
partial def need (s : Exp) (n : Name) : M Unit := do
  if (← get).2.contains n then return
  modify fun (o, d) => (o, n :: d)
  let (_, ty, v) := s.defs[n]!
  let v := match s.thms[Name.str n "eq_def"]? with | some t => (eqRhs t).get! | none => v
  let r := (← tyX s ty, ← goX s (norm s v))
  modify fun (o, d) => (o.push (nmS n, r), d)
end

def showXs (x : X) : String := (toString (repr x)).replace "ExprSpec.X." "."

def main : List String → IO Unit
  | [inp, txt, tab, ns] => do
    let mut s : Exp := {}
    for l in (← IO.FS.lines inp) do
      if !l.isEmpty then s := s.line (← IO.ofExcept (Json.parse l))
    let (_, o, _) ← IO.ofExcept ((need s `m).run (#[], []))
    let o := o.toList
    let some t := decProg o | throw (IO.userError "decProg: outside the slice")
    IO.FS.writeFile txt t
    let o' ← match emitXs t.toUTF8.toList with
      | .ok o' => pure o' | .error e => throw (IO.userError s!"emitXs rejects its own text: {e}\n{t}")
    unless o' == o do
      for (a, b) in o.zip o' do if a != b then IO.eprintln s!"{a.1}\n export {a.2.1.ser} | {a.2.2.ser}\n emitXs {b.2.1.ser} | {b.2.2.ser}"
      throw (IO.userError "emitXs reads the text as another table")
    IO.FS.writeFile tab <| s!"/- GENERATED by ReadExport.lean: the nano text and its table. -/\nimport Nano.Expr.ExprSpec\nnamespace {ns}\nopen ExprSpec\n" ++
      s!"/-- the nano text (OUT.nano), as bytes: the kernel needs much longer to turn a String into bytes -/\ndef src : List UInt8 := {t.toUTF8.toList}\n" ++
      String.join (o.map fun (n, a, b) => s!"def T_{n} : X := {showXs a}\ndef X_{n} : X := {showXs b}\n") ++
      "def table : List (String × X × X) := [" ++ ", ".intercalate (o.map fun (n, _) => s!"(\"{n}\", T_{n}, X_{n})") ++ s!"]\nend {ns}\n"
    IO.println s!"ok: {o.length} defs, {t.utf8ByteSize} bytes of nano text"
  | _ => throw (IO.userError "usage: ReadExport EXPORT.ndjson OUT.nano OUT_table.lean NAMESPACE")

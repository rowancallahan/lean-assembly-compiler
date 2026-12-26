/- TRIAL PROTOTYPE (Testing/notes/TRIAL_EXPORT.md). Not proved, and not trusted by PtProof.lean: a wrong table or text only
makes that proof fail. Lean's export (`leanexport`, lean4export format 3.1.0; the format is read here, no code copied)
→ nano's table `ExprSpec.X` → nano text (`ExprSpec.decProg`) → re-read by `ExprSpec.emitXs`, which must give the same table.
usage: ReadExport EXPORT.ndjson OUT.nano OUT_table.lean NAMESPACE
Rules (D2/D3): a non-recursive one-constructor type = nested `Prod`; `S.mk` = `Prod.mk`; `.proj` and `S.casesOn` = `Prod.casesOn`;
more constructors (enums, `Option`): a `UInt64` tag, then the fields; `casesOn` = an `ite` chain on the tag;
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
  inds : Std.HashMap Name (Nat × List (Name × Expr)) := {} -- non-recursive types: parameter count, constructors with types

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
    if let ([t], c0 :: _) := (t, c) then
      let nm := n t "name"; let np := nat! c0 "numParams"
      let cs := c.map fun c => (n c "name", e c "type")
      if nat! t "numIndices" == 0 && !cs.any (fun (_, ty) => ((piArgs ty).drop np).any (·.find? (·.isConstOf nm) |>.isSome)) then
        return { s with inds := s.inds.insert nm (np, cs) }
  return s

/-- constants nano has itself (never translated) -/
def base : List Name := [``UInt64, ``UInt8, ``Nat, ``List, ``Prod, ``Bool]

abbrev M := StateT (Array (String × X × X) × List Name) (Except String)

def nmS (n : Name) : String := n.toString.replace "." "_"

/-- the field types of the constructors of `n` at parameters `ps` (none: not a translated type) -/
def Exp.fields (s : Exp) (n : Name) (ps : List Expr) : Option (List (Name × List Expr)) := do
  if base.contains n then none else
  let (np, cs) ← s.inds[n]?
  if np > ps.length then none else
  let rec go : List Expr → Expr → Expr | p :: ps, .forallE _ _ b _ => go ps (b.instantiate1 p) | _, t => t
  some (cs.map fun (c, t) => (c, piArgs (go (ps.take np) t)))

def eqRhs : Expr → Option Expr
  | .forallE _ t b _ => do some (.lam `a t (← eqRhs b) .default)
  | e => e.eq?.map (·.2.2)

/-- a constant nano already has: its prelude, or a constant of the emitter's fragment -/
def prelude (n : Name) : Bool := reserved n.toString && !(n.toString.contains '.') || fragNames.contains n.toString
  || n.toString == "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64"
  || [`UInt64.instOfNat, `BEq.beq, `LT.lt, `UInt64.decLt, `Nat.decLt, `Std.PreorderPackage.toBEq,
      `Std.LinearPreorderPackage.toPreorderPackage, `Std.LinearOrderPackage.toLinearPreorderPackage].contains n

/-- unfolded at every use: matchers, polymorphic defs and defs with a function or instance argument -/
def inl (s : Exp) (n : Name) : Bool :=
  if prelude n || n.isAnonymous then false else
  match n, s.defs[n]? with
  | .str _ x, some (ls, ty, _) => x != "casesOn" && (x.startsWith "match_" || !ls.isEmpty ||
      (piArgs ty).any fun t => match t with | .sort _ | .forallE .. => true | _ => false)
  | _, _ => false

def lam1 : Expr → Expr | .lam _ _ b _ => lam1 b | e => e

/-- unfold (see `inl`), take the fields of known instances, inline functions bound by `let`, beta-reduce -/
partial def norm (s : Exp) (e : Expr) : Expr :=
  let f := e.getAppFn; let as := e.getAppArgs
  match f with
  | .const n us =>
    let (ls, _, v) := s.defs.getD n ([], e, e)
    if inl s n then norm s ((v.instantiateLevelParams ls us).beta as)
    else if let some e' := ofRec n us as then norm s e'
    else mkAppN f (as.map (norm s))
  | .lam n t b i => if as.isEmpty then .lam n (norm s t) (norm s b) i else norm s (f.beta as)
  | .forallE n t b i => .forallE n (norm s t) (norm s b) i
  | .letE n t v b d => if v.isLambda then norm s (mkAppN (b.instantiate1 v) as)
    else .letE n (norm s t) (norm s v) (norm s b) d
  | .proj n i x =>
    let x := norm s x
    match x.getAppFn with
    | .const c us =>
      if (s.inds[n]?.any fun (_, cs) => cs.any (·.1 == c)) then norm s (mkAppN x.getAppArgs[s.inds[n]!.1 + i]! as)
      else if n != `Prod && (s.defs.contains c && !(lam1 s.defs[c]!.2.2).isProj && isInst x) then
        let (ls, _, v) := s.defs[c]!
        norm s (mkAppN (.proj n i ((v.instantiateLevelParams ls us).beta x.getAppArgs)) as)
      else mkAppN (.proj n i x) (as.map (norm s))
    | _ => mkAppN (.proj n i x) (as.map (norm s))
  | _ => mkAppN f (as.map (norm s))
where
  /-- `S.rec` of a non-recursive `S`, or a `casesOn` with arguments after its arms (Lean 4.35's `_sparseCasesOn`, for a `match`
  with `_`): `casesOn` with those arguments moved into the arms -/
  ofRec (n : Name) (us : List Level) (as : Array Expr) : Option Expr := do
    let .str p k := n | none
    let (np, cs) ← s.inds[p]?
    if base.contains p || !(k == "rec" || k == "casesOn") then none else
    let nc := cs.length
    if as.size < np + 2 + nc || (k == "casesOn" && as.size == np + 2 + nc) then none else
    let (arms, major) := if k == "rec" then (as.extract (np + 1) (np + 1 + nc), as[np + 1 + nc]!)
      else (as.extract (np + 2) (np + 2 + nc), as[np + 1]!)
    let ex := as.extract (np + 2 + nc) as.size
    let .lam _ tt r _ := as[np]! | none
    let rec dropPi : List Expr → Expr → Expr | x :: xs, .forallE _ _ b _ => dropPi xs (b.instantiate1 (x.liftLooseBVars 0 1)) | _, r => r
    let rec app : Nat → Nat → Expr → Expr
      | 0, d, b => b.beta (ex.map (·.liftLooseBVars 0 d))
      | j + 1, d, .lam n t b i => .lam n t (app j (d + 1) b) i
      | _, _, b => b
    let arms := (arms.zip cs.toArray).map fun (a, (_, t)) => app ((piArgs t).length - np) 0 a
    some (mkAppN (.const (.str p "casesOn") us) (as.extract 0 np ++ #[.lam `a tt (dropPi ex.toList r) .default, major] ++ arms))
  /-- an instance constant: its def's type ends in a class application (here: not a def of the program with data result) -/
  isInst (x : Expr) : Bool := match x.getAppFn with
    | .const (.str _ k) _ => k.startsWith "inst" | _ => false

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

def prodX (a b : X) : X := apps (.c "Prod" [0, 0]) [a, b]

def shOf : X → ParSpec.Sh
  | .c "Buf" [] => .bf | .app (.c "List" _) _ => .ls | .c "Nat" [] => .nt
  | .app (.app (.c "Prod" _) a) b => .p (shOf a) (shOf b) | _ => .uw

/-- the unused fields of a sum value -/
def dflt : X → X
  | .c "Buf" [] => .c "bnew" [] | .app (.c "List" l) t => .app (.c "List.nil" l) t
  | .app (.app (.c "Prod" _) a) b => apps (.c "Prod.mk" [0, 0]) [a, b, dflt a, dflt b] | _ => lit .uw 0

/-- rename the bvars `< k` by `f`, the others move from under `k` to under `m` binders -/
def remap (k m : Nat) (f : Nat → Nat) : Nat → X → X
  | d, .bv i => .bv (if i < d then i else if i - d < k then f (i - d) + d else i - k + m)
  | d, .app g a => .app (remap k m f d g) (remap k m f d a)
  | d, .lam t b => .lam (remap k m f d t) (remap k m f (d + 1) b)
  | d, .pi t b => .pi (remap k m f d t) (remap k m f (d + 1) b)
  | d, .lt nd t v b => .lt nd (remap k m f d t) (remap k m f d v) (remap k m f (d + 1) b)
  | _, e => e

/-- `if tag == j then .. else if ..`, the last arm unguarded -/
def chain (r : ParSpec.Sh) (tag : X) (j : Nat) : List X → X
  | [b] => b | b :: bs => iteX r false 1 tag (lit .uw j) b (chain r tag (j + 1) bs) | [] => .nat 0

mutual
/-- one constructor: the product of its fields; more: a `UInt64` tag, then the fields of all constructors -/
partial def tyX (s : Exp) (e : Expr) : M X := do
  let e := norm s e
  if let .const n [] := e.getAppFn then
    if !prelude n && s.defs.contains n then return ← tyX s (s.defs[n]!.2.2.beta e.getAppArgs)
  if let .const n _ := e.getAppFn then
    if let some cs := s.fields n e.getAppArgs.toList then return tupX prodX (← comps s cs)
  goX s e

partial def comps (s : Exp) (cs : List (Name × List Expr)) : M (List X) := do
  let fs ← (cs.flatMap (·.2)).mapM (tyX s)
  return if cs.length = 1 && !fs.isEmpty then fs else U :: fs  -- a one-value type is a word (0)

partial def goX (s : Exp) (e : Expr) : M X := do
  match e with
  | .bvar i => return .bv i
  | .lit (.natVal k) => return .nat k
  | .lam _ t b _ => return .lam (← tyX s t) (← goX s b)
  | .forallE _ t b _ => return .pi (← tyX s t) (← tyX s b)
  | .letE _ t v b _ => return .lt true (← tyX s t) (← goX s v) (← goX s b)
  | .proj n i x =>
    let some cs := s.fields n [] | throw s!"projection of {n}"
    let ts ← comps s cs
    if ts.length = 1 then goX s x else
    return openTup ts[i]! ts (← goX s x) (.bv (ts.length - 1 - i))
  | .app .. | .const .. =>
    let as := e.getAppArgs.toList
    let .const n us := e.getAppFn | throw s!"head {e.getAppFn} in {(toString e).take 600}"
    if (s.fields n as).isSome then return ← tyX s e
    if n == ``ite then if let [t, c, d, a, b] := as then
      return apps (.c "ite" [1]) [← tyX s t, ← goX s c, ← goX s d, ← goX s a, ← goX s b]
    if let .str p k := n then
      if let some (np, _) := s.inds[p]? then
        if let some cs := s.fields p as then
          if let some j := cs.findIdx? (·.1 == n) then
            let ts ← comps s cs; let xs ← (as.drop np).mapM (goX s)
            if xs.length ≠ cs[j]!.2.length then throw s!"constructor {n} not applied"
            if cs.length = 1 then return if xs.isEmpty then lit .uw 0 else (mkTup ts xs).2
            let off := ((cs.take j).map (·.2.length)).sum
            let ds := (ts.drop 1).map dflt
            return (mkTup ts (lit .uw j :: ds.take off ++ xs ++ ds.drop (off + xs.length))).2
          if k == "casesOn" then
            let .lam _ _ r _ :: x :: arms := as.drop np | throw s!"{n} shape"
            let ts ← comps s cs; let N := ts.length; let r ← tyX s r; let x ← goX s x
            let tag := if cs.length = 1 then 0 else 1
            let mut off := tag; let mut bs : List X := []
            for (arm, (_, fs)) in arms.zip cs do
              let nf := fs.length; let o := off
              let some b := stripE nf arm | throw s!"{n} arm"
              bs := bs ++ [remap nf N (fun k => N - 1 - (o + (nf - 1 - k))) 0 (← goX s b)]
              off := off + nf
            let body := if tag = 0 then bs.head! else chain (shOf r) (.bv (N - 1)) 0 bs
            return if N = 1 then .lt true ts[0]! x body else openTup r ts x body
    let own := s.defs.contains n && !prelude n
    if own then need s n
    let ls ← us.mapM fun l => match l.toNat with | some k => pure k | none => throw s!"level {l} of {n}"
    return apps (.c (if own then nmS n else n.toString) ls) (← as.mapM (goX s))
  | e => throw s!"outside the fragment: {e}"

/-- emit the def `n` (after the defs it uses) -/
partial def need (s : Exp) (n : Name) : M Unit := do
  if (← get).2.contains n then return
  modify fun (o, d) => (o, n :: d)
  let (_, ty, v) := s.defs[n]!
  let v := match s.thms[Name.str n "eq_def"]? with | some t => (eqRhs t).get! | none => v
  let r ← tryCatch (do return (← tyX s ty, ← goX s (norm s v))) fun e => throw s!"{n}: {e}"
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
    let some t := decProg o | throw (IO.userError s!"decProg: outside the slice: {(o.filter fun (n, a, b) => (decDef "z" n a b).isNone).map fun (n, a, b) => (n, a.ser, b.ser)}")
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

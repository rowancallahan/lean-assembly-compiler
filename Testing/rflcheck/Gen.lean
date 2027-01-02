/- Gen: writes the check file of a program.  UNTRUSTED: it guesses the typed form of nano's table from the table and the Lean
defs' types; the file it writes is checked by Lean and the kernel. -/
import Lean
import Sound
namespace Rfl.Gen
open Lean Meta Elab Command
open ExprSpec (X)

deriving instance Inhabited for Rfl.Ty
def prodTy : List Ty → Ty | [] => .u64 | [t] => t | t :: ts => .prod t (prodTy ts)

/-- a Lean type and how nano writes it: a shape, or a structure as nested pairs -/
inductive LT | sh (t : Ty) | struct (name : Name) (fields : List (Name × LT))
  deriving Inhabited

partial def LT.ty : LT → Ty
  | .sh t => t
  | .struct _ fs => prodTy (fs.map fun f => f.2.ty)

partial def readTy (e : Expr) : MetaM LT := do
  let e := e.consumeMData
  let (f, as) := e.getAppFnArgs
  match f, as with
  | ``UInt64, _ => pure (.sh .u64)
  | ``UInt8, _ => pure (.sh .u8)
  | ``Bool, _ => pure (.sh .bool)
  | ``Nat, _ => pure (.sh .nat)
  | ``List, #[a] => if a.isConstOf ``UInt8 then pure (.sh .bytes) else if a.isConstOf ``UInt64 then pure (.sh .buf) else throwError "list of {a}"
  | ``Prod, #[a, b] => pure (.sh (.prod (← readTy a).ty (← readTy b).ty))
  | _, _ =>
    if let some (.defnInfo d) := (← getEnv).find? f then return ← readTy d.value
    unless isStructure (← getEnv) f do throwError "type {e} is not read"
    let ctor := getStructureCtor (← getEnv) f
    let fs := getStructureFields (← getEnv) f
    forallTelescope ctor.type fun xs _ => do
      pure (.struct f (← (fs.zip xs).toList.mapM fun (n, x) => do pure (n, ← readTy (← inferType x))))

def dbl (s : String) : String := "(" ++ s ++ ")"

partial def tyS : Ty → String
  | .u64 => ".u64" | .u8 => ".u8" | .bool => ".bool" | .nat => ".nat" | .bytes => ".bytes" | .buf => ".buf"
  | .prod a b => s!"(.prod {tyS a} {tyS b})"
def ctxS (l : List Ty) : String := "[" ++ ", ".intercalate (l.map tyS) ++ "]"

/-- a structure value `v` as nested pairs -/
partial def toPairs (t : LT) (v : String) : Option String :=
  match t with
  | .sh _ => none
  | .struct _ fs =>
    let parts := fs.map fun (n, ft) => let p := s!"{v}.{n}"; (toPairs ft p).getD p
    some (if parts.length = 1 then parts[0]! else dbl (", ".intercalate parts))
/-- nested pairs `v` as the Lean value -/
partial def ofPairs (t : LT) (v : String) : String :=
  match t with
  | .sh _ => v
  | .struct n fs =>
    let k := fs.length
    let parts := fs.mapIdx fun i (_, ft) =>
      let path := v ++ String.join (List.replicate i ".2") ++ (if i + 1 < k then ".1" else "")
      ofPairs ft path
    s!"({n}.mk {" ".intercalate parts})"

structure DefS where
  name : String
  ps : List Ty
  ret : Ty
  lps : List LT
  lret : LT
  user : Bool      -- the Lean def of this name has this type
  propStyle : Bool × Bool  -- the Lean def writes `=`/`≠`, `∧`/`∨` as propositions
  deriving Inhabited

structure Cx where
  defs : List DefS        -- the earlier ones, latest first
  self : Option (DefS × Nat) := none  -- in a loop's step: the def and the counter's place
  base : Nat := 0
  cur : DefS

abbrev G := ReaderT Cx (Except String)

def spine : X → X × List X
  | .app f a => let (h, as) := spine f; (h, as ++ [a])
  | e => (e, [])

/-- the Lean type of a shape -/
partial def tyL : Ty → String
  | .u64 => "UInt64" | .u8 => "UInt8" | .bool => "Bool" | .nat => "Nat" | .bytes => "List UInt8" | .buf => "List UInt64"
  | .prod a b => s!"({tyL a} × {tyL b})"
def tupleS (l : List String) : String := "(" ++ ", ".intercalate (l ++ ["PUnit.unit"]) ++ ")"
def bindS (pre : String) (ts : List Ty) : String := String.join (ts.mapIdx fun i t => s!" ({pre}{i} : {tyL t})")
def names (pre : String) (k : Nat) : List String := (List.range k).map (s!"{pre}{·}")
def patS (l : List String) : String := if l.isEmpty then "_" else "⟨" ++ ", ".intercalate (l ++ ["⟨⟩"]) ++ "⟩"

def varS : Nat → String | 0 => ".z" | n + 1 => s!"(.s {varS n})"
def memS : Nat → String | 0 => ".z" | n + 1 => s!"(.s {memS n})"
def argsS : List String → String | [] => ".nil" | a :: as => s!"(.cons {a} {argsS as})"

def litOf : X → Option (Bool × Nat)
  | e => match spine e with
    | (.c "OfNat.ofNat" _, [.c t _, .nat k, _]) => some (t == "Nat", k)
    | _ => none

def opOf : String → Option String
  | "HAdd.hAdd" => "add" | "HSub.hSub" => "sub" | "HMul.hMul" => "mul" | "HAnd.hAnd" => "and" | "HOr.hOr" => "or"
  | "HXor.hXor" => "xor" | "HDiv.hDiv" => "div" | "HMod.hMod" => "mod" | "HShiftLeft.hShiftLeft" => "shl"
  | "HShiftRight.hShiftRight" => "shr" | _ => none

def binOf (e : X) : Option (String × X × X) :=
  match spine e with
  | (.c n _, [_, _, _, _, a, b]) => (opOf n).map (·, a, b)
  | _ => none

/-- the two sides of a test: `(1, a, b)` is `a == b`, `(2, a, b)` is `a < b` -/
def testOf (c : X) : Option (Nat × X × X) :=
  match spine c with
  | (.c "Eq" _, [_, q, _]) => match spine q with
    | (.c "BEq.beq" _, [_, _, a, b]) => some (1, a, b)
    | _ => none
  | (.c "LT.lt" _, [_, _, a, b]) => some (2, a, b)
  | _ => none

def iteOf (e : X) : Option (X × X × X) :=
  match spine e with
  | (.c "ite" _, [_, c, _, t, f]) => some (c, t, f)
  | _ => none

def isN (k : Nat) (e : X) : Bool := litOf e == some (true, k)

/-- `e` is a number 1 / 0 that stands for a condition -/
partial def isVal (e : X) : Bool :=
  match iteOf e with
  | some (_, t, f) => (isN 1 t || isN 0 t || isVal t) && (isN 1 f || isN 0 f || isVal f)
  | none => false

def tyOfX : X → Bool  -- is it nano's `Nat`
  | .c "Nat" _ => true
  | _ => false

inductive C | cmp (k : String) (t : String) (a b : String) | var (b : String) | and (cs : List C) | or (cs : List C) | not (c : C)
  deriving Inhabited

mutual
partial def C.pe (style : Bool × Bool) : C → String
  | .cmp k t a b =>
    if (k == "eq" || k == "ne") && !style.1 then s!"(.tru (.{k} {t} {a} {b}))" else s!"(.cmp .{k} {t} {a} {b})"
  | .var b => s!"(.tru (.var {b}))"
  | .and cs => if style.2 then C.fold style "and" cs else s!"(.tru {C.be style (.and cs)})"
  | .or cs => if style.2 then C.fold style "or" cs else s!"(.tru {C.be style (.or cs)})"
  | .not c => if style.2 then s!"(.not {C.pe style c})" else s!"(.tru (.not {C.be style c}))"
/-- `∧`, `∨` group to the right -/
partial def C.fold (style : Bool × Bool) (op : String) : List C → String
  | [c] => C.pe style c
  | c :: cs => s!"(.{op} {C.pe style c} {C.fold style op cs})"
  | [] => "?"
/-- `&&`, `||` group to the left -/
partial def C.be (style : Bool × Bool) : C → String
  | .cmp k t a b => if k == "eq" || k == "ne" then s!"(.{k} {t} {a} {b})" else s!"(.dec (.cmp .{k} {t} {a} {b}))"
  | .var b => s!"(.var {b})"
  | .and (c :: cs) => cs.foldl (fun l r => s!"(.and {l} {C.be style r})") (C.be style c)
  | .or (c :: cs) => cs.foldl (fun l r => s!"(.or {l} {C.be style r})") (C.be style c)
  | .not c => s!"(.not {C.be style c})"
  | _ => "?"
end

def findDef (n : String) : G (Nat × DefS) := do
  let ds := (← read).defs
  let some i := ds.findIdx? (·.name == n) | throw s!"no def {n}"
  pure (i, ds[i]!)

def litS (k : Nat) : Ty → G String
  | .u64 => pure s!"(.lit {k})"
  | .u8 => pure s!"(.lit8 {k})"
  | .nat => pure s!"(.litN {k})"
  | .bool => pure s!"(.litB {k == 1})"
  | _ => throw "literal of a wrong type"

def coerce (want : Option Ty) (r : String × Ty) : G (String × Ty) :=
  match want with
  | none => pure r
  | some w =>
    if w == r.2 then pure r
    else if w == .u64 && r.2 == .u8 then pure (s!"(.toU64 {r.1})", w)
    else if w == .u8 && r.2 == .u64 then pure (s!"(.toU8 {r.1})", w)
    else throw s!"{r.1} : {tyS r.2}, wanted {tyS w}"

mutual
/-- the typed term of `e`, in the variables `Γ`, of type `want` if given -/
partial def tm (Γ : List Ty) (want : Option Ty) (e : X) : G (String × Ty) := do
  if let some (isNat, k) := litOf e then
    let t := match want with | some t => t | none => if isNat then .nat else .u64
    return (← litS k t, t)
  match e with
  | .bv i =>
    let some t := Γ[i]? | throw "variable"
    coerce want (s!"(.var {varS i})", t)
  | .lt _ ty v b =>
    let (vs, vt) ← tm Γ (if tyOfX ty then some .nat else none) v
    let (bs, bt) ← tm (vt :: Γ) want b
    pure (s!"(.letE {vs} {bs})", bt)
  | _ =>
    let (h, as) := spine e
    let .c n _ := h | throw "head"
    if let some (op, a, b) := binOf e then
      -- `x &&& 255` around an operator on bytes
      if op == "and" && isN255 b && want != some .u64 then
        if let some (op', a', b') := binOf a then
          if ["add", "sub", "mul", "shl"].contains op' then
            if (← synth Γ a') == .u8 || want == some .u8 then
              let b' := if op' == "shl" then (match binOf b' with | some ("and", x, _) => x | _ => b') else b'
              return ← coerce want (s!"(.bin8 .{op'} {(← tm Γ (some .u8) a').1} {(← tm Γ (some .u8) b').1})", .u8)
        if want == some .u8 && (← synth Γ a) == .u64 then return (s!"(.toU8 {(← tm Γ (some .u64) a).1})", .u8)
      let u8 := want == some .u8 || (want == none && (← synth Γ a) == .u8)
      let b := if u8 && op == "shr" then (match binOf b with | some ("and", x, _) => x | _ => b) else b
      let t : Ty := if u8 then .u8 else .u64
      return ← coerce want (s!"({if u8 then ".bin8" else ".bin"} .{op} {(← tm Γ (some t) a).1} {(← tm Γ (some t) b).1})", t)
    match n, as with
    | "ite", _ =>
      let some (c, t, f) := iteOf e | throw "ite"
      let (ts, tt) ← tm Γ want t
      let (fs, _) ← tm Γ (some tt) f
      -- a `match` on a literal: nano writes the literal left
      if let some (1, l, .bv i) := testOf c then
        if let some (false, k) := litOf l then
          if Γ[i]? == some .u64 then return (s!"(.matchLit {varS i} {k} {ts} {fs})", tt)
      let c ← cond Γ c
      pure (s!"(.ite {C.pe (← read).cur.propStyle c} {ts} {fs})", tt)
    | "Prod.mk", [_, _, a, b] =>
      let (wa, wb) := match want with | some (.prod x y) => (some x, some y) | _ => (none, none)
      let (as', at') ← tm Γ wa a
      let (bs', bt) ← tm Γ wb b
      pure (s!"(.pair {as'} {bs'})", .prod at' bt)
    | "Prod.casesOn", [_, _, _, v, .lam _ (.lam _ b)] =>
      let (vs, .prod l r) ← tm Γ none v | throw "casesOn of no pair"
      let (bs, bt) ← tm (r :: l :: Γ) want b
      pure (s!"(.letPair {vs} {bs})", bt)
    | "List.nil", _ => coerce want (".nil", .bytes)
    | "bnew", [] => coerce want (".bnew", .buf)
    | _, _ =>
      if let some p := prim n then
        let (ps, r) := p
        let args ← (as.zip ps).mapM fun (a, t) => return (← tm Γ (some t) a).1
        return ← coerce want (s!"(.prim .{n} {argsS args})", r)
      let cx ← read
      if let some (d, j) := cx.self then
        if n == d.name then
          unless as[j]? == some (.bv (Γ.length - cx.base)) do throw "recursive call with another counter"
          let args ← ((as.eraseIdx j).zip (d.ps.eraseIdx j)).mapM fun (a, t) => return (← tm Γ (some t) a).1
          return ← coerce want (s!"(.self {argsS args})", d.ret)
      let (i, d) ← findDef n
      unless d.ps.length == as.length do throw s!"arity of {n}"
      let args ← (as.zip d.ps).mapM fun (a, t) => return (← tm Γ (some t) a).1
      coerce want (s!"(.call {memS i} {argsS args})", d.ret)
where
  isN255 (e : X) : Bool := litOf e == some (false, 255)
  prim : String → Option (List Ty × Ty)
    | "rd" => some ([.bytes, .u64], .u64) | "len" => some ([.bytes], .u64) | "len'" => some ([.bytes], .nat)
    | "put" => some ([.bytes, .u64], .bytes) | "bsize" => some ([.buf], .u64) | "bget" => some ([.buf, .u64], .u64)
    | "bset" => some ([.buf, .u64, .u64], .buf) | "bpush" => some ([.buf, .u64], .buf) | _ => none

/-- the type of `e` on its own; a plain number says `u64` -/
partial def synth (Γ : List Ty) (e : X) : G Ty := do
  if (litOf e).isSome then return if (litOf e).get!.1 then .nat else .u64
  match e with
  | .bv i => pure (Γ[i]?.getD .u64)
  | _ =>
    if let some (_, a, b) := binOf e then
      if (← synth Γ a) == .u8 && ((litOf b).isSome || (binOf b).isSome || (← synth Γ b) == .u8) then return .u8
      return .u64
    return (← tm Γ none e).2

/-- the condition that nano's test `c` means -/
partial def cond (Γ : List Ty) (c : X) : G C := do
  let some (k, a, b) := testOf c | throw "condition"
  elem Γ k a b false

partial def elem (Γ : List Ty) (k : Nat) (a b : X) (neg : Bool) : G C := do
  if k == 1 && isN 1 b && isVal a then
    let v ← val Γ a
    return if neg then .not v else v
  if k == 1 && litOf b == some (false, 1) then
    if (← synth Γ a) == .bool then
      let v := C.var (← tm Γ (some .bool) a).1
      return if neg then .not v else v
  let ta ← synth Γ a
  let tb ← synth Γ b
  let t : Ty := if ta == .u8 || tb == .u8 then .u8 else if ta == .nat || tb == .nat then .nat else .u64
  let ts := match t with | .u8 => ".u8" | .nat => ".nat" | _ => ".u64"
  let (x, _) ← tm Γ (some t) a
  let (y, _) ← tm Γ (some t) b
  pure <| match k, neg with
    | 1, false => .cmp "eq" ts x y | 1, true => .cmp "ne" ts x y
    | _, false => .cmp "lt" ts x y | _, true => .cmp "le" ts y x

/-- a number 1 / 0 as a condition -/
partial def val (Γ : List Ty) (e : X) : G C := do
  let some (c, t, f) := iteOf e | throw "value"
  let some (k, a, b) := testOf c | throw "value test"
  -- an `||` chain: `if v == 1 then 1 else rest`
  if k == 1 && isN 1 b && isN 1 t && isVal f then
    let x ← val Γ a
    let rest ← val Γ f
    return match rest with | .or cs => .or (x :: cs) | r => .or [x, r]
  let neg := isN 0 t
  let rest := if neg then f else t
  unless isN 0 (if neg then t else f) do throw "chain"
  let x ← elem Γ k a b neg
  if isN 1 rest then return x
  let r ← val Γ rest
  pure <| match r with | .and cs => .and (x :: cs) | r => .and [x, r]
end

/-- the text, in pieces: one long list literal is too deep for Lean -/
def srcS (b : ByteArray) : String :=
  let l := b.toList
  let k := (l.length + 255) / 256
  let ch := (List.range k).map fun i => s!"def src_{i} : List UInt8 := {((l.drop (256 * i)).take 256).map toString}\n"
  String.join ch ++ s!"def src : List UInt8 := {" ++ ".intercalate ((List.range k).map (s!"src_{·}"))}\n"

def peel : Nat → X → Option X
  | 0, e => some e
  | n + 1, .lam _ b => peel n b
  | _, _ => none

partial def arity : X → Nat
  | .pi _ b => arity b + 1
  | _ => 0

partial def piTys : X → List X × X
  | .pi t b => let (ps, r) := piTys b; (t :: ps, r)
  | e => ([], e)

/-- nano's own type, when the Lean def has another one (a loop that nano made) -/
partial def shapeTy (e : X) : MetaM Ty :=
  match spine e with
  | (.c "UInt64" _, []) => pure .u64
  | (.c "Nat" _, []) => pure .nat
  | (.c "Buf" _, []) => pure .buf
  | (.c "List" _, [_]) => pure .bytes
  | (.c "Prod" _, [a, b]) => return .prod (← shapeTy a) (← shapeTy b)
  | _ => throwError "shape"

partial def Ty.shEq (a : Ty) (e : X) : Bool := Rfl.Ty.x a == e

def styles (c : Name) : MetaM (Bool × Bool) := do
  let env ← getEnv
  let mut used : Array Name := #[]
  let mut todo := [c]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail
    let some ci := env.find? n | continue
    for u in (ci.value?.map (·.getUsedConstants)).getD #[] do
      if !used.contains u then
        used := used.push u
        -- the def's own matchers
        if c.isPrefixOf u then todo := u :: todo
  pure (!used.contains ``BEq.beq && !used.contains ``bne, used.contains ``And || used.contains ``Or || used.contains ``Not)

/-- the Lean def `ns.name` with nano's type `ty` -/
def userSig (name : String) (ty : X) : MetaM (Option (List LT × LT)) := do
  let some ci := (← getEnv).find? ((← getCurrNamespace) ++ name.toName) | return none
  forallTelescope ci.type fun xs r => do
    let ps ← xs.toList.mapM fun x => do readTy (← inferType x)
    let r ← readTy r
    let (tps, tr) := piTys ty
    if ps.length == tps.length && (ps.zip tps).all (fun (p, t) => p.ty.x == t) && r.ty.x == tr then pure (some (ps, r)) else pure none

def pairsName : LT → String
  | .struct n _ => "pairs_" ++ n.toString.replace "." "_"
  | _ => "?"

def isStruct (d : DefS) : Bool := d.lps.any (fun t => t matches .struct ..) || d.lret matches .struct ..

/-- the Lean def `f` applied to `as`, which are values of nano's shapes (a structure is nested pairs) -/
def callS (f : String) (d : DefS) (as : List String) : String :=
  if !d.user then " ".intercalate (f :: as) else
  let call := " ".intercalate (f :: (d.lps.zip as).map fun (t, a) => ofPairs t a)
  match d.lret with
    | .sh _ => call
    | t => s!"({pairsName t} ({call}))"

/-- the function on shapes -/
def targetS (f : String) (d : DefS) : String :=
  if !(d.user && isStruct d) then f else
  let as := names "a" d.ps.length
  if as.isEmpty then callS f d [] else s!"(fun {" ".intercalate as} => {callS f d as})"

/-- a loop count from here on is proved for every count, then instantiated: the kernel would unfold the loop on it -/
def BIG : Nat := 10000

/-- the values of `c` and of the constants under its name (matchers, what structural recursion makes) that it uses -/
def bodies (c : Name) : MetaM (List Expr) := do
  let env ← getEnv
  let mut todo := [c]
  let mut seen : List Name := [c]
  let mut out : List Expr := []
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail
    let some e := (env.find? n).bind (·.value? (allowOpaque := true)) | continue
    out := e :: out
    for u in e.getUsedConstants do
      if c.isPrefixOf u && !seen.contains u then
        seen := u :: seen; todo := u :: todo
  assert! !out.isEmpty
  pure out

/-- the big `Nat` numerals in the Lean def `c` -/
def bigNats (c : Name) : MetaM (List Nat) := do
  let found ← IO.mkRef ([] : List Nat)
  for body in ← bodies c do
    body.forEach fun e => do
      if let some k := e.nat? then
        if e.getAppArgs[0]!.isConstOf ``Nat && BIG ≤ k then found.modify (·.insert k)
  found.get

/-- `slow`: the Lean defs (with the index of their rflcheck def) that have a big numeral or call one that does.  The
kernel would unfold them while it checks a caller, so the caller's theorem first makes them variables, and states
that in an auxiliary lemma (`as_aux_lemma`; without it the variables are beta-reduced away) -/
def hideS (i : Nat) (full : Name) (slow users : List (Name × Nat)) : MetaM (Option String) := do
  let used := (← bodies full).flatMap fun e => e.getUsedConstants.toList
  -- a def with a big numeral of its own: any callee may be the one that gets it
  let candidates := if (← bigNats full).isEmpty then slow else users
  let called := candidates.filter fun c => used.contains c.1
  if called.isEmpty then return none
  let low := called.foldl (fun l c => min l c.2) i
  let deltas := (List.range (i + 1 - low)).map fun k => s!"delta F_{i - k}"
  pure (some ("; ".intercalate (s!"delta {full}" :: deltas ++ called.map fun c => s!"generalize {c.1} = f_{c.2}")))

def gen (textFile out : String) (userText : String) : CommandElabM Unit := do
  let bytes ← IO.FS.readBinFile textFile
  let table ← IO.ofExcept (ExprSpec.emitXs bytes.toList)
  let mut defs : List DefS := []       -- latest first
  let mut body := ""
  let mut sigs : List String := []     -- latest first
  let mut prog := ".nil"
  let mut holds := "trivial"
  let mut report : Array String := #[]
  let mut slow : List (Name × Nat) := []
  let mut users : List (Name × Nat) := []
  body := body ++ "def F_0 : Rfl.FEnv [] := PUnit.unit\n"
  let n := table.length
  for h : i in [0:n] do
    let (name, ty, value) := table[i]
    let isMain := i + 1 == n
    let us ← liftTermElabM (userSig name ty)
    let (tps, tr) := piTys ty
    let (lps, lret) ← match us with
      | some x => pure x
      | none => pure (← liftTermElabM (tps.mapM fun t => LT.sh <$> shapeTy t), LT.sh (← liftTermElabM (shapeTy tr)))
    let full := (← liftTermElabM (getCurrNamespace)) ++ name.toName
    let st ← if us.isSome then liftTermElabM (styles full) else pure (false, false)
    let d : DefS := { name, ps := lps.map LT.ty, ret := lret.ty, lps, lret, user := us.isSome, propStyle := st }
    if let .struct s _ := lret then
      unless (defs.any fun e => pairsName e.lret == pairsName lret) do
        body := body ++ s!"\ndef {pairsName lret} (r : {s}) := {(toPairs lret "r").get!}\n"
    let some b := peel d.ps.length value | throwError "lambdas of {name}"
    let cx : Cx := { defs, cur := d }
    let Δ := "[" ++ ", ".intercalate sigs ++ "]"
    let sig := s!"⟨{name.quote}, {ctxS d.ps}, {tyS d.ret}⟩"
    let term ← match spine b with
      | (.c "Nat.casesOn" _, [_, .bv c, z, .lam _ s]) => do
        let j := d.ps.length - 1 - c
        let Γ := d.ps.reverse
        let (zs, _) ← IO.ofExcept ((tm Γ (some d.ret) z).run cx)
        let cx' : Cx := { cx with self := some (d, j), base := d.ps.length + 1 }
        let (ss, _) ← IO.ofExcept ((tm (.nat :: Γ) (some d.ret) s).run cx')
        let pre := ctxS (d.ps.take j)
        let post := ctxS (d.ps.drop (j + 1))
        let all := s!"(({pre} ++ .nat :: {post} : Rfl.Ctx).reverseAux [])"
        let self := s!"(some ⟨{name.quote}, {pre} ++ {post}, {tyS d.ret}⟩)"
        body := body ++ s!"\ndef z_{i} : Rfl.Tm {Δ} none {all} {tyS d.ret} :=\n  {zs}\n"
        body := body ++ s!"def s_{i} : Rfl.Tm {Δ} {self} (.nat :: {all}) {tyS d.ret} :=\n  {ss}\n"
        pure s!".loop (name := {name.quote}) (pre := {pre}) (post := {post}) z_{i} s_{i}"
      | _ => do
        let (bs, _) ← IO.ofExcept ((tm d.ps.reverse (some d.ret) b).run cx)
        pure s!".plain {bs}"
    let loopAt := match spine b with
      | (.c "Nat.casesOn" _, [_, .bv c, _, _]) => d.ps.length - 1 - c
      | _ => 0
    let q := s!"«{name}»"
    let loop := term.startsWith ".loop"
    -- the big counts that both sides have, in a def that is not itself a loop
    let lits ← if d.user && !loop then liftTermElabM (bigNats full) else pure []
    let lits := lits.filter fun k => (term.splitOn s!"(.litN {k})").length > 1
    let ks := names "k" lits.length
    let numerals := " ".intercalate (lits.map toString)
    if lits.isEmpty then
      body := body ++ s!"\ndef d_{i} : Rfl.Def {Δ} {sig} :=\n  {term}\n"
    else
      let open_ := (lits.zip ks).foldl (fun t (k, v) => t.replace s!"(.litN {k})" s!"(.litN {v})") term
      body := body ++ s!"\ndef dk_{i} ({" ".intercalate ks} : Nat) : Rfl.Def {Δ} {sig} :=\n  {open_}\n"
      body := body ++ s!"def d_{i} : Rfl.Def {Δ} {sig} := dk_{i} {numerals}\n"
      body := body ++ s!"rfl_abstract {full} rfl_abs_{i} [{", ".intercalate (lits.map toString)}]\n"
    let target := if d.user then targetS full.toString d else s!"(d_{i}.fn F_{i})"
    let target := if d.user then targetS full.toString d else s!"(d_{i}.fn F_{i})"
    let fname := if d.user then full.toString else s!"(d_{i}.fn F_{i})"
    let args := names "a" d.ps.length
    let hide ← if d.user then liftTermElabM (hideS i full slow users) else pure none
    -- a plain or main theorem's tactic: first with the slow callees as variables
    let check := match hide with
      | none => s!"  CHECK_{i}"
      | some h => s!"  first\n  | ({h}; as_aux_lemma => exact rfl)\n  | CHECK_{i}"
    -- a loop's two theorems: the Lean def is rewritten by its equations, so that only this clause's calls become variables
    let checkL (part : String) := match hide with
      | none => s!"  CHECK_{i}{part}"
      | some h => s!"  first\n  | (simp only [{full}]; {h.replace s!"delta {full}; " ""}; as_aux_lemma => exact rfl)\n  | CHECK_{i}{part}"
    -- the proof of `lhs d_i = rhs f`: with big counts, for every count first
    let proof (lhs : String → String) (rhs : String → String) : String :=
      if lits.isEmpty then check else
      s!"  have key : ∀ ({" ".intercalate ks} : Nat), {lhs s!"(dk_{i} {" ".intercalate ks})"} = {rhs s!"(rfl_abs_{i} {" ".intercalate ks})"} := by\n    intros\n{match hide with | none => "" | some h => s!"    delta rfl_abs_{i}; {h.replace s!"delta {full}; " ""}\n"}    {if hide.isSome then "as_aux_lemma => " else ""}exact rfl\n  exact key {numerals}"
    if isMain then
      body := body ++ s!"theorem same_{i} (a0 : List UInt8) (_h : a0.length < 2 ^ 64) : d_{i}.den F_{i} (a0, PUnit.unit) = {full} a0 := by\n{proof (fun t => s!"{t}.den F_{i} (a0, PUnit.unit)") (fun f => s!"{f} a0")}\n"
    else if !loop then
      body := body ++ s!"theorem same_{i}{bindS "a" d.ps} : d_{i}.den F_{i} {tupleS args} = {callS fname d args} := by\n{proof (fun t => s!"{t}.den F_{i} {tupleS args}") (fun f => callS f d args)}\n"
      body := body ++ s!"theorem def_{i} : Rfl.Same _ (d_{i}.den F_{i}) ({target}) := same_{i}\n"
    else
      let j := loopAt
      let preT := d.ps.take j
      let postT := d.ps.drop (j + 1)
      let as := names "a" j
      let bs := names "b" postT.length
      let binds := bindS "a" preT ++ bindS "b" postT
      let env (cnt : String) := tupleS (bs.reverse ++ [cnt] ++ as.reverse)
      let proj (k : Nat) := "e" ++ String.join (List.replicate k ".2") ++ ".1"
      let selfArgs (cnt : String) := (List.range j).map proj ++ [cnt] ++ (List.range postT.length).map (fun k => proj (j + k))
      body := body ++ s!"theorem zero_{i}{binds} : z_{i}.den F_{i} PUnit.unit {env "0"} = {callS fname d (as ++ ["0"] ++ bs)} := by\n{checkL "z"}\n"
      body := body ++ s!"theorem step_{i} (n : Nat){binds} : s_{i}.den F_{i} (fun e => {callS fname d (selfArgs "n")})\n    (n, {(env "(n + 1)").drop 1} = {callS fname d (as ++ ["(n + 1)"] ++ bs)} := by\n{checkL "s"}\n"
      let use := " ".intercalate (as ++ bs)
      let projs (v : String) (k : Nat) := (List.range k).map fun i => v ++ String.join (List.replicate i ".2") ++ ".1"
      let g := s!"(fun a n b => {callS fname d (projs "a" j ++ ["n"] ++ projs "b" postT.length)})"
      let all := " ".intercalate (as ++ ["n"] ++ bs)
      body := body ++ s!"noncomputable def loop_{i} := Rfl.loop_ok (name := {name.quote}) (pre := {ctxS preT}) (post := {ctxS postT}) (ret := {tyS d.ret}) F_{i} z_{i} s_{i} {g}\n    (fun {patS as} {patS bs} => zero_{i} {use})\n    (fun n {patS as} {patS bs} => step_{i} n {use})\n"
      body := body ++ s!"theorem def_{i} : Rfl.Same _ (d_{i}.den F_{i}) ({target}) := fun {all} => loop_{i} n {tupleS as} {tupleS bs}\n"
    if !isMain then
      body := body ++ s!"def F_{i + 1} : Rfl.FEnv ({sig} :: {Δ}) := ({target}, F_{i})\n"
      prog := s!"(.snoc {prog} d_{i})"
      body := body ++ s!"theorem holds_{i} : Rfl.Program.Holds {prog} ({target}, F_{i}) := Rfl.Program.Holds.cons (s := {sig}) {holds} def_{i}\n"
      holds := s!"holds_{i}"
    if d.user then
      let mine ← liftTermElabM (bigNats full)
      if !mine.isEmpty || (← liftTermElabM (hideS i full slow users)).isSome then slow := (full, i + 1) :: slow
      users := (full, i + 1) :: users
    report := report.push s!"{i} {q} {if isMain then "main" else if loop then "loop" else "plain"} {if d.user then full.toString else "-"}"
    defs := d :: defs
    sigs := sig :: sigs
  let m := (← liftTermElabM getCurrNamespace) ++ `m
  body := body ++ "\n" ++ srcS bytes ++
    s!"/-- a text that nano reads as this table computes the Lean `m`, on every machine with a correct compiler -/\n" ++
    s!"theorem correct (read : ExprSpec.emitXs src = .ok (Rfl.Program.snoc {prog} d_{n - 1}).table) : Trial.CodeComputes src {m} :=\n" ++
    s!"  Rfl.correct {prog} d_{n - 1} F_{n - 1} {m} src {holds} same_{n - 1} (by decide) read\n" ++
    s!"\n#eval show IO Unit from do\n  unless (ExprSpec.emitXs src).toOption == some (Rfl.Program.snoc {prog} d_{n - 1}).table do throw (IO.userError \"TABLE DIFFERS\")\n"
  IO.FS.writeFile out (userText.replace "namespace User\n" "set_option compiler.extract_closed false\nnamespace User\n" ++ "\n" ++ body)
  IO.println ("\n".intercalate report.toList)

elab "rfl_gen " f:str o:str u:str : command => do gen f.getString o.getString (← IO.FS.readFile u.getString)

end Rfl.Gen

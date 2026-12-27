/- NAT-TRIAL: Testing/trialexport/ProofGen.lean with Lean's `Nat` (a copy, taken at 6489badd; that file is still being edited by others).
Untrusted: every theorem is checked by Lean's kernel, and whatever the tool cannot do is an error. Command: `nat_prove "OUT"`.
What differs from ProofGen:
* the proofs are about `PEv` (every value of a run below the capacity), not `Ev`: Res.lean, NatLemmas.lean;
* a `Nat` is a word (`eN`), an `Int` a word in two's complement (`eI`); `+ * -` and `succ` are calls of the checked operations in Helpers.nano, whose failure is nano's capacity stop;
* any recursive def gets a counter as a new first parameter (2^64 - 1 at the first call; at 0: the stop), so that any recursion Lean accepts works;
* only the mode `gen`. -/
import IntLemmas
import Nano.Expr.DecSpec
import Lean
open Lean Meta Elab
open ExprSpec (X)
namespace NatGen

/-! ## nano terms with their quotation -/
structure T where
  x : X
  e : Expr
  deriving Inhabited

def xc (s : String) : Expr := mkConst (``ExprSpec.X ++ Name.mkSimple s)
def T.app (f a : T) : T := ⟨.app f.x a.x, mkApp2 (xc "app") f.e a.e⟩
def T.c (n : String) (ls : List Nat := []) : T := ⟨.c n ls, mkApp2 (xc "c") (mkStrLit n) (toExpr ls)⟩
def T.bv (i : Nat) : T := ⟨.bv i, mkApp (xc "bv") (mkNatLit i)⟩
def T.nat (i : Nat) : T := ⟨.nat i, mkApp (xc "nat") (mkNatLit i)⟩
def T.lam (t b : T) : T := ⟨.lam t.x b.x, mkApp2 (xc "lam") t.e b.e⟩
def T.pi (t b : T) : T := ⟨.pi t.x b.x, mkApp2 (xc "pi") t.e b.e⟩
def T.lt (nd : Bool) (t v b : T) : T := ⟨.lt nd t.x v.x b.x, mkApp4 (xc "lt") (toExpr nd) t.e v.e b.e⟩
def T.apps (f : T) (as : List T) : T := as.foldl T.app f
def ofX : X → T
  | .bv i => .bv i | .c n ls => .c n ls | .app f a => .app (ofX f) (ofX a) | .lam t b => .lam (ofX t) (ofX b)
  | .pi t b => .pi (ofX t) (ofX b) | .lt nd t v b => .lt nd (ofX t) (ofX v) (ofX b) | .nat k => .nat k

def xT : Expr := mkConst ``ExprSpec.X
def vT : Expr := mkConst ``ExprSpec.V
def U : Expr := mkConst ``UInt64
def U' : X := .c "UInt64" []
def tU : T := .c "UInt64"
def tNat : T := .c "Nat"
def listE (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)
def vp (a b : Expr) : Expr := mkApp2 (mkConst ``ExprSpec.V.p) a b
def vw (a : Expr) : Expr := mkApp (mkConst ``ExprSpec.V.w) a
def vn (a : Expr) : Expr := mkApp (mkConst ``ExprSpec.V.n) a
def u64 (k : Nat) : Expr := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit k)
def rfl' (t a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) t a
def optV (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) vT v
def ev (s : String) (as : Array Expr) : Expr := mkAppN (mkConst (``ExprSpec.PEv ++ Name.mkSimple s)) as

/-! ## state -/
/-- a type: nano's type, its encoding, and a default value (term, value, proof at an environment) -/
structure TyI where
  x : T
  enc : Expr
  dx : T
  dv : Expr
  dp : Expr → Expr
  comps : Array TyI := #[]          -- of an inductive type: the parts
  fields : Array (Array Expr) := #[] -- per constructor: the field types
  deriving Inhabited

structure Out where
  name : String
  ty : T
  val : T
  decls : List (Name × Expr × Expr)  -- the theorem

structure St where
  tys : ExprMap TyI := {}
  done : NameSet := {}
  outs : Array Out := #[]
  auxN : Nat := 0
  libs : List String := []       -- the checked operations used (Helpers.nano)
  recs : NameSet := {}           -- the recursive defs: a counter is their first parameter

structure Rd where
  ns : Name                      -- the program's namespace
  gen : Bool                     -- make the text (else: nano's own table is given)
  given : List (String × X × X) := []
  -- how far a def's literals are kept from nano's number rules (NumSpec): 0: `k + 0` where a bare literal would be a `Nat`;
  -- 1: `nano_lit k` there; 2: `nano_lit k` everywhere, and `nano_lit a <<< b`. Raised per def when nano's reader refuses it
  lvls : List (String × Nat) := []
  lvl : Nat := 0
  names : List (Name × String)   -- checked mode: the program's defs and nano's names

abbrev M := ReaderT Rd (StateRefT St MetaM)

structure Ctx where
  ents : List (Option FVarId) := []
  env : Expr := mkApp (mkConst ``List.nil [0]) vT
  self : Option (Name × FVarId × Expr) := none

def Ctx.push (c : Ctx) (f : Option FVarId) (v : Expr) : Ctx :=
  { c with ents := f :: c.ents, env := mkApp3 (mkConst ``List.cons [0]) vT v c.env }

/-- the first value of a loop's counter -/
def fuel : Nat := 2 ^ 64 - 1
def eN : Expr := mkConst ``NatTrial.eN
def eI : Expr := mkConst ``NatTrial.eI
def decT : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def helperText : String := include_str "Helpers.nano"  -- v2
def tableN (r : Rd) : Name := r.ns ++ `nano.table
def P (r : Rd) : Expr := mkApp (mkConst ``ExprSpec.progOf) (mkConst (tableN r))

def err {α : Type} (m : MessageData) : M α := throwError m!"nat_prove: {m}"

/-! ## types -/
def narrowTs : List (Name × Nat) := [(``UInt8, 8), (``UInt16, 16), (``UInt32, 32)]
def isWord (t : Expr) : Bool := match t with
  | .const n _ => n == ``UInt64 || n == ``Int64 || narrowTs.any (·.1 == n) | _ => false

def bvP (r : Rd) (env : Expr) (i : Nat) (v : Expr) : Expr :=
  ev "bv" #[P r, env, mkNatLit i, v, rfl' (mkApp (mkConst ``Option [0]) vT) (optV v)]

/-- a literal word; `prot`: written `k + 0`, because nano (as Lean) reads a bare literal in a `let` as a `Nat` -/
def litT (r : Rd) (env : Expr) (k : Nat) (prot : Bool := false) : T × Expr :=
  let one (k : Nat) := T.apps (.c "OfNat.ofNat" [0]) [tU, .nat k, .app (.c "UInt64.instOfNat") (.nat k)]
  let pf (k : Nat) := ev "litU" #[P r, env, toExpr [0], mkNatLit k, (T.app (.c "UInt64.instOfNat") (.nat k)).e]
  if !prot then (one k, pf k) else
    let x := ofX (ExprSpec.binX 1 (.nat 0) (.nat 0))
    let hd := match x.x with | .app (.app f _) _ => ofX f | _ => x
    let as := match hd.x with | .app (.app (.app (.app _ a) b) c) i => [ofX a, ofX b, ofX c, ofX i] | _ => []
    (T.app (T.app hd (one k)) (one 0), ev "bin" (#[P r, env, mkStrLit "HAdd.hAdd", toExpr [0, 0, 0]] ++ (as.map (·.e)).toArray ++
      #[(one k).e, (one 0).e, u64 k, u64 0, mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) U U U (mkApp2 (mkConst ``instHAdd [0]) U (mkConst ``instAddUInt64)) (u64 k) (u64 0),
        rfl' (mkApp (mkConst ``Option [0]) U) (mkApp2 (mkConst ``Option.some [0]) U (mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) U U U (mkApp2 (mkConst ``instHAdd [0]) U (mkConst ``instAddUInt64)) (u64 k) (u64 0))),
        pf k, pf 0]))

def prodT (a b : T) : T := .apps (.c "Prod" [0, 0]) [a, b]

def tup {α : Type} [Inhabited α] (f : α → α → α) (l : List α) : α := match l with
  | [a] => a | a :: as => f a (tup f as) | [] => panic! "empty tuple"

/-- a pair of parts (type, term, value, proof), nested to the right -/
def tupP (r : Rd) (env : Expr) : List (T × T × Expr × Expr) → T × T × Expr × Expr
  | [a] => a
  | (t, x, v, p) :: as =>
    let (t', x', v', p') := tupP r env as
    (prodT t t', .apps (.c "Prod.mk" [0, 0]) [t, t', x, x'], vp v v',
      ev "mk" #[P r, env, toExpr [0, 0], t.e, t'.e, x.e, x'.e, v, v', p, p'])
  | [] => panic! "empty tuple"

partial def ty (t : Expr) : M TyI := do
  let t ← instantiateMVars t
  let t := t.consumeMData.hbeta
  if let some i := (← get).tys[t]? then return i
  let r ← read
  let i ← go r t
  modify fun s => { s with tys := s.tys.insert t i }
  return i
where
  go (r : Rd) (t : Expr) : M TyI := do
    let word (enc : Expr) : TyI := { x := tU, enc, dx := (litT r t 0).1, dv := vw (u64 0), dp := fun env => (litT r env 0).2 }
    match t with
    | .const ``UInt64 _ => return word (mkConst ``ExprSpec.V.w)
    | .const `Buf _ => return bufI r
    | .const ``Nat _ => return word eN
    | .const ``Int _ => return word eI
    | _ => pure ()
    if isWord t then
      return word (.lam `a t (vw (mkApp (mkConst (t.constName! ++ `toUInt64)) (.bvar 0))) .default)
    if t.isAppOfArity ``List 1 then
      let a ← whnfR t.appArg!
      if a.isConstOf ``UInt8 then
        let x := T.app (.c "List" [0]) (.c "UInt8")
        let dv := mkApp (mkConst ``ExprSpec.V.l) (mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8))
        let dp (env : Expr) := ev "nil" #[P r, env, toExpr [0], (T.c "UInt8").e]
        return { x, enc := mkConst ``ExprSpec.V.l, dx := .app (.c "List.nil" [0]) (.c "UInt8"), dv, dp }
      if a.isConstOf ``UInt64 then return bufI r
      err m!"lists other than `List UInt8` (and `Buf`) are not supported: {t}"
    let .const n us := t.getAppFn | err m!"type {t} is not supported"
    let some (.inductInfo I) := (← getEnv).find? n
      | do let some t' ← delta? t | err m!"type {t} is not supported"
           ty t'
    if I.isRec then err m!"recursive type {n}: nano has no heap cells for it"
    if I.numIndices != 0 || I.all.length != 1 then err m!"type {t}: an indexed or mutual family"
    if (← inferType t) != .sort 1 then err m!"type {t} is not in `Type`"
    let ps := t.getAppArgs
    let mut fields := #[]; let mut comps := #[]
    let tag := I.ctors.length != 1
    for c in I.ctors do
      let ct ← instantiateForall ((← getConstInfoCtor c).instantiateTypeLevelParams us) ps
      let fs ← forallTelescope ct fun ys _ => do
        ys.mapM fun y => do
          let ft ← inferType y
          if ft.hasFVar then err m!"{c}: a dependent field"
          if ← isProp ft then err m!"{c}: a proof field"
          pure ft
      fields := fields.push fs
      comps := comps ++ (← fs.mapM ty)
    if tag || comps.isEmpty then comps := #[← ty U] ++ comps
    let tagged := tag || fields.all (·.isEmpty)
    let x := tup prodT (comps.toList.map (·.x))
    -- the encoding, as a def
    let mut arms := #[]; let mut off := if tagged then 1 else 0
    for h : j in [0:fields.size] do
      let fs := fields[j]
      let vals ← withFields fs fun ys => do
        let mut vs := if tagged then #[vw (u64 j)] else #[]
        for k in [vs.size:comps.size] do
          vs := vs.push (if k ≥ off && k < off + fs.size then (mkApp comps[k]!.enc ys[k - off]!).hbeta else comps[k]!.dv)
        mkLambdaFVars ys (tup vp vs.toList)
      arms := arms.push vals; off := off + fs.size
    let val := .lam `a t (mkAppN (mkConst (n ++ `casesOn) (1 :: us)) (ps ++ #[.lam `a t vT .default, .bvar 0] ++ arms)) .default
    let s ← get; set { s with auxN := s.auxN + 1 }
    let en := r.ns ++ `nano ++ Name.mkSimple s!"enc{s.auxN}"
    addDecl (.defnDecl { name := en, levelParams := [], type := .forallE `a t vT .default, value := val, hints := ReducibilityHints.abbrev, safety := .safe })
    let env := t
    let d := tupP r env (comps.toList.map fun c => (c.x, c.dx, c.dv, c.dp env))
    let cs := comps
    let dp (env : Expr) := (tupP r env (cs.toList.map fun c => (c.x, c.dx, c.dv, c.dp env))).2.2.2
    return { x, enc := mkConst en, dx := d.2.1, dv := d.2.2.1, comps, fields, dp }
  bufI (r : Rd) : TyI :=
    let nl := mkApp (mkConst ``List.nil [0]) U
    { x := .c "Buf", enc := mkConst ``ExprSpec.V.b, dx := .c "bnew", dv := mkApp (mkConst ``ExprSpec.V.b) nl,
      dp := fun env => ev "prim" #[P r, env, mkStrLit "bnew", listE xT [], listE vT [], mkApp (mkConst ``ExprSpec.V.b) nl,
        mkApp2 (mkConst ``ExprSpec.PEvL.nil) (P r) env, rfl' (mkApp (mkConst ``Option [0]) vT) (optV (mkApp (mkConst ``ExprSpec.V.b) nl))] }
  withFields {α : Type} [Inhabited α] (fs : Array Expr) (k : Array Expr → M α) : M α :=
    withLocalDeclsD (fs.map fun f => (`y, fun _ => pure f)) k

/-! ## the head form of a term -/
def binOps : List (Name × String) := [(``HAdd.hAdd, "add"), (``HSub.hSub, "sub"), (``HMul.hMul, "mul"), (``HDiv.hDiv, "div"), (``HMod.hMod, "mod"),
  (``HAnd.hAnd, "and"), (``HOr.hOr, "or"), (``HXor.hXor, "xor"), (``HShiftLeft.hShiftLeft, "shl"), (``HShiftRight.hShiftRight, "shr")]
def prims : List Name := [`rd, `len, `len', `put, `bnew, `bsize, `bget, `bset, `bpush]

/-- conversions between words and `Nat` -/
def natConv : List Name := [``Nat.toUInt64, ``Nat.toUInt8, ``Nat.toUInt16, ``Nat.toUInt32, ``UInt64.ofNat, ``UInt8.ofNat, ``UInt16.ofNat, ``UInt32.ofNat,
  ``UInt64.toNat, ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat]
/-- the functions behind the operators on `Nat` -/
def natRaw : List (Name × (Name × Name × Name)) := [(``Nat.add, (``HAdd.hAdd, ``instHAdd, ``instAddNat)), (``Nat.sub, (``HSub.hSub, ``instHSub, ``instSubNat)),
  (``Nat.mul, (``HMul.hMul, ``instHMul, ``instMulNat)), (``Nat.div, (``HDiv.hDiv, ``instHDiv, ``Nat.instDiv)), (``Nat.mod, (``HMod.hMod, ``instHMod, ``Nat.instMod)),
  (``Int.add, (``HAdd.hAdd, ``instHAdd, ``Int.instAdd)), (``Int.sub, (``HSub.hSub, ``instHSub, ``Int.instSub)), (``Int.mul, (``HMul.hMul, ``instHMul, ``Int.instMul)),
  (``Int.ediv, (``HDiv.hDiv, ``instHDiv, ``Int.instDiv)), (``Int.emod, (``HMod.hMod, ``instHMod, ``Int.instMod))]
/-- conversions to and from `Int`, with the position of their argument -/
def intConv : List (Name × Nat) := [(``Int.toNat, 0), (``Int.natAbs, 0), (``Int.ofNat, 0), (``Nat.cast, 2)]
def natOp (h : Name × Name × Name) (a b : Expr) : Expr :=
  let N := mkConst (if (``Int).isPrefixOf h.2.2 then ``Int else ``Nat)
  mkApp6 (mkConst h.1 [0, 0, 0]) N N N (mkApp2 (mkConst h.2.1 [0]) N (mkConst h.2.2)) a b

/-- a conversion between words: (from, to) -/
def conv? (n : Name) : Option (Name × Name) := do
  let .str p s := n | none
  if !(isWord (.const p []) && s.startsWith "to") then none else
  let q := Name.mkSimple (s.drop 2).toString
  if isWord (.const q []) && p != ``Int64 && q != ``Int64 || n == ``Int64.toUInt64 || n == ``UInt64.toInt64 then some (p, q) else none

/-- a def of the program that stays a def: its parameters are data -/
def own (n : Name) : M Bool := do
  let r ← read
  if r.names.any (·.1 == n) then return true
  if !r.gen then return false
  let some (.defnInfo d) := (← getEnv).find? n | return false
  if !(r.ns.isPrefixOf ((privateToUserName? n).getD n)) || !d.levelParams.isEmpty || (← isMatcher n) || (← isReducible n) && (← isInstanceCore' n) then return false
  if n.isInternal then return false
  forallTelescope d.type fun xs t => do
    if t.isSort then return false
    for x in xs do
      let xt ← whnf (← inferType x)
      if xt.isSort || xt.isForall || (← isProp xt) || (← isClass? xt).isSome then return false
    return true
where isInstanceCore' (n : Name) : MetaM Bool := return isInstanceCore (← getEnv) n

def strOf (n : Name) : M String := do
  let r ← read
  match r.names.lookup n with
  | some s => return s
  | none => return (((privateToUserName? n).getD n).replacePrefix r.ns .anonymous).toString.replace "." "_"

/-- Lean 4.35's helper for a `match` with a wildcard: parameters, motive, value, some arms, `else` -/
def isSparse (n : Name) : Bool := match n with | .str _ s => s.startsWith "_sparseCasesOn" | _ => false

partial def hn (e : Expr) : M Expr := do
  let e := e.consumeMData.hbeta
  let f := e.getAppFn; let as := e.getAppArgs
  match f with
  | .mdata .. => hn (mkAppN f.consumeMData as)
  | .letE n t v b nd => if as.isEmpty then return e else hn (.letE n t v (mkAppN b (as.map (·.liftLooseBVars 0 1))) nd)
  | .fvar _ => if as.isEmpty then return e else err m!"a function value is applied: {e}"
  | .lit _ => return e
  | .lam .. => if as.isEmpty then err m!"a function value: {e}" else hn (f.beta as)
  | .proj S i s =>
    if as.isEmpty && !isClass (← getEnv) S then return e
    let s' ← withTransparency .all (whnf s)
    let some c ← isConstructorApp? s' | err m!"projection of an unknown value: {e}"
    hn (mkAppN s'.getAppArgs[c.numParams + i]! as)
  | .const n _ =>
    let word (i : Nat) : M Bool := do return isWord (← whnfR (as.getD i default))
    let nat (i : Nat) : M Bool := do let t ← whnfR (as.getD i default); return t.isConstOf ``Nat || t.isConstOf ``Int
    if n == ``OfNat.ofNat && as.size == 3 && ((← word 0) || (← nat 0)) then return e
    if (binOps.any (·.1 == n)) && as.size == 6 then
      if ← word 0 then return e
      if ← nat 0 then return e
    if (n == ``Neg.neg || n == ``Complement.complement) && as.size == 3 then if (← word 0) || (← nat 0) then return e
    if n == ``BEq.beq && as.size == 4 then if (← word 0) || (← nat 0) then return e
    if n == ``ite || n == ``dite || n == ``Decidable.decide || prims.contains n || (conv? n).isSome then return e
    if n == ``ForIn.forIn || n == ``forIn then err m!"`for` loops are not supported (write a loop on a `Nat` fuel): {e}"
    if n == ``HPow.hPow && (← nat 0) then return e
    if natConv.contains n || n == ``List.length || n == ``Int.toNat || n == ``Int.natAbs || n == ``Nat.cast && (← nat 0) then return e
    if let some h := natRaw.lookup n then if as.size == 2 then return ← hn (natOp h as[0]! as[1]!)
    if n == ``Eq.ndrec_symm && as.size ≥ 5 then return e
    let env ← getEnv
    match env.find? n with
    | some (.ctorInfo _) | some (.recInfo _) => return e
    | _ => pure ()
    if isCasesOnRecursor env n || isSparse n then return e
    if ← own n then return e
    match ← delta? e with
    | some e' => hn e'
    | none =>
      if let some t := (env.find? n).map (·.type) then if t.getForallBody.isAppOf ``Int || n.getPrefix == ``Int then err m!"`Int` is not supported: {e}"
      err m!"no rule for `{n}`: {e}"
  | _ => err m!"no rule (1: {e.getAppFn.ctorName}) for {e}"

/-- the operands of a test -/
partial def testOperands (p : Expr) : Array Expr :=
  let p := p.consumeMData
  let as := p.getAppArgs
  match p.getAppFn.constName? with
  | some ``Eq =>
    if as[0]!.isConstOf ``Bool then
      if as[1]!.isAppOfArity ``BEq.beq 4 || as[1]!.isAppOfArity ``bne 4 then as[1]!.getAppArgs.extract 2 4
      else if as[1]!.isAppOfArity ``Decidable.decide 2 then testOperands as[1]!.getAppArgs[0]!
      else #[]
    else as.extract 1 3
  | some ``LT.lt | some ``LE.le | some ``GT.gt | some ``GE.ge => as.extract 2 4
  | some ``Ne => as.extract 1 3
  | some ``Not => testOperands as[0]!
  | _ => #[]

/-- the operand positions of a term in head form: nano's reader refuses `if` / `let` there -/
def operandsOf (n : Name) (as : Array Expr) : M (Array Expr) := do
  if binOps.any (·.1 == n) then return #[as[4]!, as[5]!]
  if n == ``Neg.neg || n == ``Complement.complement then return #[as[2]!]
  if let some i := intConv.lookup n then return #[as[i]!]
  if (conv? n).isSome || natConv.contains n || n == ``Nat.succ then return #[as[0]!]
  if prims.contains n || (← own n) then return as
  return #[]

/-- needs a `let` when it is an operand: an `if`, `let` or `match`, or an operation on one -/
partial def complex (e : Expr) : M Bool := do
  let e ← hn e
  match e with
  | .letE .. | .proj .. => return true
  | _ =>
    let some n := e.getAppFn.constName? | return false
    let env ← getEnv
    if n == ``ite || n == ``dite || n == ``Decidable.decide || n == ``BEq.beq || isCasesOnRecursor env n || (env.find? n matches some (.recInfo _)) || isSparse n then return true
    (← operandsOf n e.getAppArgs).anyM complex

def lem (r : Rd) (c : Ctx) (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) (#[P r, c.env] ++ as)
def convTo (r : Rd) (c : Ctx) (x v v' pf h : Expr) : Expr := lem r c ``NatTrial.conv #[x, v, v', pf, h]

/-- one step of `rec` / `casesOn` on a constructor, with the arguments after the arms -/
partial def reduceMatch (e : Expr) : M (Option Expr) := do
    let n := e.getAppFn.constName!
    if isSparse n then
      let some e' ← delta? e | return none
      return ← reduceMatch e'.hbeta
    let e' ← if isCasesOnRecursor (← getEnv) n then delta? e else pure (some e)
    let some e' := e' | return none
    reduceRecMatcher? e'.hbeta

/-- a proof of `e = a` for an application `e` of a `match` / `casesOn`, `a = step e`. The kernel checks the step with the arms as variables; if it
compared `e` with `a` itself, it could unfold the numbers in the arms instead of the `match`, in unary. `all`: the matched value is a variable too.
`none`: no such step -/
def stepEq (e : Expr) (step : Expr → M (Option Expr)) (all : Bool := false) : M (Option Expr) := do
  let e := e.consumeMData
  let .const .. := e.getAppFn | return none
  let as := e.getAppArgs
  -- the arms: functions whose result is not a type
  let mut ix := #[]
  for i in [0:as.size] do
    let a := as[i]!.consumeMData
    if (a.isLambda || all) && !(← forallTelescopeReducing (← inferType a) fun _ t => return t.isSort) && (← isClass? (← inferType a)).isNone then ix := ix.push i
  let ts ← ix.mapM fun i => inferType as[i]!
  withLocalDeclsD (ts.map fun t => (`z, fun _ => pure t)) fun zs => do
    let mut bs := as
    for k in [0:ix.size] do bs := bs.set! ix[k]! zs[k]!
    let e' := mkAppN e.getAppFn bs
    let some a' ← step e' | return none
    let R ← inferType e'
    let st := mkApp3 (mkConst ``Eq [1]) R e' a'
    let h ← mkLambdaFVars zs (mkApp2 (mkConst ``id [0]) st (rfl' R a'))
    return some (mkAppN h (ix.map fun i => as[i]!))

/-- a test: nano's proposition and its instance, the Bool, the two proofs, and whether the test is the negation -/
structure Cond where
  c : T
  d : T
  q : Expr
  hb : Expr
  hq : Expr
  neg : Bool

mutual

partial def tr (c : Ctx) (pl : Bool) (e0 : Expr) : M (T × Expr) := do
  let r ← read
  let e ← hn e0
  match e with
  | .fvar f =>
    let some i := c.ents.idxOf? (some f) | err m!"the variable {e} is not available here (the fuel of a loop?)"
    return (.bv i, bvP r c.env i (← encOf e))
  | .letE n t v b nd =>
    if (← whnf t).isForall then return ← tr c pl (b.instantiate1 v)
    let ti ← ty t
    let (xv, pv) ← tr c r.gen v
    let (xb, pb) ← withLocalDeclD n t fun y => do
      let (xb, pb) ← tr (c.push (some y.fvarId!) (enc ti y)) pl (b.instantiate1 y)
      return (xb, ← mkLambdaFVars #[y] pb)
    let nd := nd || r.gen
    return (.lt nd ti.x xv xb, ev "lt" #[P r, c.env, toExpr nd, ti.x.e, xv.e, xb.e, enc ti v, ← encOf (b.instantiate1 v), pv, mkApp pb v])
  | .lit (.natVal k) => return ← natLit c pl k
  | .proj S i s =>
    let st ← whnf (← inferType s)
    let ctor := ConstantInfo.ctorInfo (getStructureCtor (← getEnv) S)
    let ct ← instantiateForall (ctor.instantiateTypeLevelParams st.getAppFn.constLevels!) st.getAppArgs
    let R ← inferType e
    let arm ← forallTelescope ct fun ys _ => mkLambdaFVars ys ys[i]!
    return ← trCases c pl e0 R s (fun y => .proj S i y) #[arm]
  | _ => pure ()
  let .const n us := e.getAppFn | err m!"no rule (2: {e.getAppFn.ctorName}) for {e}"
  let as := e.getAppArgs
  let R ← inferType e
  if n == ``OfNat.ofNat then
    let t ← whnfR as[0]!
    let some k ← lits as[1]! | err m!"literal {e}"
    if t.isConstOf ``Nat then return ← natLit c pl k
    if t.isConstOf ``Int then return ← intLit c pl e k
    let w := (narrowTs.lookup t.constName!).getD 64
    return ← lit c pl (k % 2 ^ w)
  if n == ``Nat.zero then return ← natLit c pl 0
  if n == `len' then
    let (xa, pa) ← tr c false as[0]!
    return (.apps (.c "len") [xa], lem r c ``NatTrial.lenN #[xa.e, as[0]!, pa])
  if n == ``List.length then
    unless (← whnfR as[0]!).isConstOf ``UInt8 do err m!"the length of this list is not supported (for a `Buf` write `(bsize b).toNat`): {e}"
    let (xa, pa) ← tr c false as[1]!
    return (.apps (.c "len") [xa], lem r c ``NatTrial.lenN #[xa.e, as[1]!, pa])
  -- a closed `Nat` is its value
  if (← whnfR R).isConstOf ``Nat && !e.hasFVar && !(← usesOwn e) then
    if let .ok (.lit (.natVal k)) := Kernel.whnf (← getEnv) {} e then return ← natLit c pl k
  if (← whnfR R).isConstOf ``Int && !e.hasFVar && !(← usesOwn e) then if let some v ← intVal e then return ← intLit c pl e v
  if let some i := intConv.lookup n then
    let a := as[i]!
    let p ← tr c false a
    match n with
    | ``Int.toNat => return ← libCall c "nano_itonat" ``NatTrial.toNatI eI #[a] [p]
    | ``Int.natAbs => return ← libCall c "nano_iabs" ``NatTrial.natAbs eI #[a] [p]
    | _ => return ← libCall c "nano_ipos" ``NatTrial.ofNatI eN #[a] [p]
  if n == ``Neg.neg && (← whnfR (as.getD 0 default)).isConstOf ``Int then
    useLib "int"
    let (x, p) ← tr c false as[2]!
    let (z, pz) ← lit c false 0
    return (.apps (.c "nano_isub") [z, x], lem r c ``NatTrial.ineg #[← intP, as[2]!, z.e, x.e, pz, p])
  if n == ``HPow.hPow then err m!"`^` on numbers that are not literals is not supported (write a loop): {e}"
  if let some h ← hoist c n as then return ← tr c pl h
  if let some op := binOps.lookup n then
    let t ← whnfR as[0]!
    if t.isConstOf ``Int then
      let ps := [← tr c false as[4]!, ← tr c false as[5]!]
      let some (f, l) := (match op with
        | "add" => some ("nano_iadd", ``NatTrial.iadd) | "sub" => some ("nano_isub", ``NatTrial.isub) | "mul" => some ("nano_imul", ``NatTrial.imul)
        | "div" => some ("nano_idiv", ``NatTrial.idiv) | "mod" => some ("nano_imod", ``NatTrial.imod) | _ => none) | err m!"`Int` operation `{op}` is not supported: {e}"
      return ← libCall c f l eI #[as[4]!, as[5]!] ps
    if t.isConstOf ``Nat then
      let (xa, pa) ← tr c false as[4]!
      let (xb, pb) ← tr c false as[5]!
      return ← natBin c op (xa, pa) (xb, pb) as[4]! as[5]!
    if t.isConstOf ``UInt64 then
      -- a closed operation is its value (nano's reader refuses an operation on two literals; the kernel computes it again)
      if r.gen && !e.hasFVar && !(← usesOwn e) then
        if let .ok (.lit (.natVal k)) := Kernel.whnf (← getEnv) {} (mkApp (mkConst ``UInt64.toNat) e) then
          let (x, p) ← lit c pl k
          return (x, convTo r c x.e (vw (u64 k)) (vw e) p (mkApp3 (mkConst ``Trial.closed) e (mkRawNatLit k) (rfl' (mkConst ``Nat) (mkRawNatLit k))))
      let row := match op with | "add" => 1 | "sub" => 2 | "mul" => 3 | "and" => 4 | "or" => 5 | "shl" => 6 | "shr" => 7 | "xor" => 8 | "div" => 9 | _ => 10
      let (xa, pa) ← tr c false (if r.lvl ≥ 2 && (op == "shl" || op == "shr") && !as[4]!.isAppOf ``Trial.lit64 then mkApp (mkConst ``Trial.lit64) as[4]! else as[4]!)
      let (xb, pb) ← tr c false as[5]!
      let row := ((List.range 10).map (· + 1)).find? (fun k => (match ExprSpec.binX k (.nat 0) (.nat 0) with
        | .app (.app (.app (.app (.app (.app (.c s _) _) _) _) _) _) _ => s == n.toString | _ => false)) |>.getD row
      match ExprSpec.binX row (.nat 0) (.nat 0) with
      | .app (.app (.app (.app (.app (.app (.c s ls) t1) t2) t3) i) _) _ =>
        let hs := [t1, t2, t3, i].map ofX
        return (.apps (.c s ls) (hs ++ [xa, xb]), ev "bin" (#[P r, c.env, mkStrLit s, toExpr ls] ++ (hs.map (·.e)).toArray ++ #[xa.e, xb.e, as[4]!, as[5]!, e,
          rfl' (mkApp (mkConst ``Option [0]) U) (mkApp2 (mkConst ``Option.some [0]) U e), pa, pb]))
      | _ => err m!"operator table"
    return ← word c pl (`Trial.nw ++ t.constName! ++ Name.mkSimple op) #[as[4]!, as[5]!] e t
  if n == ``Neg.neg then let t ← whnfR as[0]!; return ← word c pl (`Trial.nw ++ t.constName! ++ `neg) #[as[2]!] e t
  if n == ``Complement.complement then let t ← whnfR as[0]!; return ← word c pl (`Trial.nw ++ t.constName! ++ `not) #[as[2]!] e t
  if natConv.contains n then
    let some (.str _ s) := some n | err m!"{n}"
    if s == "toNat" then
      let w := n.getPrefix
      let (x, p) ← tr c pl as[0]!
      let u := if w == ``UInt64 then as[0]! else mkApp (mkConst (w ++ `toUInt64)) as[0]!
      let h := if w == ``UInt64 then rfl' (mkConst ``Nat) e else mkApp (mkConst (w ++ `toNat_toUInt64)) as[0]!
      return (x, convTo r c x.e (vw u) (enc (← ty R) e) p (mkApp3 (mkConst ``NatTrial.eN_w) u e h))
    if s != "toUInt64" && n != ``UInt64.ofNat then
      let w := (← whnfR R).constName!
      let u := mkApp (mkConst ``UInt64.ofNat) as[0]!
      let l := match w with | ``UInt8 => ``NatTrial.ofNat8 | ``UInt16 => ``NatTrial.ofNat16 | _ => ``NatTrial.ofNat32
      return ← via c pl e (mkApp (mkConst l) as[0]!) (mkApp (mkConst (``UInt64 ++ Name.mkSimple s!"to{w}")) u)
    let (x, p) ← tr c false as[0]!
    -- an operator's term can only be a word; for anything else `+ 0` makes it one
    if let .app (.app (.app (.app (.app (.app (.c s ls) t1) t2) t3) i) a) b := x.x then
      if ExprSpec.binNames.contains s then
        return (x, lem r c ``NatTrial.toU_op (#[mkStrLit s, toExpr ls] ++ #[t1, t2, t3, i, a, b].map (fun t => (ofX t).e) ++ #[as[0]!, decT, p]))
    let (z, pz) ← lit c false 0 (r.lvl ≥ 1)
    return (ofX (ExprSpec.binX 1 x.x z.x), lem r c ``NatTrial.toU_add0 #[x.e, z.e, as[0]!, p, pz])
  if let some (p, q) := conv? n then
    let w (q : Name) := if q == ``Int64 then 64 else (narrowTs.lookup q).getD 64
    if w q ≥ w p then return ← tr c pl as[0]!      -- the same word
    if p != ``UInt64 then return ← tr c pl (mkApp (mkConst (``UInt64 ++ Name.mkSimple s!"to{q}")) (mkApp (mkConst (p ++ `toUInt64)) as[0]!))
    return ← word c pl (`Trial.nw ++ q ++ `of) #[as[0]!] e (mkConst q)
  if prims.contains n then
    let ps ← as.mapM (tr c false)
    let vs ← as.mapM fun a => encOf a
    let v ← encOf e
    let hs := evL r c (ps.zip vs).toList
    return (.apps (.c n.toString) (ps.toList.map (·.1)), ev "prim" #[P r, c.env, mkStrLit n.toString, listE xT (ps.toList.map (·.1.e)), listE vT vs.toList, v, hs,
      rfl' (mkApp (mkConst ``Option [0]) vT) (optV v)])
  if n == ``Decidable.decide then
    let h := mkApp2 (mkConst ``Trial.dec_ite) as[0]! as[1]!
    return ← via c pl e h (mkApp5 (mkConst ``ite [1]) (mkConst ``Bool) as[0]! as[1]! (mkConst ``Bool.true) (mkConst ``Bool.false))
  if n == ``BEq.beq then
    let h ← mkAppOptM ``Trial.beq_ite #[as[0]!, as[1]!, as[2]!, as[3]!]
    let some (_, _, e') := (← inferType h).eq? | err m!"beq"
    return ← via c pl e h e'
  if n == ``ite then return ← trIte c pl R e as[1]! as[2]! as[3]! as[4]! none
  if n == ``dite then
    let (t, f) := (as[3]!.consumeMData, as[4]!.consumeMData)
    let .lam _ _ fb _ := f | err m!"`if h :` with an unusual arm: {e}"
    if fb.hasLooseBVar 0 then err m!"`if h : c` whose arm uses the proof `h` is not supported"
    if t.isAppOf ``Eq.ndrec_symm then
      return ← trIte c pl R e as[1]! as[2]! t.getAppArgs[3]! (fb.instantiate1 f) (some t)
    let .lam _ _ tb _ := t | err m!"`if h :` with an unusual arm: {e}"
    if tb.hasLooseBVar 0 then err m!"`if h : c` whose arm uses the proof `h` is not supported"
    let (tb, fb) := (tb.instantiate1 t, fb.instantiate1 f)
    return ← via c pl e (mkAppN (mkConst ``Trial.dite_c) #[R, as[1]!, as[2]!, tb, fb]) (mkApp5 (mkConst ``ite [1]) R as[1]! as[2]! tb fb)
  match (← getEnv).find? n with
  | some (.ctorInfo ci) =>
    if n == ``Nat.succ then
      let one := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit 1) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 1))
      return ← natBin c "succ" (← tr c false as[0]!) (← natLit c false 1) as[0]! one
    let t ← whnfTy R
    let i ← ty R
    if n == ``List.nil then
      if i.x.x == .c "Buf" [] then return (i.dx, i.dp c.env)
      return (i.dx, i.dp c.env)
    if i.fields.isEmpty then err m!"constructor `{n}` is not supported: {e}"
    let _ := t
    let tagged := i.fields.size != 1 || i.fields.all (·.isEmpty)
    let mut off := if tagged then 1 else 0
    for j in [0:ci.cidx] do off := off + i.fields[j]!.size
    let xs := as.extract ci.numParams as.size
    if xs.size != ci.numFields then err m!"constructor `{n}` without all its arguments"
    let mut parts := []
    for k in [0:i.comps.size] do
      let ck := i.comps[k]!
      if tagged && k == 0 then let (x, p) ← lit c pl ci.cidx; parts := (ck.x, x, vw (u64 ci.cidx), p) :: parts
      else if k ≥ off && k < off + xs.size then
        let (x, p) ← tr c pl xs[k - off]!
        parts := (ck.x, x, enc ck xs[k - off]!, p) :: parts
      else let (x, p) ← dflt c pl ck; parts := (ck.x, x, ck.dv, p) :: parts
    let (_, x, _, p) := tupP r c.env parts.reverse
    return (x, p)
  | some (.recInfo ri) => return ← casesApp c pl e e0 R (ri.numParams) ri.numMotives ri.numMinors ri.numIndices false
  | _ => pure ()
  if isSparse n then
    let sc ← forallTelescope (← getConstInfo n).type fun ys _ => do
      let ts ← ys.mapM fun y => do return (← inferType y)
      return (ys.size, ts.findIdx? (·.getForallBody.isSort))
    let (ar, some mo) := sc | err m!"{n}"
    if as.size != ar then err m!"`match` with arguments after its arms: {e}"
    let .lam _ _ eb _ := as[ar - 1]!.hbeta | err m!"`match` with `_`: {e}"
    if eb.hasLooseBVar 0 then err m!"`match` with `_` that uses its hypothesis: {e}"
    let S ← inferType as[mo + 1]!
    let as := as.set! mo (.lam `a S R .default)
    let f := .const n us
    -- the same term at another value `y` (the type of `else` mentions the value)
    let F ← withLocalDeclD `y S fun y => do
      let as := as.set! (mo + 1) y
      let .forallE _ (.forallE _ D _ _) _ _ ← whnfCore (← instantiateForall ((← getConstInfo n).instantiateTypeLevelParams us) (as.pop)) | err m!"{n}"
      mkLambdaFVars #[y] (mkAppN f (as.set! (ar - 1) (.lam `h D eb .default)))
    return ← trCases c pl e0 R as[mo + 1]! (fun y => F.beta #[y]) #[] (extra := some e)
  if isCasesOnRecursor (← getEnv) n then
    let I ← getConstInfoInduct n.getPrefix
    return ← casesApp c pl e e0 R I.numParams 1 I.ctors.length I.numIndices true
  if ← own n then
    let ps ← as.mapM (tr c false)
    let vs ← as.mapM fun a => encOf a
    let hs := evL r c (ps.zip vs).toList
    let xs := ps.toList.map (·.1)
    let x := T.apps (.c (← strOf n)) xs
    if let some (f, k, ih) := c.self then
      if f == n then
        let some i := c.ents.idxOf? (some k) | err m!"the counter of `{n}`"
        let F := T.bv i
        let vk := vn (.fvar k)
        let hs := mkAppN (mkConst ``ExprSpec.PEvL.cons) #[P r, c.env, F.e, listE xT (xs.map (·.e)), vk, listE vT vs.toList, bvP r c.env i vk, hs]
        return (T.apps (.c (← strOf n)) (F :: xs), mkAppN ih (#[c.env, listE xT ((F :: xs).map (·.e))] ++ as ++ #[hs]))
    need n
    if (← get).recs.contains n then
      let F := ofX (ExprSpec.lit .nt fuel)
      let pF := ev "litN" #[P r, c.env, toExpr [0], mkRawNatLit fuel, (T.app (.c "instOfNatNat") (.nat fuel)).e]
      let hs := mkAppN (mkConst ``ExprSpec.PEvL.cons) #[P r, c.env, F.e, listE xT (xs.map (·.e)), vn (mkRawNatLit fuel), listE vT vs.toList, pF, hs]
      return (T.apps (.c (← strOf n)) (F :: xs), mkAppN (mkConst (← evName n)) (#[mkRawNatLit fuel, c.env, listE xT ((F :: xs).map (·.e))] ++ as ++ #[hs]))
    return (x, mkAppN (mkConst (← evName n)) (#[c.env, listE xT (xs.map (·.e))] ++ as ++ #[hs]))
  let _ := us
  err m!"no rule (3: {e.getAppFn.ctorName}) for {e}"

partial def lit (c : Ctx) (pl : Bool) (k : Nat) (call : Bool := false) : M (T × Expr) := do
  let r ← read
  if call || pl && r.lvl ≥ 1 || r.lvl ≥ 2 then
    return ← withReader (fun r => { r with lvl := 0 }) <| tr c false (mkApp (mkConst ``Trial.lit64) (mkApp3 (mkConst ``OfNat.ofNat [0]) U (mkRawNatLit k) (mkApp (mkConst ``UInt64.instOfNat) (mkRawNatLit k))))
  return litT r c.env k pl

/-- the default value of an unused field -/
partial def dflt (c : Ctx) (pl : Bool) (t : TyI) : M (T × Expr) := do
  let r ← read
  if t.x.x == U' then return ← lit c pl 0
  if t.comps.isEmpty then return (t.dx, t.dp c.env)
  let (_, x, _, p) := tupP r c.env (← t.comps.toList.mapM fun k => do let (x, p) ← dflt c pl k; return (k.x, x, k.dv, p))
  return (x, p)

partial def usesOwn (e : Expr) : M Bool := do
  let r ← read
  return e.getUsedConstants.any fun n => r.ns.isPrefixOf ((privateToUserName? n).getD n) || prims.contains n

/-- the checked operation `f` of Helpers.nano is used -/
partial def useLib (f : String) : M Unit := modify fun s => { s with libs := if s.libs.contains f then s.libs else f :: s.libs }
partial def libP : M Expr := do return mkConst ((← read).ns ++ `nano.haslib)

partial def intP : M Expr := do return mkConst ((← read).ns ++ `nano.hasint)
/-- a call of an `Int` operation; `en` encodes the arguments -/
partial def libCall (c : Ctx) (f : String) (l : Name) (en : Expr) (as : Array Expr) (ps : List (T × Expr)) : M (T × Expr) := do
  let r ← read
  useLib "int"
  let xs := ps.map (·.1)
  return (.apps (.c f) xs, lem r c l (#[listE xT (xs.map (·.e)), ← intP] ++ as ++ #[evL r c (ps.zip (as.toList.map (mkApp en)))]))

/-- the value of a closed `Int` -/
partial def intVal (e : Expr) : M (Option Int) := do
  let env ← getEnv
  let .ok v := Kernel.whnf env {} e | return none
  if v.getAppNumArgs != 1 then return none
  let .ok (.lit (.natVal k)) := Kernel.whnf env {} v.appArg! | return none
  if v.isAppOf ``Int.ofNat then return some (k : Int) else if v.isAppOf ``Int.negSucc then return some (-(k : Int) - 1) else return none

/-- a literal of type `Int` -/
partial def intLit (c : Ctx) (pl : Bool) (e : Expr) (v : Int) : M (T × Expr) := do
  let r ← read
  if v < -(2 ^ 63) || v ≥ 2 ^ 63 then err m!"the number {v} does not fit in 64 bits (MUST_FIX_NAT_64BIT.md)"
  let k := (v % 2 ^ 64).toNat
  let (x, p) ← lit c pl k
  return (x, convTo r c x.e (vw (u64 k)) (mkApp eI e) p (mkApp3 (mkConst ``NatTrial.eI_w) (u64 k) e (rfl' (mkConst ``Int) e)))

/-- a literal of type `Nat` -/
partial def natLit (c : Ctx) (pl : Bool) (k : Nat) : M (T × Expr) := do
  let r ← read
  if k ≥ 2 ^ 64 then err m!"the number {k} does not fit in 64 bits (MUST_FIX_NAT_64BIT.md)"
  let (x, p) ← lit c pl k
  return (x, convTo r c x.e (vw (u64 k)) (mkApp eN (mkRawNatLit k)) p (mkApp3 (mkConst ``NatTrial.eN_w) (u64 k) (mkRawNatLit k) (rfl' (mkConst ``Nat) (mkRawNatLit k))))

/-- `a op b` on `Nat`, the operands translated -/
partial def natBin (c : Ctx) (op : String) (xa xb : T × Expr) (a b : Expr) : M (T × Expr) := do
  let r ← read
  let call (f : String) (l : Name) (h : Bool) : M (T × Expr) := do
    useLib f
    let hp ← if h then pure #[← libP] else pure #[]
    let hs := evL r c [(xa, mkApp eN a), (xb, mkApp eN b)]
    let X := mkConst (`NatTrial.Lib ++ Name.mkSimple s!"X_{f}")
    let hl := rfl' (mkApp (mkConst ``Option [0]) xT) (mkApp2 (mkConst ``Option.some [0]) xT X)
    let as := listE xT [xa.1.e, xb.1.e]
    return (.apps (.c f) [xa.1, xb.1], lem r c l (hp ++ #[hl, as, a, b, hs]))
  let direct (k : Nat) (l : Name) : M (T × Expr) := do
    let x := ofX (ExprSpec.binX k xa.1.x xb.1.x)
    let .app (.app (.app (.app (.app (.app (.c _ ls) t1) t2) t3) i) _) _ := x.x | err m!"operator table"
    return (x, lem r c l (#[toExpr ls] ++ #[t1, t2, t3, i].map (fun t => (ofX t).e) ++ #[xa.1.e, xb.1.e, a, b, xa.2, xb.2]))
  match op with
  | "add" => call "nano_nadd" ``NatTrial.nadd true
  | "succ" =>
    useLib "nano_nadd"
    let hs := evL r c [(xa, mkApp eN a), (xb, mkApp eN b)]
    let hl := rfl' (mkApp (mkConst ``Option [0]) xT) (mkApp2 (mkConst ``Option.some [0]) xT (mkConst ``NatTrial.Lib.X_nano_nadd))
    return (.apps (.c "nano_nadd") [xa.1, xb.1], lem r c ``NatTrial.nsucc #[← libP, hl, listE xT [xa.1.e, xb.1.e], a, b, rfl' (mkConst ``Nat) b, hs])
  | "mul" => call "nano_nmul" ``NatTrial.nmul true
  | "sub" => call "nano_nsub" ``NatTrial.nsub false
  | "div" => direct 9 ``NatTrial.divN
  | "mod" => direct 10 ``NatTrial.modN
  | _ => err m!"`Nat` operation `{op}` is not supported (MUST_FIX_NAT_64BIT.md)"

partial def lits (e : Expr) : M (Option Nat) := do
  match ← instantiateMVars e.consumeMData with
  | .lit (.natVal k) => return some k
  | e => return (← whnf e).rawNatLit?

partial def whnfTy (t : Expr) : M Expr := whnfR t
partial def enc (t : TyI) (e : Expr) : Expr := (mkApp t.enc e).hbeta
partial def encOf (e : Expr) : M Expr := do return enc (← ty (← inferType e)) e

partial def evL (r : Rd) (c : Ctx) : List ((T × Expr) × Expr) → Expr
  | [] => mkApp2 (mkConst ``ExprSpec.PEvL.nil) (P r) c.env
  | ((x, p), v) :: l => mkAppN (mkConst ``ExprSpec.PEvL.cons) #[P r, c.env, x.e, listE xT (l.map (·.1.1.e)), v, listE vT (l.map (·.2)), p, evL r c l]

/-- from a proof about `a` one about `e`, by `h : e = a` -/
partial def symConv (c : Ctx) (x : T) (R e a p h : Expr) : M Expr := do
  let en := (← ty R).enc
  return convTo (← read) c x.e (mkApp en a) (mkApp en e) p (mkApp6 (mkConst ``congrArg [1, 1]) R vT a e en (mkApp4 (mkConst ``Eq.symm [1]) R e a h))

/-- `e = e'` (proof `h`): the term of `e'` is used for `e` -/
partial def via (c : Ctx) (pl : Bool) (e h e' : Expr) : M (T × Expr) := do
  let r ← read
  let (x, p) ← tr c pl e'
  let R ← inferType e
  let en := (← ty R).enc
  let hs := mkApp6 (mkConst ``congrArg [1, 1]) R vT e' e en (mkApp4 (mkConst ``Eq.symm [1]) R e e' h)
  return (x, convTo r c x.e (mkApp en e') (mkApp en e) p hs)

/-- a word operation by its rule `lemma : (e).toUInt64 = W` (for `UInt64`: `e = W`): the term of `W` -/
partial def word (c : Ctx) (pl : Bool) (l : Name) (as : Array Expr) (e t : Expr) : M (T × Expr) := do
  let r ← read
  unless (← getEnv).contains l do err m!"this operation on {t} is not supported: {e}"
  let h := mkAppN (mkConst l) as
  let some (_, lhs, w) := (← inferType h).eq? | err m!"rule {l}"
  let (x, p) ← tr c pl w
  let hs := mkApp6 (mkConst ``congrArg [1, 1]) U vT w lhs (mkConst ``ExprSpec.V.w) (mkApp4 (mkConst ``Eq.symm [1]) U lhs w h)
  return (x, convTo r c x.e (vw w) (vw lhs) p hs)

/-- an operand that is an `if`, a `let` or a `match` is bound first -/
partial def hoist (_c : Ctx) (n : Name) (as : Array Expr) : M (Option Expr) := do
  if !(← read).gen then return none
  let e := mkAppN (← mkConstOf n as) as
  let mk (a : Expr) (e : Expr) : M (Option Expr) := do
    let t ← inferType a
    return some (.letE `h t a ((e.replace fun s => if s == a then some (.bvar 0) else none)) true)
  let args : Array Expr ←
    if n == ``ite || n == ``dite then pure (testOperands as[1]!)
    else if n == ``Decidable.decide then pure (testOperands as[0]!)
    else if n == ``BEq.beq then pure #[as[2]!, as[3]!]
    else if (conv? n).isSome then pure #[]
    else operandsOf n as
  for a in args do
    if a.hasLooseBVars then continue
    -- nano's reader also refuses a literal to the left of an operand with a shift (NumSpec, M12)
    let has (p : Name → Bool) (e : Expr) := (e.find? fun s => s.isConst && p s.constName!).isSome
    let shift := binOps.any (·.1 == n) && a == as[5]! && !a.isFVar && has (fun k => k == ``HShiftLeft.hShiftLeft || k == ``HShiftRight.hShiftRight) a &&
      has (fun k => k == ``OfNat.ofNat || (conv? k).isSome || narrowTs.any (·.1 == k)) as[4]!
    if shift || (← complex a) then
      -- the replacement works on the whole term: bvars under binders are shifted by `abstract`
      let t ← inferType a
      let some e' ← (withLocalDeclD `h t fun y => do
        let e' := e.replace fun s => if s == a then some y else none
        -- Lean may have written the operand in another form inside the `Decidable` instance: then the instance is made again
        let di := if n == ``ite || n == ``dite then some 2 else if n == ``Decidable.decide then some 1 else none
        let e' ← match di with
          | none => pure e'
          | some i =>
            let bs := e'.getAppArgs
            let want := mkApp (mkConst ``Decidable) bs[i - 1]!
            if ← withReducible (isDefEq (← inferType bs[i]!) want) then pure e'
            else pure (mkAppN e'.getAppFn (bs.set! i (← synthInstance want)))
        pure (some (Expr.letE `h t a (e'.abstract #[y]) true)) : M (Option Expr)) | pure ()
      let _ := mk
      return some e'
  return none
where
  mkConstOf (n : Name) (as : Array Expr) : M Expr := do
    let _ := as
    let ci ← getConstInfo n
    let ls := if n == ``ite || n == ``dite then [Level.one] else ci.levelParams.map fun _ => Level.zero
    return .const n ls

/-- the direct tests: `==`, `!=`, `=`, `<`, `≤` on words and `Nat`, their negations, `decide` of them -/
partial def cond (c : Ctx) (p : Expr) : M (Option Cond) := do
  let r ← read
  let p := p.consumeMData.hbeta
  let as := p.getAppArgs
  let some n := p.getAppFn.constName? | return none
  let word? (t : Expr) : M (Option Name) := do
    let t ← whnfR t
    if isWord t || t.isConstOf ``Nat || t.isConstOf ``Int then return t.constName? else return none
  -- compare the words `wa`, `wb` (or Nats) with `==` or `<`
  let mk (t : Name) (eq : Bool) (a b : Expr) (hq : Expr → Expr) (neg : Bool) : M (Option Cond) := do
    if t == ``Int then
      let (xa, pa) ← tr c r.gen a
      let (xb, pb) ← tr c r.gen b
      let f (x : T) : X := if eq then x.x else ExprSpec.binX 1 x.x NatTrial.lH
      let .app (.app (.app (.app (.app _ _) cx) dx) _) _ := ExprSpec.iteX .uw false (if eq then 1 else 2) (f xa) (f xb) (.nat 0) (.nat 0) | err m!"iteX"
      let q := mkApp2 (mkConst (if eq then ``NatTrial.eqBI else ``NatTrial.ltBI)) a b
      return some { c := ofX cx, d := ofX dx, q, hb := lem r c (if eq then ``NatTrial.eqI' else ``NatTrial.ltI') #[xa.e, xb.e, a, b, pa, pb], hq := hq q, neg }
    let isN := t == ``Nat
    let tT := if isN then mkConst ``Nat else U
    let (xa, pa) ← tr c r.gen a
    let (xb, pb) ← tr c r.gen b
    let (cx, dx) := match ExprSpec.iteX .uw false (if eq then 1 else 2) xa.x xb.x (.nat 0) (.nat 0) with
      | .app (.app (.app (.app (.app _ _) cx) dx) _) _ => (cx, dx) | _ => (.nat 0, .nat 0)
    let q := if eq then mkApp4 (mkConst ``BEq.beq [0]) tT (beqI isN) a b
      else mkApp2 (mkConst ``Decidable.decide) (mkApp4 (mkConst ``LT.lt [0]) tT (mkConst (if isN then ``instLTNat else ``instLTUInt64)) a b)
        (mkApp2 (mkConst (if isN then ``Nat.decLt else ``UInt64.decLt)) a b)
    let hb := match cx with
      | .app (.app (.app (.c "Eq" ls) B) (.app (.app (.app (.app (.c "BEq.beq" ls') T') I) _) _)) t' =>
        mkAppN (mkConst (if isN then ``NatTrial.eqN else ``ExprSpec.PEvB.eq))
          #[P r, c.env, toExpr ls, toExpr ls', (ofX B).e, (ofX T').e, (ofX I).e, xa.e, xb.e, (ofX t').e, a, b, pa, pb]
      | .app (.app (.app (.app (.c _ ls) T') I) _) _ =>
        mkAppN (mkConst (if isN then ``NatTrial.ltN else ``ExprSpec.PEvB.lt)) #[P r, c.env, toExpr ls, (ofX T').e, (ofX I).e, xa.e, xb.e, a, b, pa, pb]
      | _ => mkConst ``False
    return some { c := ofX cx, d := ofX dx, q, hb, hq := hq q, neg }
  let w (t : Name) (a : Expr) : Expr := if t == ``UInt64 || t == ``Nat then a else mkApp (mkConst (t ++ `toUInt64)) a
  let nw (t : Name) (s : String) (a b : Expr) := mkApp2 (mkConst (`Trial.nw ++ t ++ Name.mkSimple s)) a b
  match n with
  | ``GT.gt | ``GE.ge =>
    cond c (mkAppN (.const (if n == ``GT.gt then ``LT.lt else ``LE.le) [0]) #[as[0]!, as[1]!, as[3]!, as[2]!])
  | ``LT.lt =>
    let some t ← word? as[0]! | return none
    let (a, b) := (as[2]!, as[3]!)
    if t == ``Int then mk t false a b (fun _ => mkApp2 (mkConst ``NatTrial.q_ltI) a b) false
    else if t == ``UInt64 || t == ``Nat then mk t false a b (fun q => mkApp2 (mkConst ``Trial.q_dec) p q.appArg!) false
    else if t == ``Int64 then mk ``UInt64 false (bias a) (bias b) (fun _ => nw t "lt" a b) false
    else mk ``UInt64 false (w t a) (w t b) (fun _ => nw t "lt" a b) false
  | ``LE.le =>
    let some t ← word? as[0]! | return none
    let (a, b) := (as[2]!, as[3]!)
    if t == ``Int then mk t false b a (fun _ => mkApp2 (mkConst ``NatTrial.q_leI) a b) true
    else if t == ``UInt64 then mk t false b a (fun _ => mkApp2 (mkConst ``Trial.q_le) a b) true
    else if t == ``Nat then mk t false b a (fun _ => mkApp2 (mkConst ``Trial.q_leN) a b) true
    else if t == ``Int64 then mk ``UInt64 false (bias b) (bias a) (fun _ => nw t "le" a b) true
    else mk ``UInt64 false (w t b) (w t a) (fun _ => nw t "le" a b) true
  | ``Not => return (← cond c as[0]!).map fun k => { k with neg := !k.neg, hq := if k.neg then k.hq else mkApp3 (mkConst ``Trial.q_not) k.q as[0]! k.hq }
  | ``Ne => cond c (mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [1]) as[0]! as[1]! as[2]!))
  | ``Eq =>
    if let some t ← word? as[0]! then
      let (a, b) := (as[1]!, as[2]!)
      if t == ``Int then return ← mk t true a b (fun _ => mkApp2 (mkConst ``NatTrial.q_eqI) a b) false
      return ← mk (if t == ``Nat then t else ``UInt64) true (w t a) (w t b) (fun _ =>
        if t == ``UInt64 then mkApp2 (mkConst ``Trial.q_eq) a b else if t == ``Nat then mkApp2 (mkConst ``Trial.q_eqN) a b else nw t "eq" a b) false
    unless as[2]!.isConstOf ``Bool.true do return none
    let b := as[1]!.consumeMData
    let bs := b.getAppArgs
    if b.isAppOfArity ``BEq.beq 4 then
      let some t ← word? bs[0]! | return none
      if t == ``UInt64 || t == ``Nat then return ← mk t true bs[2]! bs[3]! (fun _ => mkApp (mkConst ``Trial.q_id) b) false
      let e := mkApp3 (mkConst ``Eq [1]) bs[0]! bs[2]! bs[3]!
      let h ← mkAppOptM ``beq_iff_eq #[bs[0]!, bs[1]!, none, bs[2]!, bs[3]!]
      if t == ``Int then return ← mk t true bs[2]! bs[3]! (fun q =>
        mkApp5 (mkConst ``Iff.trans) (eqT q) e p (mkApp2 (mkConst ``NatTrial.q_eqI) bs[2]! bs[3]!) (mkApp3 (mkConst ``Iff.symm) p e h)) false
      return ← mk ``UInt64 true (w t bs[2]!) (w t bs[3]!) (fun q =>
        mkApp5 (mkConst ``Iff.trans) (eqT q) e p (nw t "eq" bs[2]! bs[3]!) (mkApp3 (mkConst ``Iff.symm) p e h)) false
    if b.isAppOfArity ``bne 4 then
      let inner := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkAppN (mkConst ``BEq.beq [0]) bs) (mkConst ``Bool.true)
      let some k ← cond c inner | return none
      let h ← mkAppOptM ``Trial.q_bne #[bs[0]!, bs[1]!, bs[2]!, bs[3]!]
      return some { k with neg := true, hq := mkApp5 (mkConst ``Iff.trans) (eqT k.q) inner (mkApp (mkConst ``Not) p) k.hq h }
    if b.isAppOfArity ``Decidable.decide 2 then
      let some k ← cond c bs[0]! | return none
      if k.neg then return none
      return some { k with hq := mkApp5 (mkConst ``Iff.trans) (eqT k.q) bs[0]! p k.hq (mkApp3 (mkConst ``Iff.symm) p bs[0]! (mkApp2 (mkConst ``Trial.q_dec) bs[0]! bs[1]!)) }
    return none
  | _ => return none
where
  eqT (q : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) q (mkConst ``Bool.true)
  bias (a : Expr) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) U U U (mkApp2 (mkConst ``instHAdd [0]) U (mkConst ``instAddUInt64))
    (mkApp (mkConst ``Int64.toUInt64) a) (mkApp3 (mkConst ``OfNat.ofNat [0]) U (mkRawNatLit (2 ^ 63)) (mkApp (mkConst ``UInt64.instOfNat) (mkRawNatLit (2 ^ 63))))
  beqI (isN : Bool) : Expr :=
    if isN then mkApp2 (mkConst ``instBEqOfDecidableEq [0]) (mkConst ``Nat) (mkConst ``instDecidableEqNat)
    else mkApp2 (mkConst ``instBEqOfDecidableEq [0]) U (mkConst ``instDecidableEqUInt64)

/-- any decidable proposition as a Bool: (b, proof of `b = true ↔ p`) -/
partial def boolOf (p d : Expr) : M (Expr × Expr) := do
  let p := p.consumeMData.hbeta
  let as := p.getAppArgs
  let inst (q : Expr) : M Expr := synthInstance (mkApp (mkConst ``Decidable) q)
  let two (f l : Name) : M (Expr × Expr) := do
    let (a, ha) ← boolOf as[0]! (← inst as[0]!)
    let (b, hb) ← boolOf as[1]! (← inst as[1]!)
    return (mkApp2 (mkConst f) a b, mkAppN (mkConst l) #[a, b, as[0]!, as[1]!, ha, hb])
  match p.getAppFn.constName? with
  | some ``And => two ``Bool.and ``Trial.b_and
  | some ``Or => two ``Bool.or ``Trial.b_or
  | some ``Not => let (a, ha) ← boolOf as[0]! (← inst as[0]!); return (mkApp (mkConst ``Bool.not) a, mkApp3 (mkConst ``Trial.b_not) a as[0]! ha)
  | some ``Eq =>
    if as[0]!.isConstOf ``Bool && as[2]!.isConstOf ``Bool.true then return (as[1]!, mkApp (mkConst ``Trial.q_id) as[1]!)
    return (mkApp2 (mkConst ``Decidable.decide) p d, mkApp2 (mkConst ``Trial.q_dec) p d)
  | _ => return (mkApp2 (mkConst ``Decidable.decide) p d, mkApp2 (mkConst ``Trial.q_dec) p d)

/-- `if p then a else b`; `lit`: the `then` arm of a `match` on a literal as Lean wrote it -/
partial def trIte (c : Ctx) (pl : Bool) (R e p d a b : Expr) (lit : Option Expr) : M (T × Expr) := do
  let r ← read
  let i ← ty R
  match ← cond c p with
  | some k =>
    let (xa, pa) ← tr c pl a
    let (xb, pb) ← tr c pl b
    let x (t f : T) := T.apps (.c "ite" [1]) [i.x, k.c, k.d, t, f]
    let args (t f : T) (h1 h2 : Expr) := #[k.q, toExpr [1], i.x.e, k.c.e, k.d.e, t.e, f.e, k.hb, k.hq, h1, h2]
    if lit.isSome then
      let ps := p.getAppArgs
      return (x xa xb, lem r c ``NatTrial.ev_lit (#[ps[0]!, R, i.enc, ps[1]!, ps[2]!, d, a, b] ++ args xa xb pa pb))
    if k.neg then return (x xb xa, lem r c ``NatTrial.ev_ifn (#[R, i.enc, p, d, a, b] ++ args xb xa pb pa))
    return (x xa xb, lem r c ``NatTrial.ev_if (#[R, i.enc, p, d, a, b] ++ args xa xb pa pb))
  | none =>
    if lit.isSome then err m!"`match` on this literal is not supported: {e}"
    if !r.gen then err m!"this test is not nano's: {p}"
    let (q, h) ← boolOf p d
    let bT := mkConst ``Bool
    let e' := mkAppN (mkConst ``Bool.casesOn [1]) #[.lam `a bT R .default, q, b, a]
    via c pl e (mkAppN (mkConst ``Trial.ite_bool) #[R, p, d, q, a, b, h]) e'

/-- `I.rec` / `I.casesOn` of a type that is not recursive -/
partial def casesApp (c : Ctx) (pl : Bool) (e e0 R : Expr) (np nmo nmi ni : Nat) (cas : Bool) : M (T × Expr) := do
  let as := e.getAppArgs
  let f := e.getAppFn
  let total := np + nmo + nmi + ni + 1
  if as.size < total || ni != 0 then err m!"no rule (4: {e.getAppFn.ctorName}) for {e}"
  let (mi, minors) := if cas then (np + 1, as.extract (np + 2) (np + 2 + nmi)) else (np + 1 + nmi, as.extract (np + 1) (np + 1 + nmi))
  let x := as[mi]!
  if f.constName!.getPrefix == ``Int then err m!"`match` on the constructors of `Int` is not supported (use `if x < 0`, `x.toNat`, `x.natAbs`): {e}"
  if f.constName!.getPrefix == ``Nat then
    let (X, p) ← natCase f as total mi x
    -- `e0`, as written, is `e`
    if e0.hbeta == e then return (X, p)
    let some h ← (try stepEq e0.hbeta (fun e => return some (← hn e)) (all := true) catch _ => pure none) | return (X, p)
    return (X, ← symConv c X R e0.hbeta e p h)
  if as.size == total then trCases c pl e0 R x (fun y => mkAppN f (as.set! mi y)) minors
  else
    -- arguments after the arms (they may mention the scrutinee, in proofs): generalize it everywhere
    let e := mkAppN f as
    trCases c pl e0 R x (fun y => e.replace fun s => if s == x then some y else none) (minors.mapIdx fun _ m => m) (extra := some e)
where
  natCase (f : Expr) (as : Array Expr) (total mi : Nat) (x : Expr) : M (T × Expr) := do
    if !cas then err m!"`Nat.rec` is not supported: {e}"
    let .fvar xf := (← hn x) | return ← tr c pl (.letE `n (mkConst ``Nat) x (mkAppN f ((as.map fun a => if a == x then .bvar 0 else a))) true)
    let some i := c.ents.idxOf? (some xf) | err m!"the variable {x} is not available here"
    let F (y : Expr) : Expr :=
      if as.size == total then mkAppN f (as.set! mi y) else (mkAppN f as).replace fun s => if s == x then some y else none
    let N := mkConst ``Nat
    let arm (y : Expr) : M Expr := do
      let some a ← reduceMatch (F y) | err m!"no rule (6) for {e}"
      pure a
    let armP (c : Ctx) (y : Expr) : M (T × Expr) := do
      let a ← arm y
      let (x, p) ← tr c pl a
      let some h ← stepEq (F y) reduceMatch | return (x, p)
      return (x, ← symConv c x R (F y) a p h)
    let (xz, pz) ← armP c (mkConst ``Nat.zero)
    let (xs, ps) ← withLocalDeclD `k N fun k => do
      let (xs, p) ← armP (c.push (some k.fvarId!) (mkApp eN k)) (mkApp (mkConst ``Nat.succ) k)
      return (xs, ← mkLambdaFVars #[k] p)
    let iR ← ty R
    let .app (.app (.app (.app (.app _ _) cx) dx) _) _ := ExprSpec.iteX .uw false 1 (.bv i) NatTrial.z0 (.nat 0) (.nat 0) | err m!"iteX"
    let (o, po) ← lit c false 1 ((← read).lvl ≥ 1)
    let X := T.apps (.c "ite" [1]) [iR.x, ofX cx, ofX dx, xz, .lt true tU (ofX (ExprSpec.binX 2 (.bv i) o.x)) xs]
    let v := mkApp eN x
    return (X, lem (← read) c ``NatTrial.ev_natCase #[R, iR.enc, .lam `n N (F (.bvar 0)) .default, x, mkNatLit i, (ofX dx).e, tU.e, xz.e, xs.e, iR.x.e, o.e,
      rfl' (mkApp (mkConst ``Option [0]) vT) (optV v), po, pz, ps])

/-- the value `x` of an inductive type is opened, and the arms are chosen by its tag. `F y`: the term with `y` for `x` -/
partial def trCases (c : Ctx) (pl : Bool) (e0 R x : Expr) (F0 : Expr → Expr) (minors : Array Expr) (extra : Option Expr := none) : M (T × Expr) := do
  let r ← read
  -- the statement is about the term as it was written (`e0`, with `y` for the scrutinee): stated about its unfolded form, the kernel would have to
  -- compare the two, and evaluates `x` to do that
  let e0 := e0.hbeta
  let F := match e0.getAppArgs.findIdx? (· == x) with
    | some i => if e0.getAppFn.isConst && extra.isNone then fun y => mkAppN e0.getAppFn (e0.getAppArgs.set! i y) else F0
    | none => F0
  let S ← whnfTy (← inferType x)
  let iS ← ty (← inferType x)
  if S.isConstOf ``Int64 then err m!"`match` on an `Int64` literal is not supported (write `if a == 3 then ..`)"
  if iS.fields.isEmpty then err m!"`match` on a value of type {S} is not supported"
  let .const In us := (← whnf S).getAppFn | err m!"type {S}"
  let ps := (← whnf S).getAppArgs
  let I ← getConstInfoInduct In
  let iR ← ty R
  let (xx, px) ← tr c r.gen x
  let n := iS.comps.size
  let tagged := iS.fields.size != 1 || iS.fields.all (·.isEmpty)
  let ts := iS.comps.toList.map (·.x)
  -- the context after opening, for the parts' values and variables
  let openC (c : Ctx) (vs : Array Expr) (fv : Array (Option FVarId)) : Ctx := Id.run do
    if n == 1 then return c.push fv[0]! vs[0]!
    let mut c := c
    for k in [0:n - 1] do
      c := c.push fv[k]! vs[k]!
      c := c.push (if k == n - 2 then fv[n - 1]! else none) (tup vp (vs.extract (k + 1) n).toList)
    return c
  let tagIx := if n == 1 then 0 else 2 * (n - 1) - 1
  let mut arms : Array (T × (Array Expr → Expr → Expr) × Expr) := #[]
  let mut off := if tagged then 1 else 0
  let ctorE (j : Nat) (ys : Array Expr) := mkAppN (mkConst I.ctors[j]! us) (ps ++ ys)
  -- first the arms' terms and proofs (closed over the fields), then the chain
  let mut res : Array (T × Expr) := #[]
  let mut offs := #[]
  let parts (j off : Nat) (ys : Array Expr) : Array Expr × Array (Option FVarId) := Id.run do
    let mut vs := #[]; let mut fv := #[]
    for k in [0:n] do
      if tagged && k == 0 then vs := vs.push (vw (u64 j)); fv := fv.push none
      else if k ≥ off && k < off + ys.size then vs := vs.push (enc iS.comps[k]! ys[k - off]!); fv := fv.push (some ys[k - off]!.fvarId!)
      else vs := vs.push iS.comps[k]!.dv; fv := fv.push none
    return (vs, fv)
  for j in [0:iS.fields.size] do
    let fs := iS.fields[j]!
    let o := off
    let p ← withLocalDeclsD (fs.map fun f => (`y, fun _ => pure f)) fun ys => do
      let (vs, fv) := parts j o ys
      let body ← match extra with
        | none => pure (minors[j]!.beta ys)
        | some _ => do
          let e := F0 (ctorE j ys)
          let some e' ← reduceMatch e | err m!"no rule (5: {e.getAppFn.ctorName}) for {e}"
          pure e'
      let cj := openC c vs fv
      let (x, p) ← tr cj pl body
      let p ← do
        let e := F (ctorE j ys)
        if extra.isSome then pure p else match ← (try stepEq e reduceMatch catch _ => pure none) with
          | some h => symConv cj x R e body p h
          | none => pure p
      return (x, ← mkLambdaFVars ys p)
    res := res.push p; offs := offs.push o; off := off + fs.size
  let _ := arms; arms := #[]
  let tagLit (j : Nat) := (litT r c.env j).1
  let (cxs, dxs) := ((List.range iS.fields.size).map fun j =>
    match ExprSpec.iteX .uw false 1 (.bv tagIx) (tagLit j).x (.nat 0) (.nat 0) with
    | .app (.app (.app (.app (.app _ _) cx) dx) _) _ => (ofX cx, ofX dx) | _ => (.nat 0, .nat 0)).unzip
  let k := iS.fields.size
  -- chain.(j) = the tests from j on
  let mut chain : Array T := #[res[k - 1]!.1]
  for i in [1:k] do
    let j := k - 1 - i
    chain := chain.push (.apps (.c "ite" [1]) [iR.x, cxs[j]!, dxs[j]!, res[j]!.1, chain.back!])
  let chn := chain.reverse
  let body := chn[0]!
  -- the opened term: opens.(k) is under the pushes before it
  let tyFrom (i : Nat) : T := tup prodT (ts.drop i)
  let openX (i : Nat) (scrut inner : T) : T :=
    .apps (.c "Prod.casesOn" [1, 0, 0]) [ts[i]!, tyFrom (i + 1), .lam (tyFrom i) iR.x, scrut, .lam ts[i]! (.lam (tyFrom (i + 1)) inner)]
  let mut inner := body
  let mut inners := [body]   -- innermost first
  if n ≥ 2 then
    for i' in [0:n - 1] do
      let i := n - 2 - i'
      inner := openX i (if i == 0 then xx else .bv 0) inner
      inners := inner :: inners
  let X := if n == 1 then T.lt true ts[0]! xx body else inner
  let motive ← withLocalDeclD `y S fun y => do
    mkLambdaFVars #[y] (.forallE `h (mkApp4 (mkConst ``ExprSpec.PEv) (P r) c.env xx.e (enc iS y))
      (mkApp4 (mkConst ``ExprSpec.PEv) (P r) c.env X.e (mkApp iR.enc (F y))) .default)
  let mut pms := #[]
  for j in [0:k] do
    let fs := iS.fields[j]!
    let pm ← withLocalDeclsD (fs.map fun f => (`y, fun _ => pure f)) fun ys => do
      let (vs, fv) := parts j offs[j]! ys
      let val := mkApp iR.enc (F (ctorE j ys))
      let cj := openC c vs fv
      let pArm := res[j]!.2.beta ys
      -- the tests before `j` fail, the test of `j` holds
      let evb (i : Nat) : Expr := match cxs[i]!.x with
        | .app (.app (.app (.c _ ls) B) (.app (.app (.app (.app (.c _ ls') T') I) _) _)) t' =>
          mkAppN (mkConst ``ExprSpec.PEvB.eq) #[P r, cj.env, toExpr ls, toExpr ls', (ofX B).e, (ofX T').e, (ofX I).e, (T.bv tagIx).e, (tagLit i).e, (ofX t').e,
            u64 j, u64 i, bvP r cj.env tagIx (vw (u64 j)), (litT r cj.env i).2]
        | _ => mkConst ``False
      let ite (s : String) (i : Nat) (p : Expr) : Expr :=
        ev s #[P r, cj.env, toExpr [1], iR.x.e, cxs[i]!.e, dxs[i]!.e, res[i]!.1.e, chn[i + 1]!.e, val, evb i, p]
      let mut p := if j == k - 1 then pArm else ite "iteT" j pArm
      for i' in [0:j] do p := ite "iteF" (j - 1 - i') p
      let hT := mkApp4 (mkConst ``ExprSpec.PEv) (P r) c.env xx.e (enc iS (ctorE j ys))
      withLocalDeclD `h hT fun h => do
        let mut p := p
        if n == 1 then p := ev "lt" #[P r, c.env, toExpr true, ts[0]!.e, xx.e, body.e, vs[0]!, val, h, p]
        else
          -- open from the inside out
          for i' in [0:n - 1] do
            let i := n - 2 - i'
            let mut ci := c
            for q in [0:i] do
              ci := ci.push none vs[q]!
              ci := ci.push none (tup vp (vs.extract (q + 1) n).toList)
            let rest := tup vp (vs.extract (i + 1) n).toList
            let sc : T := if i == 0 then xx else .bv 0
            let ps := if i == 0 then h else bvP r ci.env 0 (tup vp (vs.extract i n).toList)
            p := ev "cases" #[P r, ci.env, toExpr [1, 0, 0], ts[i]!.e, (tyFrom (i + 1)).e, (T.lam (tyFrom i) iR.x).e, sc.e, ts[i]!.e, (tyFrom (i + 1)).e,
              inners[i + 1]!.e, vs[i]!, rest, val, ps, p]
        mkLambdaFVars (ys.push h) p
    pms := pms.push pm
  return (X, mkApp (mkAppN (mkConst (In ++ `casesOn) (0 :: us)) (ps ++ #[motive, x] ++ pms)) px)
partial def evName (n : Name) : M Name := do return (← read).ns ++ `nano ++ Name.mkSimple s!"ev_{← strOf n}"

/-- the def `n`: its term and its theorem, after the defs it uses -/
partial def need (n : Name) : M Unit := do
  if (← get).done.contains n then return
  modify fun s => { s with done := s.done.insert n }
  let s ← strOf n
  withReader (fun r => { r with lvl := (r.lvls.lookup s).getD 0 }) do
  let r ← read
  let ci ← getConstInfo n
  -- ROADMAP invariant 3: no attribute that lets the compiled code differ from the definition
  if (Compiler.getImplementedBy? (← getEnv) n).isSome || isExtern (← getEnv) n then err m!"`{s}` has `implemented_by` or `extern`: Lean runs other code than its definition"
  let f := mkConst n
  -- the body and, when it is not Lean's own value, the proof that the def is equal to it
  let (body, eqn) ← bodyOf n s
  let isRec := body.getUsedConstants.contains n
  if isRec then modify fun s => { s with recs := s.recs.insert n }
  let (X, thm, pf) ← withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) <| forallTelescope ci.type fun xs R => do
    let tys ← xs.mapM fun x => do ty (← inferType x)
    let iR ← ty R
    let c0 : Ctx := (xs.zip tys).foldl (fun c (x, t) => c.push (some x.fvarId!) (enc t x)) {}
    let vT' := listE vT ((xs.zip tys).toList.map fun (x, t) => enc t x)
    let b ← hn (body.beta xs)
    let lam (b : T) : T := tys.foldr (fun t b => .lam t.x b) b
    let nmE := mkStrLit s
    let stmt (as : Array Expr) (vs : Expr) (env asE : Expr) : Expr × Expr :=
      (mkApp4 (mkConst ``ExprSpec.PEvL) (P r) env asE vs, mkApp4 (mkConst ``ExprSpec.PEv) (P r) env
        (mkApp2 (mkConst ``ExprSpec.apps) (T.c s).e asE) (enc iR (mkAppN f as)))
    let evT := mkApp (mkConst ``List [0]) vT
    let xsT := mkApp (mkConst ``List [0]) xT
    let xN := r.ns ++ `nano ++ Name.mkSimple s!"X_{s}"
    -- Ev.call for the arguments `as`, from a proof about the body at the value `v`
    let call (as : Array Expr) (vs env asE h : Expr) (b : T) (v pb : Expr) : Expr :=
      let pb := match eqn with
        | none => pb
        | some q => convTo r { env := revE vs } b.e v (enc iR (mkAppN f as)) pb
          (mkApp6 (mkConst ``congrArg [1, 1]) R vT (body.beta as) (mkAppN f as) iR.enc
            (mkApp4 (mkConst ``Eq.symm [1]) R (mkAppN f as) (body.beta as) (mkAppN q as)))
      ev "call" #[P r, env, nmE, asE, vs, mkConst xN, b.e, enc iR (mkAppN f as), h, rfl' (mkApp (mkConst ``Option [0]) xT) (mkApp2 (mkConst ``Option.some [0]) xT (mkConst xN)),
        rfl' (mkApp (mkConst ``Option [0]) xT) (mkApp2 (mkConst ``Option.some [0]) xT b.e), pb]
    unless isRec do
      let (x, p) ← tr c0 false b
      let (thm, pf) ← withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
        let (ha, hc) := stmt xs vT' env asE
        withLocalDeclD `h ha fun h => do
          let all := #[env, asE] ++ xs ++ #[h]
          return (← mkForallFVars all hc, ← mkLambdaFVars all (call xs vT' env asE h x (enc iR (body.beta xs)) p))
      return (lam x, thm, pf)
    -- recursion: a counter `n` is the new first parameter
    useLib "nano_trap"
    let ctxAt (v : Expr) : Ctx := (xs.zip tys).foldl (fun c (x, t) => c.push (some x.fvarId!) (enc t x)) (({} : Ctx).push none v)
    let vsAt (k : Expr) := listE vT (vn k :: (xs.zip tys).toList.map fun (x, t) => enc t x)
    let natT := mkConst ``Nat
    let motive ← withLocalDeclD `n natT fun k => withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
      let (ha, hc) := stmt xs (vsAt k) env asE
      return ← mkLambdaFVars #[k] (← mkForallFVars (#[env, asE] ++ xs) (.forallE `h ha hc .default))
    let zero := mkConst ``Nat.zero
    let stop := T.app (.c "nano_trap") (ofX NatTrial.z0)
    let (dx, _) ← dflt (ctxAt (vn zero)) false iR
    let zx := T.lt true tU stop dx
    let ixF := xs.size
    let M' := T.lam tNat iR.x
    let (sx, sp) ← withLocalDeclD `k natT fun k => do
      let succ := mkApp (mkConst ``Nat.succ) k
      withLocalDeclD `ih (motive.beta #[k]) fun ih => do
        let c1 := { (ctxAt (vn succ)).push (some k.fvarId!) (vn k) with self := some (n, k.fvarId!, ih) }
        let (x, p) ← tr c1 false b
        return (x, ← mkLambdaFVars #[k, ih] p)
    let bx := T.apps (.c "Nat.casesOn" [1]) [M', .bv ixF, zx, .lam tNat sx]
    let minor (kv : Expr) (mk : Expr → Expr → Expr) : M Expr := do
      -- `mk env' value`: the proof about the body
      withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
        let (ha, _) := stmt xs (vsAt kv) env asE
        withLocalDeclD `h ha fun h => do
          let v := enc iR (body.beta xs)
          mkLambdaFVars (#[env, asE] ++ xs ++ #[h]) (call xs (vsAt kv) env asE h bx v (mk (ctxAt (vn kv)).env v))
    let hz ← minor zero fun env v => ev "natZ" #[P r, env, toExpr [1], M'.e, (T.bv ixF).e, zx.e, tNat.e, sx.e, v, bvP r env ixF (vn zero),
      mkAppN (mkConst ``NatTrial.stopArm) #[P r, env, mkConst (r.ns ++ `nano.haslib), toExpr true, tU.e, dx.e, v]]
    let hs ← withLocalDeclD `k natT fun k => withLocalDeclD `ih (motive.beta #[k]) fun ih => do
      let succ := mkApp (mkConst ``Nat.succ) k
      mkLambdaFVars #[k, ih] (← minor succ fun env v =>
        ev "natS" #[P r, env, toExpr [1], M'.e, (T.bv ixF).e, zx.e, tNat.e, sx.e, k, v, bvP r env ixF (vn succ), sp.beta #[k, ih]])
    let (thm, pf) ← withLocalDeclD `n natT fun k => do
      return (← mkForallFVars #[k] (motive.beta #[k]), ← mkLambdaFVars #[k] (mkAppN (mkConst ``Nat.rec [0]) #[motive, hz, hs, k]))
    return (.lam tNat (lam bx), thm, pf)
  let tyX ← forallTelescope ci.type fun xs R => do
    let mut t := (← ty R).x
    for x in xs.reverse do t := .pi (← ty (← inferType x)).x t
    return if isRec then .pi tNat t else t
  unless r.gen do
    let some (t, v) := r.given.lookup s | err m!"`{s}` is not a def of nano's table"
    unless t == tyX.x && v == X.x do err m!"`{s}`: nano's front end reads another term\n nano: {v.ser}\n tool: {X.x.ser}"
  modify fun st => { st with outs := st.outs.push { name := s, ty := tyX, val := X, decls := [(r.ns ++ `nano ++ Name.mkSimple s!"ev_{s}", thm, pf)] } }
where
  revE (vs : Expr) : Expr := mkApp2 (mkConst ``List.reverse [0]) vT vs

/-- the def's body as a function of its parameters, and a proof of `∀ xs, n xs = body xs` when that is not by unfolding -/
partial def bodyOf (n : Name) (s : String) : M (Expr × Option Expr) := do
  let r ← read
  let strip (e : Expr) : M Expr := do Core.transform (← instantiateMVars e) (post := fun e => return .done e.consumeMData)
  let ci ← getConstInfo n
  let (lean, eqn) ← match ← getUnfoldEqnFor? n (nonRec := false) with
    | none => pure (← strip ci.value!, none)
    | some q => do
      let v ← forallTelescope (← getConstInfo q).type fun xs t => do
        let some (_, _, rhs) := t.eq? | err m!"eq_def of {n}"
        mkLambdaFVars xs rhs
      pure (← strip v, some (mkConst q))
  return (lean, eqn)
end

/-! ## the command -/
/-- the rows of Helpers.nano that `libs` needs -/
def libRows (libs : List String) : List (String × X × X) :=
  if libs.isEmpty then [] else
    match ExprSpec.emitXs helperText.toUTF8.toList with
    | .ok o => o.filter fun (n, _, _) => n == "nano_push" || n == "nano_trap" || libs.contains n || libs.contains "int" && (n == "nano_nmul" || n.startsWith "nano_i")
    | .error _ => panic! "Helpers.nano"

def addThm (n : Name) (type value : Expr) : MetaM Unit := do
  -- not asynchronously: the kernel's answer is waited for
  try withTheReader Core.Context (fun c => { c with maxRecDepth := 1000000 }) <| withOptions (fun o => maxRecDepth.set (o.setBool `Elab.async false) 1000000) <| addDecl (.thmDecl { name := n, levelParams := [], type, value }) (forceExpose := true)
  catch e => throwError "nat_prove: the kernel refuses the proof `{n}` (a bug of the tool): {e.toMessageData}"

/-- above this many bytes the kernel does not run `emitXs`; `emitXs src = .ok table` is then a hypothesis of the theorem -/
def textLimit : Nat := 800

/-- the defs of a text whose numerals nano's front end refuses (`NumSpec`) -/
def badDefs (t : String) : List String :=
  match (((ExprSpec.lexN t.toUTF8.toList).bind DsSpec.ds).bind ParSpec.tokens).bind fun toks => ParSpec.pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with
  | some (ds, as) => (ds.zip as).filterMap fun (d, a) => if NumSpec.numOkD (as.map (·.kind)) (as.map (·.nres)) a then none else some (ExprSpec.nameS d.name)
  | none => []

def run (gen : Bool) (file : String) : Elab.Command.CommandElabM Unit := do
  let ns ← getCurrNamespace
  let t0 ← IO.monoMsNow
  Elab.Command.liftTermElabM do
    let env ← getEnv
    let mine := env.constants.map₂.toList.filterMap fun (n, ci) =>
      let u := (privateToUserName? n).getD n
      if ci.isDefinition && ns.isPrefixOf u && u != ns && (!gen || !u.isInternal) then some (n, u) else none
    let isM (u : Name) := match u with | .str _ "m" => true | _ => false
    let given ← if gen then pure [] else do
      match ExprSpec.emitXs (← IO.FS.readBinFile file).toList with
      | .ok o => pure o | .error w => throwError "nat_prove: nano's front end rejects the text: {w}"
    let mut names : List (Name × String) := []
    for (s, _, _) in given do
      match mine.filter fun (_, u) => u.getString! == s with
      | [(n, _)] => names := (n, s) :: names
      | l => throwError "nat_prove: {l.length} Lean defs for nano's `{s}`"
    let [(m, _)] := mine.filter fun (_, u) => isM u | throwError "nat_prove: one def `m` is needed"
    let L8 := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    unless ← isDefEq (← inferType (mkConst m)) (← mkArrow L8 L8) do throwError "nat_prove: `m` is not `List UInt8 → List UInt8`"
    let mut rd : Rd := { ns, gen, given, names := if gen then [(m, "m"), (``Trial.lit64, "nano_lit")] else names }
    let once (rd : Rd) (n0 : Nat) := (((if gen then need m else for (s, _, _) in given do
      for (n, s') in names do if s' == s then need n) : M Unit).run rd).run { auxN := n0 }
    let table (st : St) := libRows st.libs ++ st.outs.toList.map fun d => (d.name, d.ty.x, d.val.x)
    let mut ((), st) ← once rd 0
    let mut bytes := []
    if gen then
      let text (st : St) : MetaM (Except (Option MessageData) String) := do
        let o := table st
        let some t := ExprSpec.decProg o | throwError "nat_prove: a term is outside nano's text"
        IO.FS.writeFile (file ++ ".nano") t
        match ExprSpec.emitXs t.toUTF8.toList with
        | .error "num" => return .error none
        | .error w => return .error (some m!"nat_prove: nano's front end rejects the generated text: {w}\n{t}")
        | .ok o' => return if o' == o then .ok t else .error (some m!"nat_prove: nano's front end reads the generated text as another table\n{t}")
      let mut tx ← text st
      for _ in [0:8] do
        if tx matches .ok _ then break
        let lv (n : String) := (rd.lvls.lookup n).getD 0
        let all := (table st).map (·.1)
        let bad ← if tx matches .error (some _) then pure all else pure (badDefs (ExprSpec.decProg (table st)).get!)
        let bad := if bad.isEmpty then all else bad
        if bad.all (lv · ≥ 2) then break
        rd := { rd with lvls := all.map fun n => (n, if bad.contains n then min 2 (lv n + 1) else lv n) }
        let ((), st') ← once rd st.auxN
        st := st'; tx ← text st
      match tx with
      | .ok t => bytes := t.toUTF8.toList
      | .error (some w) => throwError w
      | .error none => throwError "nat_prove: nano's front end rejects the generated text: num (defs {badDefs (ExprSpec.decProg (table st)).get!})\n{(ExprSpec.decProg (table st)).get!}"
    else
      unless given == table st do throwError "nat_prove: another table"
      bytes := (← IO.FS.readBinFile file).toList
    let o := table st
    let nn := ns ++ `nano
    let addDef (n : Name) (type value : Expr) := addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := ReducibilityHints.abbrev, safety := .safe })
    let xx := mkApp2 (mkConst ``Prod [0, 0]) xT xT
    let row := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) xx
    let mut rows := []
    for (n, _, _) in libRows st.libs do
      let k (s : String) := mkConst (`NatTrial.Lib ++ Name.mkSimple s!"{s}_{n}")
      rows := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) xx (mkStrLit n) (mkApp4 (mkConst ``Prod.mk [0, 0]) xT xT (k "T") (k "X")) :: rows
    for d in st.outs do
      addDef (nn ++ Name.mkSimple s!"T_{d.name}") xT d.ty.e
      addDef (nn ++ Name.mkSimple s!"X_{d.name}") xT d.val.e
      rows := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) xx (mkStrLit d.name)
        (mkApp4 (mkConst ``Prod.mk [0, 0]) xT xT (mkConst (nn ++ Name.mkSimple s!"T_{d.name}")) (mkConst (nn ++ Name.mkSimple s!"X_{d.name}"))) :: rows
    addDef (tableN rd) (mkApp (mkConst ``List [0]) row) (listE row rows.reverse)
    let t1 ← IO.monoMsNow
    unless st.libs.isEmpty do
      let hl (n : String) := rfl' (mkApp (mkConst ``Option [0]) xT) (mkApp2 (mkConst ``Option.some [0]) xT (mkConst (`NatTrial.Lib ++ Name.mkSimple s!"X_{n}")))
      addThm (nn ++ `haslib) (mkApp (mkConst ``NatTrial.HasLib) (P rd)) (mkApp3 (mkConst ``NatTrial.HasLib.mk) (P rd) (hl "nano_push") (hl "nano_trap"))
      if st.libs.contains "int" then
        addThm (nn ++ `hasint) (mkApp (mkConst ``NatTrial.HasInt) (P rd)) (mkAppN (mkConst ``NatTrial.HasInt.mk) (#[P rd, mkConst (nn ++ `haslib)] ++
          #["nmul", "iabs", "ipos", "imin", "iadd", "isub", "imul", "idiv", "imod", "itonat"].map fun n => hl ("nano_" ++ n)))
    for d in st.outs do for (n, t, p) in d.decls do addThm n t p
    let mE := mkConst m
    let evM ← withLocalDeclD `input L8 fun s => do
      let v := mkApp (mkConst ``ExprSpec.V.l) s
      let env := listE vT [v]
      let b0 := (T.bv 0).e
      let P := P rd
      let pf := mkAppN (mkConst (nn ++ `ev_m)) #[env, listE xT [b0], s,
        mkAppN (mkConst ``ExprSpec.PEvL.cons) #[P, env, b0, listE xT [], v, listE vT [], bvP rd env 0 v, mkApp2 (mkConst ``ExprSpec.PEvL.nil) P env]]
      let st := mkApp4 (mkConst ``ExprSpec.PEv) P env (mkConst ``ExprSpec.mainX) (mkApp (mkConst ``ExprSpec.V.l) (mkApp mE s))
      return (← mkForallFVars #[s] st, ← mkLambdaFVars #[s] pf)
    addThm (nn ++ `computes) evM.1 evM.2
    let t2 ← IO.monoMsNow
    let srcN := nn ++ `src
    addDef srcN L8 (listE (mkConst ``UInt8) (bytes.map toExpr))
    let srcE := mkConst srcN; let tabE := mkConst (tableN rd)
    let concl := mkApp2 (mkConst ``And) (mkApp2 (mkConst ``Trial.CodeComputes) srcE mE) (mkApp2 (mkConst ``NatTrial.RightOrStops) srcE mE)
    -- NANO_TEXT_LIMIT (bytes) overrides the limit; the fuzzer sets 0 (the hypothesis stays in the statement)
    let lim := ((← IO.getEnv "NANO_TEXT_LIMIT").bind (·.toNat?)).getD textLimit
    let small := bytes.length ≤ lim
    let errT := mkConst ``String
    let readT ← mkEq (mkApp (mkConst ``ExprSpec.emitXs) srcE)
      (mkApp3 (mkConst ``Except.ok [0, 0]) errT (mkApp (mkConst ``List [0]) row) tabE)
    let fin (h : Expr) := mkAppN (mkConst ``NatTrial.both) #[srcE, tabE, mE, mkConst (nn ++ `computes), h]
    if small then
      let h := mkApp3 (mkConst ``Trial.reads_ok) srcE tabE (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
      addThm (nn ++ `reads) readT h
      addThm (nn ++ `correct) concl (fin (mkConst (nn ++ `reads)))
    else
      addThm (nn ++ `correct_if_read) (.forallE `text_is_read_as_table readT concl .default) (.lam `h readT (fin (.bvar 0)) .default)
    let t3 ← IO.monoMsNow
    -- the final environment holds the theorems themselves (not promises)
    for d in st.outs do for (n, _, _) in d.decls do
      let some (.thmInfo _) := (← getEnv).toKernelEnv.find? n | throwError "nat_prove: {n} is missing"
    let main := nn ++ (if small then `correct else `correct_if_read)
    let ax ← collectAxioms main
    for a in ax do unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "nat_prove: axiom {a}"
    logInfo m!"nat_prove ok: {main}; m = {m}; {o.length} defs, {bytes.length} bytes; translate {t1 - t0} ms, kernel {t2 - t1} ms, text {t3 - t2} ms{if small then "" else " (text: NOT in the kernel, a hypothesis)"}; axioms {ax}"

elab "nat_prove" f:str : command => run true f.getString
end NatGen

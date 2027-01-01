/- TRIAL: the proof-writing tool (Testing/notes/TRIAL_PROOFGEN.md). Untrusted: every theorem it states is checked by Lean's kernel, and
whatever it cannot do is an error (no theorem). `nano_prove gen "OUT"`: for the program in the current namespace (`m`, and the defs it
uses) it makes nano's table and text (OUT.nano) and proves that the table computes Lean's `m`. `nano_prove check "FILE"`: the same for the
table nano's front end reads from FILE, the program's own text.
`tr` walks Lean's term; for a subterm `e : T` it returns nano's term `x` and a proof of `Ev P env x (enc T e)`, where `enc T : T → V`:
words `.w`, `UIntN` / `Int64` by `.toUInt64`, a type with one constructor = its fields as nested pairs, with more = a tag, then all fields.
A program that computes with `Nat` / `Int`, or recurses in another way than nano's loop, is done in `nat` mode (NAT-TRIAL's rules, Testing/nattrial/): a number
is one word, an operation whose result does not fit runs into nano's capacity stop, and a recursive def counts down from 2^64 - 1. The proofs are then
about `PEv` ("every value of a run below the capacity is v") instead of `Ev`; the rules have the same names, so `cap` renames them at the end.
The normaliser idea (matchers unfolded, loops read from `eq_def`) and `toExpr` / `proveEq` are Testing/nano/expr/{lean_expr,terms_main}.lean's. -/
import ListRules
import ProofLemmas
import TextCheck
import Terms
import NatFinal
import Nano.Lexer.NameTab
import terms_lemmas
import Lean
open Lean Meta Elab
open ExprSpec (X)
namespace ProofGen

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
  -- loops made from a recursive def (`special`): the def's name, its body, the theorem `def = body`; and which term each stands for
  aux : List (Name × Expr × Name) := []
  auxKey : ExprMap Name := {}
  auxNames : List (Name × String) := []
  ids : List (X × String) := []  -- the types that have an identity function in the text, and its name (`typed`)
  -- the unfolding steps of `hn` (from, to, proof), when they are asked for (`hnT`); and the generic theorems `K xs = body xs` they use
  trace : Option (Array (Expr × Expr × Expr)) := none
  unf : ExprMap Name := {}
  libs : List String := []       -- `nat` mode: the checked operations used (Helpers.nano)
  recs : NameSet := {}           -- `nat` mode: the recursive defs: a counter is their first parameter

structure Rd where
  ns : Name                      -- the program's namespace
  gen : Bool                     -- make the text (else: nano's own table is given)
  given : List (String × X × X) := []
  -- how far a def's literals are kept from nano's number rules (NumSpec): 0: `k + 0` where a bare literal would be a `Nat`;
  -- 1: `nano_lit k` there; 2: `nano_lit k` everywhere, and `nano_lit a <<< b`;
  -- 3: also `nano_lit (let ..)`, an identity function around each `let`, `match`, `if` or pair whose type the text does not show (`typed`). Raised per def when nano's reader refuses it
  lvls : List (String × Nat) := []
  lvl : Nat := 0
  names : List (Name × String)   -- checked mode: the program's defs and nano's names
  etas : List String := []       -- checked mode: `P.mk p.x p.y = p` for the program's structures,
  fields : List String := []     -- and `(if c then a else b).x = if c then a.x else b.x`
  nat : Bool := false            -- `Nat` / `Int` as checked words
  own : List (Name × Name) := []  -- checked mode, a program with enums: nano's functions as Lean defs, and the theorems `low.f xs = nano's body` (`Enums`)

abbrev M := ReaderT Rd (StateRefT St MetaM)

structure Ctx where
  ents : List (Option FVarId) := []
  env : Expr := mkApp (mkConst ``List.nil [0]) vT
  /-- the def whose body this is: its name, the predecessor, the induction hypothesis, the counter's place among the arguments -/
  self : Option (Name × FVarId × Expr × Nat) := none

def Ctx.push (c : Ctx) (f : Option FVarId) (v : Expr) : Ctx :=
  { c with ents := f :: c.ents, env := mkApp3 (mkConst ``List.cons [0]) vT v c.env }

/-- `nat` mode: the first value of a recursion's counter -/
def fuel : Nat := 2 ^ 64 - 1
def eN : Expr := mkConst ``NatTrial.eN
def eI : Expr := mkConst ``NatTrial.eI
def decT : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def helperText : String := include_str "../nattrial/Helpers.nano"
def tableN (r : Rd) : Name := r.ns ++ `nano.table
def P (r : Rd) : Expr := mkApp (mkConst ``ExprSpec.progOf) (mkConst (tableN r))

def err {α : Type} (m : MessageData) : M α := throwError m!"nano_prove: {m}"
/-- outside `nat` mode this error makes `run` start again in `nat` mode -/
def natMark : String := "[needs Nat mode]"
def needNat {α : Type} (m : MessageData) : M α := do if (← read).nat then err m else err m!"{natMark} {m}"

/-- `Expr.headBeta` left redexes here (Lean 4.35) -/
partial def _root_.Lean.Expr.hbeta (e : Expr) : Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .lam .. => if e.isApp then (e.getAppFn.beta e.getAppArgs).hbeta else e
  | .mdata _ f => (mkAppN f e.getAppArgs).hbeta
  | _ => e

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
    | .const ``Nat _ =>
      if r.nat then return word eN
      return { x := tNat, enc := mkConst ``ExprSpec.V.n, dx := ofX (ExprSpec.lit .nt 0), dv := vn (mkRawNatLit 0), dp := fun env => ev "litN" #[P r, env, toExpr [0], mkNatLit 0, (T.app (.c "instOfNatNat") (.nat 0)).e] }
    | .const ``Int _ => if r.nat then return word eI else needNat m!"`Int`"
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
    addDecl (.defnDecl { name := en, levelParams := [], type := .forallE `a t vT .default, value := val, hints := .regular 1, safety := .safe })
    let env := t
    let d := tupP r env (comps.toList.map fun c => (c.x, c.dx, c.dv, c.dp env))
    let cs := comps
    let dp (env : Expr) := (tupP r env (cs.toList.map fun c => (c.x, c.dx, c.dv, c.dp env))).2.2.2
    return { x, enc := mkConst en, dx := d.2.1, dv := d.2.2.1, comps, fields, dp }
  bufI (r : Rd) : TyI :=
    let nl := mkApp (mkConst ``List.nil [0]) U
    { x := .c "Buf", enc := mkConst ``ExprSpec.V.b, dx := .c "bnew", dv := mkApp (mkConst ``ExprSpec.V.b) nl,
      dp := fun env => ev "prim" #[P r, env, mkStrLit "bnew", listE xT [], listE vT [], mkApp (mkConst ``ExprSpec.V.b) nl,
        mkApp2 (mkConst ``ExprSpec.EvL.nil) (P r) env, rfl' (mkApp (mkConst ``Option [0]) vT) (optV (mkApp (mkConst ``ExprSpec.V.b) nl))] }
  withFields {α : Type} [Inhabited α] (fs : Array Expr) (k : Array Expr → M α) : M α :=
    withLocalDeclsD (fs.map fun f => (`y, fun _ => pure f)) k

/-! ## the head form of a term -/
def binOps : List (Name × String) := [(``HAdd.hAdd, "add"), (``HSub.hSub, "sub"), (``HMul.hMul, "mul"), (``HDiv.hDiv, "div"), (``HMod.hMod, "mod"),
  (``HAnd.hAnd, "and"), (``HOr.hOr, "or"), (``HXor.hXor, "xor"), (``HShiftLeft.hShiftLeft, "shl"), (``HShiftRight.hShiftRight, "shr")]
/-- a list with elements occurs: then `putRules` make nano's `put`s and Lean's list the same -/
def consIn (e : Expr) : Bool := (e.find? (·.isAppOf ``List.cons)).isSome
def putRules : List String := ["Trial.put_nil", "Trial.put_cons", "Trial.lit8"]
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

/-- `Nat.add a b` and `a + b` are the same: left to the kernel on the program's own numbers, it may compute them -/
def natOpEq (h : Name × Name × Name) (raw : Name) (a b : Expr) : MetaM Expr := do
  let N ← inferType a
  let g ← withLocalDeclsD #[(`a, fun _ => pure N), (`b, fun _ => pure N)] fun xs => do
    let l := mkApp2 (mkConst raw) xs[0]! xs[1]!
    mkLambdaFVars xs (mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) N l (natOp h xs[0]! xs[1]!)) (rfl' N l))
  return mkApp2 g a b

/-- a conversion between words: (from, to) -/
def conv? (n : Name) : Option (Name × Name) := do
  let .str p s := n | none
  if !(isWord (.const p []) && s.startsWith "to") then none else
  let q := Name.mkSimple (s.drop 2).toString
  if isWord (.const q []) && p != ``Int64 && q != ``Int64 || n == ``Int64.toUInt64 || n == ``UInt64.toInt64 then some (p, q) else none

/-- a def of the program that stays a def: its parameters are data -/
def own (n : Name) : M Bool := do
  if (← get).aux.any (·.1 == n) then return true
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

def toName (r : Rd) (s : String) : Name :=
    match r.names.find? (·.2 == s) with
    | some (n, _) => n
    | none => (s.splitOn ".").foldl (fun n c => match c.toNat? with | some k => .num n k | none => .str n c) .anonymous
/-- nano's own term as a Lean term -/
def toE (r : Rd) : X → Expr
    | .bv i => .bvar i
    | .c n ls => .const (toName r n) (ls.map fun k => k.repeat .succ .zero)
    | .app f a => .app (toE r f) (toE r a)
    | .lam t b => .lam `a (toE r t) (toE r b) .default
    | .pi t b => .forallE `a (toE r t) (toE r b) .default
    | .lt nd t v b => .letE `a (toE r t) (toE r v) (toE r b) nd
    | .nat k => .lit (.natVal k)
/-! ## checked mode: structures in the program, pairs in nano's table
Nano's front end replaces a structure by its fields as nested pairs. `low.f := fun t .. => enc (f (dec t) ..)` is the user's `f` on pairs, and the proofs are
about `low.f`; `m` has no structure in its type, so the final theorem is about the user's `m`. How nano rewrote the bodies does not matter: `proveEq`
shows nano's own term equal to `low.f`. -/
def isUserStruct (ns : Name) (t : Expr) : MetaM (Option (Array Expr)) := do
  let .const S us := t.getAppFn | return none
  if !(ns.isPrefixOf ((privateToUserName? S).getD S)) || !isStructure (← getEnv) S then return none
  let .inductInfo I ← getConstInfo S | return none
  if I.isRec || I.numIndices != 0 then return none
  let ct ← instantiateForall ((← getConstInfo I.ctors[0]!).instantiateTypeLevelParams us) t.getAppArgs
  forallTelescope ct fun xs _ => do
    let ts ← xs.mapM inferType
    if ts.isEmpty || ts.any fun a => xs.any fun x => a.containsFVar x.fvarId! then return none
    return some ts

/-- the type with pairs for the program's structures -/
partial def lowT (ns : Name) (t : Expr) : MetaM Expr := do
  let t ← whnfR t
  if t.isAppOfArity ``Prod 2 then return mkApp2 (mkConst ``Prod [0, 0]) (← lowT ns t.appFn!.appArg!) (← lowT ns t.appArg!)
  match ← isUserStruct ns t with
  | none => return t
  | some ts =>
    let us ← ts.mapM (lowT ns)
    return us.pop.foldr (fun a b => mkApp2 (mkConst ``Prod [0, 0]) a b) us.back!

def pairE (a b : Expr) : MetaM Expr := do return mkApp4 (mkConst ``Prod.mk [0, 0]) (← inferType a) (← inferType b) a b
def fstE (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Prod.mk 4 then return e.appFn!.appArg!
  let t ← whnfR (← inferType e); return mkApp3 (mkConst ``Prod.fst [0, 0]) t.appFn!.appArg! t.appArg! e
def sndE (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Prod.mk 4 then return e.appArg!
  let t ← whnfR (← inferType e); return mkApp3 (mkConst ``Prod.snd [0, 0]) t.appFn!.appArg! t.appArg! e

/-- a value as pairs -/
partial def encL (ns : Name) (t e : Expr) : MetaM Expr := do
  let t ← whnfR t
  if (← lowT ns t) == t then return e
  if t.isAppOfArity ``Prod 2 then return ← pairE (← encL ns t.appFn!.appArg! (← fstE e)) (← encL ns t.appArg! (← sndE e))
  let some ts ← isUserStruct ns t | throwError "nano_prove: encL {t}"
  let S := t.getAppFn.constName!; let fs := getStructureFields (← getEnv) S
  let ps ← (Array.range ts.size).mapM fun i => do encL ns ts[i]! (mkApp (mkAppN (.const (S ++ fs[i]!) t.getAppFn.constLevels!) t.getAppArgs) e)
  ps.pop.foldrM pairE ps.back!

/-- pairs as a value of `t` -/
partial def decL (ns : Name) (t v : Expr) : MetaM Expr := do
  let t ← whnfR t
  if (← lowT ns t) == t then return v
  if t.isAppOfArity ``Prod 2 then return ← pairE (← decL ns t.appFn!.appArg! (← fstE v)) (← decL ns t.appArg! (← sndE v))
  let some ts ← isUserStruct ns t | throwError "nano_prove: decL {t}"
  let mut v := v; let mut as := #[]
  for i in [0:ts.size] do
    if i + 1 == ts.size then as := as.push (← decL ns ts[i]! v)
    else as := as.push (← decL ns ts[i]! (← fstE v)); v ← sndE v
  let .inductInfo I ← getConstInfo t.getAppFn.constName! | throwError "nano_prove: decL {t}"
  return mkAppN (.const I.ctors[0]! t.getAppFn.constLevels!) (t.getAppArgs ++ as)

/-- `low.f`, when a type of `f` has a structure: its name, and what is needed to unfold it -/
def lowDef (ns n : Name) (s : String) : MetaM Name := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun xs R => do
    let ts ← xs.mapM fun x => do lowT ns (← inferType x)
    let R' ← lowT ns R
    if R' == (← whnfR R) && (← (xs.zip ts).allM fun (x, t) => do return t == (← whnfR (← inferType x))) then return n
    if !ci.levelParams.isEmpty then throwError "nano_prove: `{n}` has universe parameters"
    withLocalDeclsD (ts.map fun t => (`t, fun _ => pure t)) fun ys => do
      let as ← (xs.zip ys).mapM fun (x, y) => do decL ns (← inferType x) y
      let v ← mkLambdaFVars ys (← encL ns R (mkAppN (mkConst n) as))
      let ln := ns ++ `nano.low ++ Name.mkSimple s
      addDecl (.defnDecl { name := ln, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe })
      return ln

/-- nano's names are ASCII: another letter is written as its code -/
def ascii (s : String) : String := String.join (s.toList.map fun c => if (c.isAlphanum && c.toNat < 128) || c == '_' || c == '\'' then c.toString else s!"u{c.toNat}")

def strOf (n : Name) : M String := do
  let r ← read
  if let some s := (← get).auxNames.lookup n then return s
  match r.names.lookup n with
  | some s => return s
  | none =>
    let s := (((privateToUserName? n).getD n).replacePrefix r.ns .anonymous).toString.replace "." "_" |> ascii
    return if badName s then badFix s else s
where
  /-- a def's name that nano refuses: a root name of Lean's library (`set`, `max`). nano's compiler refuses more than that, for speed (NameC, NameTab): `inst` + a
  capital letter, and names whose hash is that of a root name -/
  badName (s : String) : Bool :=
    let w := s.toList.map Char.toNat
    NameSpec.rootNames.contains w || w.take 4 == [105, 110, 115, 116] && (w[4]?.any fun c => 64 < c && c < 91) ||
      C.j9 (w.foldl (fun h c => h * 257 + UInt64.ofNat c) 0) == 1
  badFix (s : String) : String := if badName ("u_" ++ s) then "u__" ++ s else "u_" ++ s

/-- the user's names for a def's parameters, when they are in the patterns of its outermost `match` (the last arm that names all) -/
partial def argNames (body : Expr) : MetaM (List (FVarId × String)) := do
  let body := body.consumeMData
  if let .letE _ _ _ b _ := body then return ← argNames b
  let some m ← matchMatcherApp? body | return []
  let rec lams : Expr → List String | .lam n _ b _ => (if n.hasMacroScopes then "" else Names.clean n) :: lams b | .mdata _ b => lams b | _ => []
  let mut out := []
  for a in m.alts do
    let l := lams a
    if l.length == m.discrs.size then
      for (d, s) in m.discrs.toList.zip l do if d.isFVar && s != "" then out := (d.fvarId!, s) :: out
  return out

/-- Lean 4.35's helper for a `match` with a wildcard: parameters, motive, value, some arms, `else` -/
def isSparse (n : Name) : Bool := match n with | .str _ s => s.startsWith "_sparseCasesOn" | _ => false

/-- the literal `k` of the word type `t` -/
def litOf (t : Name) (k : Nat) : Expr :=
  let one (t : Name) := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst t) (mkRawNatLit k) (mkApp (mkConst (t ++ `instOfNat)) (mkRawNatLit k))
  if t == ``Int64 then mkApp (mkConst ``UInt64.toInt64) (one ``UInt64) else one t

/-- `'a'.val.toUInt64` and `'a'.toNat` are numbers in nano's text -/
def charLit (e : Expr) : Option Expr :=
  let code (c : Expr) : Option Nat := if c.isAppOfArity ``Char.ofNat 1 then c.appArg!.rawNatLit? <|> c.appArg!.nat? else none
  if e.isAppOfArity ``UInt32.toUInt64 1 && e.appArg!.isAppOfArity ``Char.val 1 then (code e.appArg!.appArg!).map (litOf ``UInt64)
  else if e.isAppOfArity ``Char.toNat 1 then (code e.appArg!).map (litOf ``Nat) else none

/-- a closed word (no variable in it) is its value: the kernel computes it -/
def closedWord (e : Expr) : M (Option Expr) := do
  if e.hasFVar || e.hasMVar then return none
  let t ← whnfR (← inferType e)
  let some n := t.constName? | return none
  if !isWord t then return none
  let w := if n == ``Int64 then mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``Int64.toUInt64) e) else mkApp (mkConst (n ++ `toNat)) e
  let .ok (.lit (.natVal k)) := Kernel.whnf (← getEnv) {} w | return none
  return some (litOf n k)

/-- outside `nat` mode: a closed `Nat` (`10 * 10`) is its value, which the kernel computes with its own numbers -/
def closedNat (e : Expr) : M (Option Expr) := do
  if e.hasFVar || e.hasMVar || !(← whnfR (← inferType e)).isConstOf ``Nat then return none
  let .ok (.lit (.natVal k)) := Kernel.whnf (← getEnv) {} e | return none
  return some (mkRawNatLit k)

def step (e e' h : Expr) : M Unit := modify fun s => { s with trace := s.trace.map (·.push (e, e', h)) }

/-- `K as = body as`, as an instance of a theorem about variables: left to the kernel, this comparison may unfold other constants instead of `K`
and then evaluate the program's tests -/
def unfoldEq (e : Expr) : M (Option (Expr × Expr)) := do
  let f := e.getAppFn; let as := e.getAppArgs
  let some (.defnInfo d) := (← getEnv).find? f.constName! | return none
  let val := d.value.instantiateLevelParams d.levelParams f.constLevels!
  let (ar, ty, prf) ← forallBoundedTelescope (← inferType f) (some as.size) fun xs _ => do
    let l := mkAppN f xs
    return (xs.size, ← mkForallFVars xs (← mkEq l (val.beta xs)), ← mkLambdaFVars xs (← mkEqRefl l))
  let key := mkApp f (mkRawNatLit ar)
  let n ← match (← get).unf[key]? with
    | some n => pure n
    | none => do
      let n := (← read).ns ++ `nano ++ Name.mkSimple s!"unfold_{(← get).auxN}"
      addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := prf })
      modify fun s => { s with unf := s.unf.insert key n, auxN := s.auxN + 1 }
      pure n
  let mut h := mkAppN (mkConst n) (as.extract 0 ar)
  for a in as.extract ar as.size do h ← mkCongrFun h a
  return some (val.beta as, h)

def unfoldStep (e : Expr) : M Unit := do
  if (← get).trace.isNone then return
  if let some (e', h) ← unfoldEq e then step e e' h

/-- a `match` on literals, `e = K M s arms`, as a chain of `if`s, and the proof: an instance of a theorem in which `s` is a variable. For `s = a * 2^63` itself the
kernel must not compare two forms of the `match`: it would test whether `a * 2^63` is the literal, and count to 2^63 (`Eq.ndrec_symm`, axiom K).
`left`: the literal stands left in a test, as in nano's own terms -/
def litStep (e : Expr) (left : Bool) : M (Option (Expr × Expr × Name)) := do
  let f := e.getAppFn; let as := e.getAppArgs
  let some n := f.constName? | return none
  let some mi ← getMatcherInfo? n | return none
  let some (.defnInfo d) := (← getEnv).find? n | return none
  if !(d.value.getUsedConstants.contains ``Eq.ndrec_symm) || as.size < mi.arity then return none
  let mo := mi.getMotivePos
  let some R ← lambdaTelescope as[mo]! fun ys b => do
    let b ← instantiateMVars b
    return if b.hasFVar || ys.isEmpty then none else some b | return none
  let ps := as.extract 0 mo
  if ps.any (·.hasFVar) then return none
  let M ← lambdaTelescope as[mo]! fun ys _ => mkLambdaFVars ys R
  let g := mkApp (mkAppN f ps) M
  let key := mkApp g (toExpr left)
  let thm ← match (← get).unf[key]? with
    | some t => pure t
    | none => do
      let rule := if left then ``Trial.lit_if else ``Trial.lit_if'
      let simps ← ({} : SimpTheorems).addConst rule (post := false)
      let ctx ← Simp.mkContext { zeta := false, ground := false } (simpTheorems := #[simps]) (congrTheorems := {})
      let r ← forallBoundedTelescope (← inferType g) (some (mi.arity - mo - 1)) fun xs _ => do
        let l := mkAppN g xs
        let b ← Core.betaReduce ((d.value.instantiateLevelParams d.levelParams f.constLevels!).beta (ps ++ #[M] ++ xs))
        let (q, _) ← simp b ctx
        let some h := q.proof? | return none
        if (q.expr.find? (·.isConstOf ``Eq.ndrec_symm)).isSome then return none
        return some (← mkForallFVars xs (← mkEq l q.expr), ← mkLambdaFVars xs h)
      let some (ty, prf) := r | return none
      let t := (← read).ns ++ `nano ++ Name.mkSimple s!"match_{(← get).auxN}"
      addDecl (.thmDecl { name := t, levelParams := [], type := ty, value := ← instantiateMVars prf })
      modify fun s => { s with unf := s.unf.insert key t, auxN := s.auxN + 1 }
      pure t
  let mut h := mkAppN (mkConst thm) (as.extract (mo + 1) mi.arity)
  let some (_, _, e1) := (← instantiateForall (← getConstInfo thm).type (as.extract (mo + 1) mi.arity)).eq? | return none
  let mut e1 := e1
  for a in as.extract mi.arity as.size do h ← mkCongrFun h a; e1 := mkApp e1 a
  return some (e1, h, thm)

/-- a type with a list in it -/
def hasList : X → Bool | .app f a => hasList f || hasList a | .c n _ => n == "List" | _ => false

mutual
/-- `hn`, with the proof of `e = hn e` when constants were unfolded (else the two are equal by β and `let`) -/
partial def hnT (e : Expr) : M (Expr × Option Expr) := do
  let old := (← get).trace
  modify fun s => { s with trace := some #[] }
  let e' ← hn e
  let tr := ((← get).trace).getD #[]
  modify fun s => { s with trace := old }
  if tr.isEmpty then return (e', none)
  let R ← inferType e
  let u ← getLevel R
  let mut h := tr[0]!.2.2; let mut e2 := tr[0]!.2.1
  for (_, b, p) in tr.toList.drop 1 do
    h := mkApp6 (mkConst ``Eq.trans [u]) R e e2 b h p; e2 := b
  return (e', some h)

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
    let isNat := (← read).nat
    if n == ``OfNat.ofNat && as.size == 3 && ((← word 0) || (← nat 0)) then return e
    if (binOps.any (·.1 == n)) && as.size == 6 then
      if ← word 0 then return e
      if ← nat 0 then
        if isNat then return e
        -- nano's own text: its `+ - * / %` on `Nat` are in the table, and `Ev.binN` gives Lean's exact value (the theorem has `UsesNat src = true → NoBig src input`)
        if !(← read).gen && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].contains n && (← whnfR as[0]!).isConstOf ``Nat then return e
        if let some k ← closedNat e then return k
        needNat m!"`Nat` arithmetic: {e}"
    if (n == ``Neg.neg || n == ``Complement.complement) && as.size == 3 then if (← word 0) || (isNat && (← nat 0)) then return e
    if n == ``BEq.beq && as.size == 4 then if (← word 0) || (← nat 0) then return e
    if n == ``ite || n == ``dite || n == ``Decidable.decide || prims.contains n || (conv? n).isSome then return e
    if n == ``ForIn.forIn && as.size ≥ 3 then
      let id := (← whnfR as[0]!).isConstOf ``Id
      if id && (← whnfR as[1]!).isConstOf ``Std.Legacy.Range then return e
      if id && (← whnfR as[1]!).isAppOf ``List then err m!"`for b in list` is not supported (write `for i in [0:len' x]` and `rd x i.toUInt64`): {e}"
      err m!"this `for` / `while` loop is not supported (only `for i in [a:b]` in `Id`; else write a loop on a `Nat` fuel): {e}"
    if n == ``Bind.bind && as.size == 6 then if (← whnfR (as.getD 0 default)).isConstOf ``Id then
      let (y, b) := match as[5]!.consumeMData with | .lam y _ b _ => (y, b) | f => (`r, .app (f.liftLooseBVars 0 1) (.bvar 0))
      let e' := Expr.letE y as[2]! as[4]! b true
      step e e' (mkAppN (mkConst ``Trial.id_bind) #[as[2]!, as[3]!, as[4]!, as[5]!])
      return e'
    if n == ``List.length && isNat then return e
    if n == ``List.length && as.size == 2 then if (← whnfR (as.getD 0 default)).isConstOf ``UInt8 then
      let e' := mkApp (mkConst `len') as[1]!
      step e e' (mkApp (mkConst ``Trial.length_len') as[1]!)
      return e'
    if n == ``Int64.abs then return e
    if n matches .str _ "ctorIdx" then return e
    if isNat then
      if n == ``HPow.hPow && (← nat 0) then return e
      if natConv.contains n || n == ``Int.toNat || n == ``Int.natAbs || n == ``Nat.cast && (← nat 0) then return e
      if let some h := natRaw.lookup n then if as.size == 2 then
        let e' := natOp h as[0]! as[1]!
        step e e' (← natOpEq h n as[0]! as[1]!)
        return ← hn e'
    else if n == ``Nat.toUInt64 || n == ``UInt64.ofNat || n == ``UInt64.toNat || n.getPrefix == ``Nat && n != ``Nat.zero && (← getConstInfo n).isDefinition && !isCasesOnRecursor (← getEnv) n then
      if let some k ← closedWord e then return k
      needNat m!"computing with `Nat`: {e}"
    if n == ``Eq.ndrec_symm && as.size ≥ 5 then return e
    let env ← getEnv
    match env.find? n with
    | some (.ctorInfo ci) =>
      if isWord (.const ci.induct []) then if let some k ← closedWord e then return k
      return e
    | some (.recInfo _) => return e
    | _ => pure ()
    if isCasesOnRecursor env n || isSparse n then return e
    if (n.getPrefix == ``List || n.getPrefix == ``Array) && !(← isMatcher n) then err m!"`{n}` is not supported (nano reads the input by index, `rd x i`, and writes with `put`): {e}"
    let t := (← get).trace
    modify fun s => { s with trace := none }
    let sp ← special n f.constLevels! as
    modify fun s => { s with trace := t }
    if let some e' := sp then return e'
    if ← own n then return e
    if let some (e', h, _) ← litStep e false then
      if (← get).trace.isNone then return e
      step e e' h; return ← hn e'
    match ← delta? e with
    | some e' => unfoldStep e; hn e'
    | none =>
      if let some t := (env.find? n).map (·.type) then if t.getForallBody.isAppOf ``Int || n.getPrefix == ``Int then needNat m!"`Int`: {e}"
      err m!"no rule for `{n}`: {e}"
  | _ => err m!"no rule (1: {e.getAppFn.ctorName}) for {e}"

/-- a recursive def whose fuel is not its first parameter, or with parameters that are no data (functions, types, instances): nano's loop has the
fuel first and data only. The call `L .. n ..` becomes `aux n ys ..`, where `aux := fun n ys .. => L .. n ..` is a new def (`ys`: the variables in
the arguments that are no data), and `aux = body` is `L`'s own equation with `aux` for `L`. The new term unfolds to the old one -/
partial def special (n : Name) (us : List Level) (as : Array Expr) : M (Option Expr) := do
  let r ← read
  if !r.gen then return none
  let lib := n == ``Trial.rangeLoop || n == ``Trial.rangeFold
  unless lib || (r.ns.isPrefixOf ((privateToUserName? n).getD n) && !n.isInternal) do return none
  if (← get).aux.any (·.1 == n) || (← isMatcher n) then return none
  let some (.defnInfo d) := (← getEnv).find? n | return none
  let some q ← getUnfoldEqnFor? n (nonRec := false) | return none
  let L := Expr.const n us
  let (ar, D, j) ← forallTelescope (d.type.instantiateLevelParams d.levelParams us) fun xs _ => do
    let D ← (Array.range xs.size).filterM fun k => do
      let xt ← whnf (← inferType xs[k]!)
      return xt.isSort || xt.isForall || (← isProp xt) || (← isClass? xt).isSome
    let some (_, _, rhs) := (← inferType (mkAppN (.const q us) xs)).eq? | err m!"eq_def of {n}"
    let b ← hn rhs
    let mj := if b.isAppOf ``Nat.casesOn then b.getAppArgs[1]? else if b.isAppOf ``Nat.rec then b.getAppArgs[3]? else none
    return (xs.size, D, mj.bind xs.idxOf?)
  if D.isEmpty && (r.nat || j.isNone || j == some 0) then return none
  -- in `nat` mode any parameter that is data will do as the first one
  let j := if r.nat then (List.range ar).find? (!D.contains ·) else j
  let some j := j | needNat m!"`{n}`: a recursive function with a function argument (or a type or instance) that is not a loop on a `Nat`"
  if as.size < ar then err m!"`{n}` without all its arguments: {mkAppN L as}"
  let ys := (D.foldl (fun s k => collectFVars s as[k]!) {}).fvarIds.map Expr.fvar
  -- the parameters: the fuel, `ys`, the other data
  let rec go (k : Nat) (all : Array Expr) (others : Array Expr) (nv : Expr) (k' : Array Expr → Array Expr → Expr → M Expr) : M Expr := do
    if k == ar then return ← k' all others nv
    if D.contains k then return ← go (k + 1) (all.push as[k]!) others nv k'
    let .forallE x t _ _ ← whnf (← inferType (mkAppN L all)) | err m!"{n}"
    withLocalDeclD x t fun y => if k == j then go (k + 1) (all.push y) others y k' else go (k + 1) (all.push y) (others.push y) nv k'
  let val ← go 0 #[] #[] default fun all others nv => mkLambdaFVars (#[nv] ++ ys ++ others) (mkAppN L all)
  let args := #[as[j]!] ++ ys ++ ((Array.range ar).filter fun k => k != j && !D.contains k).map (as[·]!)
  let rest := as.extract ar as.size
  if let some a := (← get).auxKey[val]? then return some (mkAppN (mkConst a) (args ++ rest))
  let s0 ← if lib then pure "loop" else strOf n
  let cnt := (← get).auxNames.countP fun (_, s) => s == s0 || s.startsWith (s0 ++ "_")
  let s := if D.isEmpty then s0 else s!"{s0}_{cnt + 1}"
  let a := r.ns ++ `nano ++ Name.mkSimple s!"loop_{s}_{(← get).auxN}"
  addDecl (.defnDecl { name := a, levelParams := [], type := ← inferType val, value := val, hints := ReducibilityHints.abbrev, safety := .safe })
  -- the equation
  let mk (thm : Bool) : M Expr := go 0 #[] #[] default fun all others nv => do
    let pf := mkAppN (.const q us) all
    let some (_, _, rhs) := (← inferType pf).eq? | err m!"eq_def of {n}"
    let rhs ← Core.betaReduce (← instantiateMVars rhs)
    let rhs ← Core.transform rhs (post := fun e => do
      if e.isAppOf n && e.getAppNumArgs ≥ ar then
        let bs := e.getAppArgs
        if D.all fun k => bs[k]! == all[k]! then
          return .done (mkAppN (mkConst a) (#[bs[j]!] ++ ys ++ ((Array.range ar).filter fun k => k != j && !D.contains k).map (bs[·]!) ++ bs.extract ar bs.size))
      return .done e)
    if rhs.find? (·.isConstOf n) |>.isSome then err m!"`{n}`: a recursive call with another function argument"
    let xs := #[nv] ++ ys ++ others
    if thm then mkForallFVars xs (← mkEq (mkAppN (mkConst a) xs) rhs) else mkLambdaFVars xs rhs
  let body ← mk false
  let prf ← go 0 #[] #[] default fun all others nv => mkLambdaFVars (#[nv] ++ ys ++ others) (mkAppN (.const q us) all)
  let eqN := a.appendAfter "_eq"
  addDecl (.thmDecl { name := eqN, levelParams := [], type := ← mk true, value := prf })
  modify fun st => { st with auxN := st.auxN + 1, aux := (a, body, eqN) :: st.aux, auxKey := st.auxKey.insert val a, auxNames := (a, s) :: st.auxNames }
  return some (mkAppN (mkConst a) (args ++ rest))
end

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
  if (← read).nat then
    if let some i := intConv.lookup n then return #[as[i]!]
    if natConv.contains n || n == ``Nat.succ then return #[as[0]!]
  if (conv? n).isSome then return #[as[0]!]
  if n == ``Int64.abs then return #[as[0]!]
  if prims.contains n || (← own n) then return as
  return #[]

/-- an operand that must be a variable for other reasons than its form -/
def mustBind (n : Name) (as : Array Expr) (a : Expr) : M Bool := do
  -- nano's reader refuses a literal to the left of an operand with a shift (NumSpec, M12)
  let has (p : Name → Bool) (e : Expr) := (e.find? fun s => s.isConst && p s.constName!).isSome
  let shift := binOps.any (·.1 == n) && a == as.getD 5 default && !a.isFVar && has (fun k => k == ``HShiftLeft.hShiftLeft || k == ``HShiftRight.hShiftRight) a &&
    has (fun k => k == ``OfNat.ofNat || (conv? k).isSome || narrowTs.any (·.1 == k)) (as.getD 4 default)
  -- signed `/`, `%`, `abs` use each operand several times
  let many := (n == ``Int64.abs || ((n == ``HDiv.hDiv || n == ``HMod.hMod) && (← whnfR (as.getD 0 default)).isConstOf ``Int64)) && !a.isFVar && !a.isAppOf ``OfNat.ofNat
  return shift || many

/-- needs a `let` when it is an operand: an `if`, `let` or `match`, or an operation on one -/
partial def complex (e : Expr) : M Bool := do
  let e ← hn e
  match e with
  | .letE .. | .proj .. => return true
  | _ =>
    let some n := e.getAppFn.constName? | return false
    let env ← getEnv
    if n == ``ite || n == ``dite || n == ``Decidable.decide || n == ``BEq.beq || n == ``ForIn.forIn || isCasesOnRecursor env n || (env.find? n matches some (.recInfo _)) || isSparse n then return true
    let as := e.getAppArgs
    if ((binOps.any (·.1 == n) && as.size == 6) || n == ``Int64.abs) && (← (← operandsOf n as).anyM (mustBind n as)) then return (← read).gen
    -- signed `/`, `%`, `abs` become an `if`
    if n == ``Int64.abs || ((n == ``HDiv.hDiv || n == ``HMod.hMod) && as.size == 6 && (← whnfR (as.getD 0 default)).isConstOf ``Int64) then return true
    (← operandsOf n as).anyM complex

def lem (r : Rd) (c : Ctx) (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) (#[P r, c.env] ++ as)
def convTo (r : Rd) (c : Ctx) (x v v' pf h : Expr) : Expr := lem r c ``Trial.conv #[x, v, v', pf, h]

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
  let (e, h) ← hnT e0
  let some h := h | trH c pl e0 e
  let (x, p) ← trH c pl e e
  let R ← inferType e0
  let en := (← ty R).enc
  let hs := mkApp6 (mkConst ``congrArg [1, 1]) R vT e e0 en (mkApp4 (mkConst ``Eq.symm [1]) R e0 e h)
  return (x, convTo (← read) c x.e (mkApp en e) (mkApp en e0) p hs)

/-- a term in head form `e` (`e0`: the same before β) -/
partial def trH (c : Ctx) (pl : Bool) (e0 e : Expr) : M (T × Expr) := do
  let r ← read
  match e with
  | .fvar f =>
    let some i := c.ents.idxOf? (some f) | needNat m!"the variable {e} is not available here (the fuel of a loop?)"
    return (.bv i, bvP r c.env i (← encOf e))
  | .letE n t v b nd =>
    if (← whnf t).isForall then return ← tr c pl (b.instantiate1 v)
    let ti ← ty t
    if r.lvl ≥ 3 && hasList ti.x.x then if let some e' ← float c n t v b nd then return ← tr c pl e'
    let (xv, pv) ← typed c ti (enc ti v) (← tr c r.gen v)
    let (xb, pb) ← withLocalDeclD n t fun y => do
      let cy := c.push (some y.fvarId!) (enc ti y)
      let (xb, pb) ← tr cy pl (b.instantiate1 y)
      -- the statement is fixed here, where `y` is a variable: compared after `v` is put in, it could make the kernel evaluate `v`
      let st := mkApp4 (mkConst ``ExprSpec.Ev) (P r) cy.env xb.e (← encOf (b.instantiate1 y))
      return (xb, ← mkLambdaFVars #[y] (mkApp2 (mkConst ``id [0]) st pb))
    let nd := nd || r.gen
    return (.lt nd ti.x xv xb (Names.clean n), ev "lt" #[P r, c.env, toExpr nd, ti.x.e, xv.e, xb.e, enc ti v, ← encOf (b.instantiate1 v), pv, mkApp pb v])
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
  if r.nat then if let some a ← trNat c pl R e n as then return a
  -- Lean has `UInt64 % Nat`, and takes it if the second operand has only plain numbers and a shift in it
  if (binOps.lookup n).isSome && as.size == 6 then if (← whnfR as[1]!).isConstOf ``Nat && !(← whnfR as[0]!).isConstOf ``Nat then
    err m!"the second operand is a `Nat` here, and nano has no such operator; write the type of a number in it, e.g. `(3 : UInt64)`: {e}"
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
      if !r.nat then
        let some op := [1, 2, 3, 9, 10].find? (ExprSpec.binName · == n.toString) | err m!"`{n}` on `Nat`"
        match ExprSpec.binN op (.nat 0) (.nat 0) with
        | .app (.app (.app (.app (.app (.app (.c s ls) t1) t2) t3) i) _) _ =>
          let hs := [t1, t2, t3, i].map ofX
          return (.apps (.c s ls) (hs ++ [xa, xb]), ev "binN" (#[P r, c.env, mkStrLit s, toExpr ls] ++ (hs.map (·.e)).toArray ++ #[xa.e, xb.e, as[4]!, as[5]!, e,
            rfl' (mkApp (mkConst ``Option [0]) (mkConst ``Nat)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) e), pa, pb]))
        | _ => err m!"operator table"
      return ← natBin c op (xa, pa) (xb, pb) as[4]! as[5]!
    if t.isConstOf ``UInt64 then
      -- a closed operation is its value (nano's reader refuses an operation on two literals; the kernel computes it again)
      if r.gen && !e.hasFVar && !(← usesOwn e) then
        if let .ok (.lit (.natVal k)) := Kernel.whnf (← getEnv) {} (mkApp (mkConst ``UInt64.toNat) e) then
          let (x, p) ← lit c pl k
          return (x, convTo r c x.e (vw (u64 k)) (vw e) p (mkApp3 (mkConst ``Trial.closed) e (mkRawNatLit k) (rfl' (mkConst ``Nat) (mkRawNatLit k))))
      let row := match op with | "add" => 1 | "sub" => 2 | "mul" => 3 | "and" => 4 | "or" => 5 | "shl" => 6 | "shr" => 7 | "xor" => 8 | "div" => 9 | _ => 10
      let (xa, pa) ← tr c false (if r.lvl ≥ 2 && (op == "shl" || op == "shr") && !as[4]!.isAppOf ``Trial.lit64 then mkApp (mkConst ``Trial.lit64) as[4]! else as[4]!)
      let (xa, pa) ← typed c (← ty U) (vw as[4]!) (xa, pa)
      let (xb, pb) ← typed c (← ty U) (vw as[5]!) (← tr c false as[5]!)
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
  if r.nat && natConv.contains n then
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
    let (x, p) ← typed c (← ty U) (mkApp eN as[0]!) (x, p)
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
  if n == ``Int64.abs then return ← word c pl ``Trial.nw.Int64.abs #[as[0]!] e (mkConst ``Int64)
  if n == ``ForIn.forIn then
    let (h, e') ← forRange e as
    return ← via c pl e h e'
  match (← getEnv).find? n with
  | some (.ctorInfo ci) =>
    if r.nat && n == ``Nat.succ then
      let one := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit 1) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 1))
      return ← natBin c "succ" (← tr c false as[0]!) (← natLit c false 1) as[0]! one
    let t ← whnfTy R
    let i ← ty R
    if n == ``List.nil then
      if i.x.x == .c "Buf" [] then return (i.dx, i.dp c.env)
      return (i.dx, i.dp c.env)
    if n == ``List.cons && as[0]!.isConstOf ``UInt8 then
      let rec els : Expr → Option (List Expr) | e => match e.consumeMData with
        | .app (.app (.app (.const ``List.cons _) _) a) l => (els l).map (a :: ·) | .app (.const ``List.nil _) _ => some [] | _ => none
      let some l := els e | err m!"`b :: list` is not supported (build the output with `put`): {e}"
      let e' := l.foldl (fun s a => mkApp2 (mkConst `put) s (mkApp (mkConst ``UInt8.toUInt64) a)) (mkApp (mkConst ``List.nil [0]) (mkConst ``UInt8))
      return ← via c pl e (mkApp (mkConst ``Trial.list_lit) e) e'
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
      return (ys.size, ts.findIdx? fun t => t.isForall && t.getForallBody.isSort)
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
    if let some (f, k, ih, ix) := c.self then
      if f == n && r.nat then
        let some i := c.ents.idxOf? (some k) | err m!"the counter of `{n}`"
        let F := T.bv i
        let vk := vn (.fvar k)
        let hs := mkAppN (mkConst ``ExprSpec.EvL.cons) #[P r, c.env, F.e, listE xT (xs.map (·.e)), vk, listE vT vs.toList, bvP r c.env i vk, hs]
        return (T.apps (.c (← strOf n)) (F :: xs), mkAppN ih (#[c.env, listE xT ((F :: xs).map (·.e))] ++ as ++ #[hs]))
      if f == n then
        if (← hn as[ix]!) != .fvar k then needNat m!"the recursive call does not have the predecessor as its fuel: {e}"
        return (x, mkAppN ih (#[c.env, listE xT (xs.map (·.e))] ++ as.eraseIdxIfInBounds ix ++ #[hs]))
    need n
    let en ← evName n
    unless (← get).outs.any fun d => d.decls.any (·.1 == en) do err m!"`{n}`: mutual recursion is not supported"
    if (← get).recs.contains n then
      let F := ofX (ExprSpec.lit .nt fuel)
      let pF := ev "litN" #[P r, c.env, toExpr [0], mkRawNatLit fuel, (T.app (.c "instOfNatNat") (.nat fuel)).e]
      let hs := mkAppN (mkConst ``ExprSpec.EvL.cons) #[P r, c.env, F.e, listE xT (xs.map (·.e)), vn (mkRawNatLit fuel), listE vT vs.toList, pF, hs]
      return (T.apps (.c (← strOf n)) (F :: xs), mkAppN (mkConst (← evName n)) (#[mkRawNatLit fuel, c.env, listE xT ((F :: xs).map (·.e))] ++ as ++ #[hs]))
    return (x, mkAppN (mkConst (← evName n)) (#[c.env, listE xT (xs.map (·.e))] ++ as ++ #[hs]))
  let _ := us
  err m!"no rule (3: {e.getAppFn.ctorName}) for {e}"

/-- `for i in [a:k]` in `Id`: the loop def it is equal to, and the proof -/
partial def forRange (e : Expr) (as : Array Expr) : M (Expr × Expr) := do
  let (rg, s, f) := (as[as.size - 3]!, as[as.size - 2]!, as[as.size - 1]!)
  let rs := (← whnf rg).getAppArgs      -- start, stop, step, step > 0
  let some a ← lits rs[0]! | err m!"`for i in [a:b]`: `a` must be a literal: {e}"
  unless (← lits rs[2]!) == some 1 do err m!"`for i in [a:b:c]`: only step 1 is supported: {e}"
  let k ← if a == 0 then pure rs[1]! else match ← lits rs[1]! with
    | some b => pure (mkRawNatLit (b - a)) | none => err m!"`for i in [a:b]`: `a` must be 0, or both literals: {e}"
  let σ ← inferType s
  -- the round as a function of the index word; `y`: every path ends in `yield`
  let rec yields : Expr → Option Expr
    | .letE n t v b nd => (yields b).map fun b => .letE n t v b nd
    | .mdata _ b => yields b
    | e => if e.isAppOf ``Pure.pure then
        let x := e.appArg!.consumeMData
        if x.isAppOf ``ForInStep.yield then some x.appArg! else none
      else none
  let mkG (fold : Bool) : M (Option Expr) := withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `i U fun w => withLocalDeclD `s σ fun y => do
    let b ← Core.betaReduce (f.beta #[i, y])
    let some b := if fold then yields b else some b | return none
    let b := b.replace fun x => if (x.isAppOfArity ``Nat.toUInt64 1 || x.isAppOfArity ``UInt64.ofNat 1) && x.appArg! == i then some w else none
    if b.containsFVar i.fvarId! then err m!"`for i in ..`: the index can only be used as `i.toUInt64`: {f}"
    return some (← mkLambdaFVars #[w, y] b)
  let (g, fold) ← match ← mkG true with
    | some g => pure (g, true)
    | none => pure ((← mkG false).get!, false)
  let h ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `s σ fun y => do mkLambdaFVars #[i, y] (← mkEqRefl (f.beta #[i, y]))
  let one ← mkEqRefl (mkNatLit 1)
  let hn ← mkEqRefl k
  let us := ([] : List Level)
  let pf := mkAppN (mkConst (if fold then ``Trial.range_fold else ``Trial.range_loop) us) #[σ, rg, f, g, h, k, one, hn, s]
  let e' := mkAppN (mkConst (if fold then ``Trial.rangeFold else ``Trial.rangeLoop) us) #[σ, g, k, litOf ``UInt64 a, s]
  return (pf, e')

partial def lit (c : Ctx) (pl : Bool) (k : Nat) (call : Bool := false) : M (T × Expr) := do
  let r ← read
  if call || pl && r.lvl ≥ 1 || r.lvl ≥ 2 then
    return ← withReader (fun r => { r with lvl := 0 }) <| tr c false (mkApp (mkConst ``Trial.lit64) (mkApp3 (mkConst ``OfNat.ofNat [0]) U (mkRawNatLit k) (mkApp (mkConst ``UInt64.instOfNat) (mkRawNatLit k))))
  return litT r c.env k pl

/-- a term of type `t` with value `v` where the text does not show its type (a `let`'s value, an operand): at level 3, nano's number rule (NUM_RULE.md, 5) wants blocks there
in a call. The function is the identity, `nano_lit a = a`. Around a `let` it is `nano_idN a = let b := a; b`: nano's own `@` has the body `a`, and nano refuses such a def around a number that waits
as the value of a `let` (NumSpec, `openN`). Not for types with a list in them (nano takes a list parameter as the program's input) -/
partial def typed (c : Ctx) (t : TyI) (v : Expr) (xp : T × Expr) : M (T × Expr) := do
  let r ← read
  let rec head : X → String | .app f _ => head f | .c n _ => n | .lt .. => "let" | _ => ""
  let h := head xp.1.x
  if r.lvl < 3 || !["let", "ite", "Prod.casesOn", "Prod.mk"].contains h || hasList t.x.x then return xp
  let short := t.x.x == U' && h != "let"
  let n ← if short then need ``Trial.lit64; pure "nano_lit" else match (← get).ids.lookup t.x.x with
    | some n => pure n
    | none =>
      let n := s!"nano_id{(← get).ids.length}"
      modify fun s => { s with ids := (t.x.x, n) :: s.ids, outs := s.outs.push { name := n, ty := .pi t.x t.x, val := .lam t.x (.lt true t.x (.bv 0) (.bv 0) "b") "a", decls := [] } }
      pure n
  let X := mkConst (r.ns ++ `nano ++ Name.mkSimple s!"X_{n}")
  return (.apps (.c n) [xp.1], lem r c (if short then ``Trial.ev_typed else ``Trial.ev_typedL) #[mkStrLit n, t.x.e, xp.1.e, v, X, rfl' (mkApp (mkConst ``Option [0]) xT) (mkApp2 (mkConst ``Option.some [0]) xT X),
    rfl' xT X, xp.2])

/-- `typed` for a `let` with a list in its type: `let b := (let c := E; F); G` is translated as `let c := E; let b := F; G` (the same value by definition).
`F` may still be to come: `put o (if ..)` gets such a `let` from `hoist` -/
partial def float (c : Ctx) (n : Name) (t v b : Expr) (nd : Bool) : M (Option Expr) := do
  let v := v.consumeMData
  let v ← if v.isLet then pure v else
    let .const f _ := v.getAppFn | return none
    let some v ← hoist c f v.getAppArgs | return none
    pure v
  let .letE m s a w md := v | return none
  return some (.letE m s a (.letE n t w (b.liftLooseBVars 1 1) nd) md)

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
  if !r.nat then needNat m!"`Int`: {e}"
  if v < -(2 ^ 63) || v ≥ 2 ^ 63 then err m!"the number {v} does not fit in 64 bits (MUST_FIX_NAT_64BIT.md)"
  let k := (v % 2 ^ 64).toNat
  let (x, p) ← lit c pl k
  return (x, convTo r c x.e (vw (u64 k)) (mkApp eI e) p (mkApp3 (mkConst ``NatTrial.eI_w) (u64 k) e (rfl' (mkConst ``Int) e)))

/-- a literal of type `Nat` -/
partial def natLit (c : Ctx) (pl : Bool) (k : Nat) : M (T × Expr) := do
  let r ← read
  if !r.nat then return (ofX (ExprSpec.lit .nt k), ev "litN" #[P r, c.env, toExpr [0], mkNatLit k, (T.app (.c "instOfNatNat") (.nat k)).e])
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
    let xa ← typed c (← ty U) (mkApp eN a) xa; let xb ← typed c (← ty U) (mkApp eN b) xb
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

/-- `nat` mode: the terms on `Nat` / `Int` that come before the operands are bound -/
partial def trNat (c : Ctx) (pl : Bool) (R e : Expr) (n : Name) (as : Array Expr) : M (Option (T × Expr)) := do
  let r ← read
  if n == `len' then
    let (xa, pa) ← tr c false as[0]!
    return some ((.apps (.c "len") [xa], lem r c ``NatTrial.lenN #[xa.e, as[0]!, pa]))
  if n == ``List.length then
    unless (← whnfR as[0]!).isConstOf ``UInt8 do err m!"the length of this list is not supported (for a `Buf` write `(bsize b).toNat`): {e}"
    let (xa, pa) ← tr c false as[1]!
    return some ((.apps (.c "len") [xa], lem r c ``NatTrial.lenN #[xa.e, as[1]!, pa]))
  -- a closed `Nat` is its value
  if (← whnfR R).isConstOf ``Nat && !e.hasFVar && !(← usesOwn e) then
    if let .ok (.lit (.natVal k)) := Kernel.whnf (← getEnv) {} e then return some (← natLit c pl k)
  if (← whnfR R).isConstOf ``Int && !e.hasFVar && !(← usesOwn e) then if let some v ← intVal e then return some (← intLit c pl e v)
  if let some i := intConv.lookup n then
    let a := as[i]!
    let p ← tr c false a
    match n with
    | ``Int.toNat => return some (← libCall c "nano_itonat" ``NatTrial.toNatI eI #[a] [p])
    | ``Int.natAbs => return some (← libCall c "nano_iabs" ``NatTrial.natAbs eI #[a] [p])
    | _ => return some (← libCall c "nano_ipos" ``NatTrial.ofNatI eN #[a] [p])
  if n == ``Neg.neg && (← whnfR (as.getD 0 default)).isConstOf ``Int then
    useLib "int"
    let (x, p) ← tr c false as[2]!
    let (z, pz) ← lit c false 0
    return some ((.apps (.c "nano_isub") [z, x], lem r c ``NatTrial.ineg #[← intP, as[2]!, z.e, x.e, pz, p]))
  if n == ``HPow.hPow then err m!"`^` on numbers that are not literals is not supported (write a loop): {e}"
  return none

partial def lits (e : Expr) : M (Option Nat) := do
  match ← instantiateMVars e.consumeMData with
  | .lit (.natVal k) => return some k
  | e => return (← whnf e).rawNatLit?

partial def whnfTy (t : Expr) : M Expr := whnfR t
partial def enc (t : TyI) (e : Expr) : Expr := (mkApp t.enc e).hbeta
partial def encOf (e : Expr) : M Expr := do return enc (← ty (← inferType e)) e

partial def evL (r : Rd) (c : Ctx) : List ((T × Expr) × Expr) → Expr
  | [] => mkApp2 (mkConst ``ExprSpec.EvL.nil) (P r) c.env
  | ((x, p), v) :: l => mkAppN (mkConst ``ExprSpec.EvL.cons) #[P r, c.env, x.e, listE xT (l.map (·.1.1.e)), v, listE vT (l.map (·.2)), p, evL r c l]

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
    -- a loop's count stays where it is: nano has no `let` of a `Nat`
    if !(← read).nat && (← whnfR (← inferType a)).isConstOf ``Nat then continue
    if (← mustBind n as a) || (← complex a) then
      -- the replacement works on the whole term: bvars under binders are shifted by `abstract`
      let t ← inferType a
      let some e' ← (withLocalDeclD `h t fun y => do
        let mut e' := e.replace fun s => if s == a then some y else none
        -- the decision instance may have the operand in another form (`5 < 2` for `2 > 5`, a literal's other instance): then it is found again
        if let some (p, d) := if n == ``ite || n == ``dite then some (1, 2) else if n == ``Decidable.decide then some (0, 1) else none then
          let bs := e'.getAppArgs
          let D := mkApp (mkConst ``Decidable) bs[p]!
          unless (← isTypeCorrect bs[d]!) && (← isDefEq (← inferType bs[d]!) D) do
            e' := mkAppN e'.getAppFn (bs.set! d (← synthInstance D))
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
    if isWord t || t.isConstOf ``Nat || (r.nat && t.isConstOf ``Int) then return t.constName? else return none
  -- compare the words `wa`, `wb` (or Nats) with `==` or `<`
  let mk2 (t : Name) (eq : Bool) (a b : Expr) (hq : Expr → Expr) (neg : Bool) (ta tb : T × Expr) : M (Option Cond) := do
    let en (a : Expr) := if t == ``Int then mkApp eI a else if t == ``Nat then mkApp eN a else vw a
    let (ta, tb) ← if t == ``Nat && !r.nat then pure (ta, tb) else pure (← typed c (← ty U) (en a) ta, ← typed c (← ty U) (en b) tb)
    if t == ``Int then
      let (xa, pa) := ta
      let (xb, pb) := tb
      let f (x : T) : X := if eq then x.x else ExprSpec.binX 1 x.x NatTrial.lH
      let .app (.app (.app (.app (.app _ _) cx) dx) _) _ := ExprSpec.iteX .uw false (if eq then 1 else 2) (f xa) (f xb) (.nat 0) (.nat 0) | err m!"iteX"
      let q := mkApp2 (mkConst (if eq then ``NatTrial.eqBI else ``NatTrial.ltBI)) a b
      return some { c := ofX cx, d := ofX dx, q, hb := lem r c (if eq then ``NatTrial.eqI' else ``NatTrial.ltI') #[xa.e, xb.e, a, b, pa, pb], hq := hq q, neg }
    let isN := t == ``Nat
    let tT := if isN then mkConst ``Nat else U
    let ((xa, pa), (xb, pb)) := (ta, tb)
    let (cx, dx) := match ExprSpec.iteX .uw (isN && !r.nat) (if eq then 1 else 2) xa.x xb.x (.nat 0) (.nat 0) with
      | .app (.app (.app (.app (.app _ _) cx) dx) _) _ => (cx, dx) | _ => (.nat 0, .nat 0)
    let q := if eq then mkApp4 (mkConst ``BEq.beq [0]) tT (beqI isN) a b
      else mkApp2 (mkConst ``Decidable.decide) (mkApp4 (mkConst ``LT.lt [0]) tT (mkConst (if isN then ``instLTNat else ``instLTUInt64)) a b)
        (mkApp2 (mkConst (if isN then ``Nat.decLt else ``UInt64.decLt)) a b)
    let hb := match cx with
      | .app (.app (.app (.c "Eq" ls) B) (.app (.app (.app (.app (.c "BEq.beq" ls') T') I) _) _)) t' =>
        mkAppN (mkConst (if isN then (if r.nat then ``NatTrial.eqN else ``ExprSpec.EvB.eqN) else ``ExprSpec.EvB.eq))
          #[P r, c.env, toExpr ls, toExpr ls', (ofX B).e, (ofX T').e, (ofX I).e, xa.e, xb.e, (ofX t').e, a, b, pa, pb]
      | .app (.app (.app (.app (.c _ ls) T') I) _) _ =>
        mkAppN (mkConst (if isN then (if r.nat then ``NatTrial.ltN else ``ExprSpec.EvB.ltN) else ``ExprSpec.EvB.lt)) #[P r, c.env, toExpr ls, (ofX T').e, (ofX I).e, xa.e, xb.e, a, b, pa, pb]
      | _ => mkConst ``False
    return some { c := ofX cx, d := ofX dx, q, hb, hq := hq q, neg }
  let mk (t : Name) (eq : Bool) (a b : Expr) (hq : Expr → Expr) (neg : Bool) : M (Option Cond) := do
    mk2 t eq a b hq neg (← tr c r.gen a) (← tr c r.gen b)
  -- a value of an enum: its constructor number as a word (term, proof), and the proof that the number fits
  let enum (I : InductiveVal) (a : Expr) : M (Expr × (T × Expr) × Expr) := do
    let ix (y : Expr) := mkApp (mkConst (I.name ++ `ctorIdx)) y
    let en := (← ty (mkConst I.name)).enc
    let byCases (st : Expr → MetaM Expr) (pf : Expr → MetaM Expr) : MetaM Expr := do
      let mot ← withLocalDeclD `y (mkConst I.name) fun y => do mkLambdaFVars #[y] (← st y)
      let arms ← I.ctors.toArray.mapM fun k => pf (mkConst k)
      return mkAppN (mkConst (I.name ++ `casesOn) [0]) (#[mot, a] ++ arms)
    let (x, p) ← tr c r.gen a
    let v (y : Expr) := vw (mkApp (mkConst ``UInt64.ofNat) (ix y))
    let h ← byCases (fun y => mkEq (mkApp en y) (v y)) fun k => mkEqRefl (mkApp en k)
    let hb ← byCases (fun y => mkEq (mkApp2 (mkConst ``Nat.ble) (ix y) (mkRawNatLit (2 ^ 64 - 1))) (mkConst ``Bool.true)) fun _ => mkEqRefl (mkConst ``Bool.true)
    return (mkApp (mkConst ``UInt64.ofNat) (ix a), (x, convTo r c x.e (mkApp en a) (v a) p h), hb)
  let enum? (t : Expr) : M (Option InductiveVal) := do
    let some n := (← whnfR t).constName? | return none
    let some (.inductInfo I) := (← getEnv).find? n | return none
    if n == ``Bool || I.numParams != 0 || I.numIndices != 0 || I.ctors.isEmpty || !(← getEnv).contains (n ++ `ctorIdx) then return none
    for k in I.ctors do if (← getConstInfoCtor k).numFields != 0 then return none
    return some I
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
    if let some I ← enum? as[0]! then
      unless (← getEnv).contains (I.name ++ `ofNat_ctorIdx) do err m!"`=` on `{I.name}` without `deriving DecidableEq`: {p}"
      let (a, ta, ha) ← enum I as[1]!; let (b, tb, hb) ← enum I as[2]!
      return ← mk2 ``UInt64 true a b (fun _ => mkAppN (mkConst ``Trial.enum_eq) #[mkConst I.name, mkConst (I.name ++ `ctorIdx), mkConst (I.name ++ `ofNat),
        mkConst (I.name ++ `ofNat_ctorIdx), as[1]!, as[2]!, ha, hb]) false ta tb
    unless as[2]!.isConstOf ``Bool.true do return none
    let b := as[1]!.consumeMData
    let bs := b.getAppArgs
    if b.isAppOfArity ``BEq.beq 4 then
      let some t ← word? bs[0]! | return none
      if t == ``Nat then if let (.const (.str _ "ctorIdx") _, .const (.str _ "ctorIdx") _) := (bs[2]!.getAppFn, bs[3]!.getAppFn) then
        let some I ← enum? (← inferType bs[2]!.appArg!) | return none
        let (a, ta, ha) ← enum I bs[2]!.appArg!; let (b, tb, hb) ← enum I bs[3]!.appArg!
        return ← mk2 ``UInt64 true a b (fun _ => mkApp4 (mkConst ``Trial.enum_beq) bs[2]! bs[3]! ha hb) false ta tb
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
      return (x xa xb, lem r c ``Trial.ev_lit (#[ps[0]!, R, i.enc, ps[1]!, ps[2]!, d, a, b] ++ args xa xb pa pb))
    if k.neg then return (x xb xa, lem r c ``Trial.ev_ifn (#[R, i.enc, p, d, a, b] ++ args xb xa pb pa))
    return (x xa xb, lem r c ``Trial.ev_if (#[R, i.enc, p, d, a, b] ++ args xa xb pa pb))
  | none =>
    if lit.isSome then err m!"`match` on this literal is not supported: {e}"
    if !r.gen then err m!"this test is not nano's: {p}"
    let (q, h) ← boolOf p d
    let bT := mkConst ``Bool
    let e' := mkAppN (mkConst ``Bool.casesOn [1]) #[.lam `a bT R .default, q, b, a]
    via c pl e (mkAppN (mkConst ``Trial.ite_bool) #[R, p, d, q, a, b, h]) e'

/-- `I.rec` / `I.casesOn` of a type that is not recursive -/
partial def casesApp (c : Ctx) (pl : Bool) (e e0 R : Expr) (np nmo nmi ni : Nat) (cas : Bool) : M (T × Expr) := do
  let r ← read
  let as := e.getAppArgs
  let f := e.getAppFn
  let total := np + nmo + nmi + ni + 1
  if as.size < total || ni != 0 then err m!"no rule (4: {e.getAppFn.ctorName}) for {e}"
  if f.constName!.getPrefix == ``Nat && !r.nat then needNat m!"`match` on a `Nat` other than a loop's fuel: {e}"
  let (mi, minors) := if cas then (np + 1, as.extract (np + 2) (np + 2 + nmi)) else (np + 1 + nmi, as.extract (np + 1) (np + 1 + nmi))
  let x := as[mi]!
  if f.constName!.getPrefix == ``Int then needNat m!"`match` on the constructors of `Int` is not supported (use `if x < 0`, `x.toNat`, `x.natAbs`): {e}"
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
  let F := F0
  let S ← whnfTy (← inferType x)
  let iS ← ty (← inferType x)
  if S.isConstOf ``Int64 then err m!"`match` on an `Int64` literal is not supported (write `if a == 3 then ..`)"
  if iS.fields.isEmpty then err m!"`match` on a value of type {S} is not supported"
  let .const In us := (← whnf S).getAppFn | err m!"type {S}"
  let ps := (← whnf S).getAppArgs
  let I ← getConstInfoInduct In
  let iR ← ty R
  let (xx, px) ← typed c iS (enc iS x) (← tr c r.gen x)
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
        if extra.isSome || !r.nat then pure p else match ← (try stepEq e reduceMatch catch _ => pure none) with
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
  -- the names of the parts: the tag, and each field's name in its arm (or in its constructor)
  let mut nms : Array String := if tagged then #["tag"] else #[]
  for j in [0:iS.fields.size] do
    let rec lams : Expr → List Name | .lam n _ b _ => n :: lams b | _ => []
    let rec pis : Expr → List Name | .forallE n _ b _ => n :: pis b | _ => []
    let own := if extra.isNone && x.isFVar || extra.isNone then (minors[j]?.map lams).getD [] else []
    let ctor := (pis (← getConstInfo I.ctors[j]!).type).drop I.numParams
    for k in [0:iS.fields[j]!.size] do
      let a := own.getD k .anonymous
      nms := nms.push (if a.hasMacroScopes || Names.clean a == "" then Names.clean (ctor.getD k .anonymous) else Names.clean a)
  let nm (i : Nat) : String := nms.getD i ""
  let openX (i : Nat) (scrut inner : T) : T :=
    .apps (.c "Prod.casesOn" [1, 0, 0]) [ts[i]!, tyFrom (i + 1), .lam (tyFrom i) iR.x, scrut, .lam ts[i]! (.lam (tyFrom (i + 1)) inner (if i == n - 2 then nm (n - 1) else "rest")) (nm i)]
  let mut inner := body
  let mut inners := [body]   -- innermost first
  if n ≥ 2 then
    for i' in [0:n - 1] do
      let i := n - 2 - i'
      inner := openX i (if i == 0 then xx else .bv 0) inner
      inners := inner :: inners
  let X := if n == 1 then T.lt true ts[0]! xx body (nm 0) else inner
  let motive ← withLocalDeclD `y S fun y => do
    mkLambdaFVars #[y] (.forallE `h (mkApp4 (mkConst ``ExprSpec.Ev) (P r) c.env xx.e (enc iS y))
      (mkApp4 (mkConst ``ExprSpec.Ev) (P r) c.env X.e (mkApp iR.enc (F y))) .default)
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
          mkAppN (mkConst ``ExprSpec.EvB.eq) #[P r, cj.env, toExpr ls, toExpr ls', (ofX B).e, (ofX T').e, (ofX I).e, (T.bv tagIx).e, (tagLit i).e, (ofX t').e,
            u64 j, u64 i, bvP r cj.env tagIx (vw (u64 j)), (litT r cj.env i).2]
        | _ => mkConst ``False
      let ite (s : String) (i : Nat) (p : Expr) : Expr :=
        ev s #[P r, cj.env, toExpr [1], iR.x.e, cxs[i]!.e, dxs[i]!.e, res[i]!.1.e, chn[i + 1]!.e, val, evb i, p]
      let mut p := if j == k - 1 then pArm else ite "iteT" j pArm
      for i' in [0:j] do p := ite "iteF" (j - 1 - i') p
      let hT := mkApp4 (mkConst ``ExprSpec.Ev) (P r) c.env xx.e (enc iS (ctorE j ys))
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
  if isRec && r.nat then modify fun s => { s with recs := s.recs.insert n }
  let (X, thm, pf) ← withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) <| forallTelescope ci.type fun xs R => do
    let tys ← xs.mapM fun x => do ty (← inferType x)
    let iR ← ty R
    let c0 : Ctx := (xs.zip tys).foldl (fun c (x, t) => c.push (some x.fvarId!) (enc t x)) {}
    let vT' := listE vT ((xs.zip tys).toList.map fun (x, t) => enc t x)
    let b ← hn (body.beta xs)
    -- parameter names; those of a def by patterns are in the arms of its `match` (the last arm that names them)
    let pn := ci.value?.elim [] fun _ => xs.toList.map fun _ => ""
    let tn ← xs.toList.mapM fun x => do let n ← x.fvarId!.getUserName; return if n.hasMacroScopes then "" else Names.clean n
    let arms ← argNames (body.beta xs)
    let pick (i : Nat) : String := if tn.getD i "" != "" then tn.getD i "" else (arms.lookup xs[i]!.fvarId!).getD ""
    let pn := pn.zipIdx.map fun (_, i) => pick i
    let isLoop := !r.nat && xs.size > 0 && (b.isAppOf ``Nat.casesOn || b.isAppOf ``Nat.rec)
    -- the counter's place among the parameters
    let ix ← if !isLoop then pure 0 else do
      let bs := b.getAppArgs
      if bs.size != 4 then needNat m!"`{s}`: a `match` on a `Nat` with more arguments: {b}"
      let some ix := xs.idxOf? (← hn (if b.isAppOf ``Nat.casesOn then bs[1]! else bs[3]!)) | needNat m!"`{s}`: the match on a `Nat` is not on a parameter: {b}"
      pure ix
    let lam (b : T) : T := (tys.toList.zip (if isLoop then pn.set ix "fuel" else pn)).foldr (fun (t, s) b => .lam t.x b s) b
    let nmE := mkStrLit s
    let stmt (as : Array Expr) (vs : Expr) (env asE : Expr) : Expr × Expr :=
      (mkApp4 (mkConst ``ExprSpec.EvL) (P r) env asE vs, mkApp4 (mkConst ``ExprSpec.Ev) (P r) env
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
    if isRec && !isLoop && !r.nat then needNat m!"`{s}`: a recursion that is not nano's loop on its first parameter"
    if isRec && r.nat then
      -- a counter `n` is the new first parameter; at 0 the program stops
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
          let c1 := { (ctxAt (vn succ)).push (some k.fvarId!) (vn k) with self := some (n, k.fvarId!, ih, 0) }
          let (x, p) ← tr c1 false b
          return (x, ← mkLambdaFVars #[k, ih] p)
      let bx := T.apps (.c "Nat.casesOn" [1]) [M', .bv ixF, zx, .lam tNat sx "steps"]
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
      return (.lam tNat (lam bx) "steps", thm, pf)
    if !isLoop || r.nat then
      let (x, p) ← tr c0 false (body.beta xs)
      let (thm, pf) ← withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
        let (ha, hc) := stmt xs vT' env asE
        withLocalDeclD `h ha fun h => do
          let all := #[env, asE] ++ xs ++ #[h]
          return (← mkForallFVars all hc, ← mkLambdaFVars all (call xs vT' env asE h x (enc iR (body.beta xs)) p))
      return (lam x, thm, pf)
    let bs := b.getAppArgs
    let (z, sc) := if b.isAppOf ``Nat.casesOn then (bs[2]!, bs[3]!) else (bs[1]!, bs[2]!)
    let rest := xs.eraseIdxIfInBounds ix
    let ps := (xs.zip tys).toList.zipIdx
    let ctxAt (v : Expr) : Ctx := ps.foldl (fun c ((x, t), i) => if i == ix then c.push none v else c.push (some x.fvarId!) (enc t x)) {}
    let vsAt (k : Expr) := listE vT (ps.map fun ((x, t), i) => if i == ix then vn k else enc t x)
    let natT := mkConst ``Nat
    let motive ← withLocalDeclD `n natT fun k => withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
      let (ha, hc) := stmt (xs.set! ix k) (vsAt k) env asE
      return ← mkLambdaFVars #[k] (← mkForallFVars (#[env, asE] ++ rest) (.forallE `h ha hc .default))
    let zero := mkConst ``Nat.zero
    let (zx, zp) ← tr (ctxAt (vn zero)) false (z.replaceFVar xs[ix]! zero)
    let ixF := xs.size - 1 - ix
    let M' := T.lam tNat iR.x
    let (sx, sp) ← withLocalDeclD `k natT fun k => do
      let succ := mkApp (mkConst ``Nat.succ) k
      withLocalDeclD `ih (motive.beta #[k]) fun ih => do
        let c1 := { (ctxAt (vn succ)).push (some k.fvarId!) (vn k) with self := some (n, k.fvarId!, ih, ix) }
        let scb := if b.isAppOf ``Nat.casesOn then sc.beta #[k] else sc.beta #[k, mkConst ``False]
        if scb.find? (·.isConstOf ``False) |>.isSome then needNat m!"`{s}`: a recursor with an induction hypothesis"
        let (x, p) ← tr c1 false (scb.replaceFVar xs[ix]! succ)
        return (x, ← mkLambdaFVars #[k, ih] p)
    let bx := T.apps (.c "Nat.casesOn" [1]) [M', .bv ixF, zx, .lam tNat sx (if pn.getD ix "" == "" then "n" else pn.getD ix "")]
    let minor (kv : Expr) (mk : Expr → Expr → Expr) : M Expr := do
      -- `mk env' value`: the proof about the body
      withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
        let as := xs.set! ix kv
        let (ha, _) := stmt as (vsAt kv) env asE
        withLocalDeclD `h ha fun h => do
          let v := enc iR (body.beta as)
          mkLambdaFVars (#[env, asE] ++ rest ++ #[h]) (call as (vsAt kv) env asE h bx v (mk (ctxAt (vn kv)).env v))
    let hz ← minor zero fun env v => ev "natZ" #[P r, env, toExpr [1], M'.e, (T.bv ixF).e, zx.e, tNat.e, sx.e, v, bvP r env ixF (vn zero), zp]
    let hs ← withLocalDeclD `k natT fun k => withLocalDeclD `ih (motive.beta #[k]) fun ih => do
      let succ := mkApp (mkConst ``Nat.succ) k
      mkLambdaFVars #[k, ih] (← minor succ fun env v =>
        ev "natS" #[P r, env, toExpr [1], M'.e, (T.bv ixF).e, zx.e, tNat.e, sx.e, k, v, bvP r env ixF (vn succ), sp.beta #[k, ih]])
    -- the theorem has `env as` first, then all the arguments
    let (thm, pf) ← withLocalDeclD `env evT fun env => withLocalDeclD `as xsT fun asE => do
      let (ha, hc) := stmt xs vT' env asE
      withLocalDeclD `h ha fun h => do
        let all := #[env, asE] ++ xs ++ #[h]
        let p := mkAppN (mkConst ``Nat.rec [0]) #[motive, hz, hs, xs[ix]!]
        return (← mkForallFVars all hc, ← mkLambdaFVars all (mkAppN p (#[env, asE] ++ rest ++ #[h])))
    return (lam bx, thm, pf)
  let tyX ← forallTelescope ci.type fun xs R => do
    let mut t := (← ty R).x
    for x in xs.reverse do t := .pi (← ty (← inferType x)).x t
    return if isRec && r.nat then .pi tNat t else t
  unless r.gen do
    let some (t, v) := r.given.lookup s | err m!"`{s}` is not a def of nano's table"
    unless t == tyX.x && v == X.x do err m!"`{s}`: nano's front end reads another term\n nano: {v.ser}\n tool: {X.x.ser}"
  modify fun st => { st with outs := st.outs.push { name := s, ty := tyX, val := X, decls := [(r.ns ++ `nano ++ Name.mkSimple s!"ev_{s}", thm, pf)] } }
where
  revE (vs : Expr) : Expr := mkApp2 (mkConst ``List.reverse [0]) vT vs

/-- the def's body as a function of its parameters, and a proof of `∀ xs, n xs = body xs` when that is not by unfolding -/
partial def bodyOf (n : Name) (s : String) : M (Expr × Option Expr) := do
  let r ← read
  -- generate mode keeps Lean's own term: with even one annotation removed, the kernel no longer sees that the two are the same, and evaluates
  let strip (e : Expr) : M Expr := if r.gen then instantiateMVars e else do Core.transform (← instantiateMVars e) (post := fun e => return .done e.consumeMData)
  if let some (b, q) := (← get).aux.lookup n then return (← strip b, some (mkConst q))
  let ci ← getConstInfo n
  let (lean, eqn) ← match ← getUnfoldEqnFor? n (nonRec := false) with
    | none => pure (← strip ci.value!, (none : Option Expr))
    | some q => do
      let v ← forallTelescope (← getConstInfo q).type fun xs t => do
        let some (_, _, rhs) := t.eq? | err m!"eq_def of {n}"
        mkLambdaFVars xs rhs
      pure (← strip v, some (mkConst q))
  if r.gen then return (lean, eqn)
  if let some q := r.own.lookup n then
    let some (_, x) := r.given.lookup s | err m!"`{s}` is not a def of nano's table"
    return (toE r x, some (mkConst q))
  -- checked mode: the body is nano's own term
  -- `low.f t ..` is `enc (body of f (dec t) ..)`
  let (lean, eqn) ← if !((r.ns ++ `nano.low).isPrefixOf n) then pure (lean, eqn) else lambdaTelescope ci.value! fun ys b => do
    let some c := b.find? fun e => e.getAppFn.isConst && r.ns.isPrefixOf ((privateToUserName? e.getAppFn.constName!).getD e.getAppFn.constName!) &&
      !(r.ns ++ `nano).isPrefixOf e.getAppFn.constName! && e.getAppFn.constName!.getString! == s | return (lean, eqn)    -- a helper
    let f := c.getAppFn.constName!
    let (fb, q) ← match ← getUnfoldEqnFor? f (nonRec := false) with
      | none => pure ((← getConstInfo f).value!, none)
      | some q => do
        let v ← forallTelescope (← getConstInfo q).type fun xs t => do
          let some (_, _, rhs) := t.eq? | err m!"eq_def of {f}"
          mkLambdaFVars xs rhs
        pure (v, some q)
    let C ← inferType c
    let hole ← withLocalDeclD `r C fun z => do mkLambdaFVars #[z] (b.replace fun e => if e == c then some z else none)
    let fb' ← zetaReduce (← strip (← Core.betaReduce (← unfoldM (fb.beta c.getAppArgs))))
    let h ← match q with | some q => pure (mkAppN (mkConst q) c.getAppArgs) | none => pure (((← unfoldEq c).map (·.2)).getD (mkApp2 (mkConst ``Eq.refl [1]) C c))
    let h ← mkEqTrans (← mkAppM ``congrArg #[hole, h]) (← mkAppM ``Trial.E_rfl #[hole, fb'])
    return (← mkLambdaFVars ys (← mkAppM ``Trial.E #[hole, fb']), some (← mkLambdaFVars ys h))
  let some (_, x) := r.given.lookup s | err m!"`{s}` is not a def of nano's table"
  let nano := toE r x
  let norm ← strip (← Core.betaReduce (← unfoldM lean))
  if norm == nano then return (nano, eqn)
  -- another term: the two must be proved equal
  let h ← proveEq norm nano s
  let pf ← forallTelescope ci.type fun xs R => do
    let l := mkAppN (mkConst n) xs
    let a := lean.beta xs; let b := nano.beta xs
    let h1 := match eqn with | some q => q.beta xs | none => mkApp2 (mkConst ``Eq.refl [1]) R l
    mkLambdaFVars xs (mkApp6 (mkConst ``Eq.trans [1]) R l a b h1 (mkAppN h xs))
  return (nano, some pf)
where
  unfoldM (e : Expr) : M Expr := do
    -- a `match` on literals stays: `proveEq` rewrites it by its theorem
    Core.transform (m := M) e (post := fun e => do
    let f := e.getAppFn
    if let some e := charLit e then return .done e
    if let some (_, _, _) ← litStep e true then return .done e
    if let some c := f.constName? then if e.isApp && (← isMatcher c) then
      return .visit ((← instantiateValueLevelParams (← getConstInfo c) f.constLevels!).beta e.getAppArgs).hbeta
    return .done e)
  /-- as terms_main.lean's `proveEq`: `∀ xs, a xs = b xs` by lets, by the rewrite rules, by case splits -/
  proveEq (a b : Expr) (s : String) : M Expr := do
    unless ← isTypeCorrect b do err m!"`{s}`: nano's term is ill-typed"
    let r ← read
    let low := r.names.filterMap fun (n, _) => if (r.ns ++ `nano.low).isPrefixOf n then some s!"_root_.{n}" else none
    -- with structures: both sides are first written without `low.f`, projections of constructors, and `match` on pairs
    let pre := if low.isEmpty then "skip" else s!"(try simp only [↓Trial.lit_if, ↓Trial.E_lit, Trial.E_ite, Trial.E_dite, Trial.E_nat, Trial.E_natR, Trial.E_prod]) <;> (try dsimp only [{", ".intercalate (low ++ r.etas)}, Trial.E, Trial.prod_casesOn]) <;> (try simp only [{", ".intercalate (r.fields ++ ["↓Trial.fst_lit", "↓Trial.snd_lit", "Trial.fst_ite", "Trial.snd_ite", "Trial.fst_dite", "Trial.snd_dite"])}])"
    let st ← lambdaTelescope b fun xs t => do mkForallFVars xs (← mkEq (a.beta xs) t)
    -- `tac` on goal `g`: the goals left, or `none` if it fails (`close`: also if goals are left); a failed attempt leaves no message and no partial proof
    let go (g : MVarId) (tac : String) (close : Bool) : M (Option (List MVarId)) := liftM (m := MetaM) <| withCurrHeartbeats <|
      withTheReader Core.Context ({ · with maxHeartbeats := 200000 * 1000, maxRecDepth := 100000 }) do
        let s0 ← saveState
        tryCatchRuntimeEx (handler := fun _ => do s0.restore; pure none) do
          let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | throwError "tactic syntax"
          let (gs, _) ← Elab.withEnableInfoTree false <| Elab.runTactic g stx
          let p ← instantiateMVars (.mvar g)
          if p.hasSorry || (close && !gs.isEmpty) || (gs.isEmpty && p.hasExprMVar) then throwError "open goals"
          return some gs
    let g ← mkFreshExprMVar st
    let done : M Expr := do
      -- a universe level that no rule fixed: any will do, and the kernel checks the proof with 1
      let pf := (← instantiateMVars g).replaceLevel fun | .mvar _ => some 1 | _ => none
      if pf.hasSorry || pf.hasMVar then err m!"`{s}`: the proof of the equation has a hole"
      return pf
    let ms := ((← get).unf.toList.filterMap fun (k, n) => if k.appArg! == toExpr true then some s!"↓_root_.{n}" else none)
    let pre := if ms.isEmpty then pre else s!"((try simp only [{", ".intercalate ms}]) <;> {pre})"
    let some gs ← go g.mvarId! s!"(intros; {pre})" false | err m!"`{s}`: the first step fails"
    if gs.isEmpty then return ← done
    let [g'] := gs | err m!"`{s}`: {gs.length} goals"
    -- one way to write the projections of a pair; and the instance of a test must be about the test as it is written now
    let g' ← g'.withContext do g'.change (← Meta.transform (← instantiateMVars (← g'.getType)) (post := fun
      | .proj ``Prod i e => return .done (← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[e])
      | e => do
        let n := if e.isAppOf ``ite || e.isAppOf ``dite then 2 else if e.isAppOf ``Decidable.decide then 1 else 0
        let as := e.getAppArgs
        if n == 0 || as.size ≤ n then return .continue
        if (← instantiateMVars (← inferType as[n]!)) == mkApp (mkConst ``Decidable) as[n - 1]! then return .continue
        return .done (mkAppN e.getAppFn (as.set! n (← synthInstance (mkApp (mkConst ``Decidable) as[n - 1]!))))))
    let lists := if consIn a then s!"(try simp only [{", ".intercalate putRules}]) <;> " else ""
    for tac in (if lists == "" then [] else [lists ++ "with_reducible rfl"]) ++ ["with_reducible rfl", lists ++ "term_rules", lists ++ "term_split"] do
      if let some _ := ← go g' tac true then return ← done
    let shown := match ← go g' (lists ++ "try term_rules") false with | some (g :: _) => g | _ => g'
    err m!"`{s}`: nano's front end reads a term that is not shown equal to Lean's (no theorem); what is left to show:\n{shown}"
end

/-! ## the command -/
/-- the rows of Helpers.nano that `libs` needs -/
def libRows (libs : List String) : List (String × X × X) :=
  if libs.isEmpty then [] else
    match ExprSpec.emitXs helperText.toUTF8.toList with
    | .ok o => o.filter fun (n, _, _) => n == "nano_push" || n == "nano_trap" || libs.contains n || libs.contains "int" && (n == "nano_nmul" || n.startsWith "nano_i")
    | .error _ => panic! "Helpers.nano"

/-- a proof made of `Ev`'s rules as one made of `PEv`'s: the rules have the same names and arguments -/
def cap (e : Expr) : Expr := e.replace fun
  | .const n us =>
    let sw (a b : Name) := if a.isPrefixOf n then some (Expr.const (n.replacePrefix a b) us) else none
    (sw ``ExprSpec.EvL ``ExprSpec.PEvL).or <| (sw ``ExprSpec.EvB ``ExprSpec.PEvB).or <| (sw ``ExprSpec.Ev ``ExprSpec.PEv).or <|
      (sw ``Trial.conv ``NatTrial.conv).or <| (sw ``Trial.ev_ifn ``NatTrial.ev_ifn).or <| (sw ``Trial.ev_typed ``NatTrial.ev_typed).or <| (sw ``Trial.ev_typedL ``NatTrial.ev_typedL).or <| (sw ``Trial.ev_if ``NatTrial.ev_if).or (sw ``Trial.ev_lit ``NatTrial.ev_lit)
  | _ => none

/-- the defs of a text whose numerals nano's front end refuses (`NumSpec`) -/
def badDefs (t : String) : List String :=
  match (((ExprSpec.lexN t.toUTF8.toList).bind DsSpec.ds).bind ParSpec.tokens).bind fun toks => ParSpec.pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with
  | some (ds, as) => (ds.zip as).filterMap fun (d, a) => if NumSpec.numOkD a then none else some (ExprSpec.nameS d.name)
  | none => []

/-- `S.mk s.x s.y = s` for each structure of the program: how the user's side writes a structure back -/
def etaThms (ns : Name) : MetaM (List String) := do
  let mut out := []
  for (n, ci) in (← getEnv).constants.map₂.toList do
    let .inductInfo I := ci | continue
    unless ns.isPrefixOf ((privateToUserName? n).getD n) && isStructure (← getEnv) n && I.levelParams.isEmpty && I.numParams == 0 && !I.isRec do continue
    if (← isUserStruct ns (mkConst n)).isNone then continue
    let en := ns ++ `nano.low ++ Name.mkSimple s!"eta_{out.length}"
    let (st, pf) ← withLocalDeclD `s (mkConst n) fun s => do
      let e := mkAppN (mkConst I.ctors[0]!) ((getStructureFields (← getEnv) n).map fun f => mkApp (mkConst (n ++ f)) s)
      return (← mkForallFVars #[s] (← mkEq e s), ← mkLambdaFVars #[s] (← mkEqRefl s))
    addDecl (.thmDecl { name := en, levelParams := [], type := st, value := pf })
    out := s!"_root_.{en}" :: out
  return out

/-- `(if c then a else b).x = if c then a.x else b.x` for each field of the program's structures, for the three forms of `if` in Lean's terms -/
def fieldThms (ns : Name) : MetaM (List String) := do
  let mut out := []
  for (n, ci) in (← getEnv).constants.map₂.toList do
    let .inductInfo I := ci | continue
    unless ns.isPrefixOf ((privateToUserName? n).getD n) && isStructure (← getEnv) n && I.levelParams.isEmpty && I.numParams == 0 && !I.isRec do continue
    if (← isUserStruct ns (mkConst n)).isNone then continue
    for f in getStructureFields (← getEnv) n do
      let p := mkConst (n ++ f)
      for l in [``Trial.E_ite, ``Trial.E_dite, ``Trial.E_lit] do
        let en := ns ++ `nano.low ++ Name.mkSimple s!"if_{out.length}"
        let h := mkConst l
        let e ← if l == ``Trial.E_lit then
            withLocalDecl `A .implicit (.sort 1) fun A => do mkLambdaFVars #[A] (mkApp4 h A (mkConst n) (← inferType (mkApp p (← mkArbitrary n))) p)
          else pure (mkApp3 h (mkConst n) (← inferType (mkApp p (← mkArbitrary n))) p)
        let st ← Core.transform (← inferType e) (pre := fun e => return if e.isAppOfArity ``Trial.E 4 then .visit (mkApp p e.appArg!) else .continue)
        addDecl (.thmDecl { name := en, levelParams := [], type := st, value := e })
        out := s!"{if l == ``Trial.E_lit then "↓" else ""}_root_.{en}" :: out
  return out
where
  /-- some term of the structure type, only to read off a field's type -/
  mkArbitrary (n : Name) : MetaM Expr := mkFreshExprMVar (mkConst n)

/-- a def of nano's table that the program does not have, as a Lean def -/
def helper (r : Rd) (s : String) : MetaM Name := do
  let some (t, x) := r.given.lookup s | throwError "nano_prove: {s}"
  let n := r.ns ++ `nano.low ++ Name.mkSimple s
  let v := toE r x; let ty := toE r t
  unless ← isTypeCorrect v do throwError "nano_prove: no Lean def for nano's `{s}`, and its term is no Lean term by itself"
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })
  return n

/-! ## checked mode, a program with enums
nano gives an enum's value as its constructor's number. "nano's function = the user's function, on numbers" is false for a number that is no constructor (the last arm of
a `match` is not tested). So here `low.f` is nano's own function as a Lean def (what it computes is proved for all numbers), and separately
  `enc (f x ..) = low.f (enc x) ..`   for all `x` of the user's types (`enc c = UInt64.ofNat c.ctorIdx`, a structure's fields as pairs),
by induction for a loop. `m` has no enum in its type: `m s = low.m s`.
A type whose constructors have fields (`Option T` too) is, in nano, the pairs of the constructor's number and the fields of ALL constructors, 0 for those of the others. Here:
`enc x` is the number and `get_i_k x` field `k` of constructor `i`, for another constructor the value that nano writes as 0 (`dflt`). A `match` is `if 0 = enc x then A (get_0_0 x) else ..`. -/
theorem T_K {α : Sort u} (p : Prop) (k x y : UInt64) (a b : α) :
    termCheckT (k = termCheckT p x y) a b = termCheckT p (termCheckT (k = x) a b) (termCheckT (k = y) a b) := by
  rcases Classical.propComplete p with h | h <;> subst h <;> simp [TermCheck.T_true, TermCheck.T_false]
/-! `Bool` is the enum with the constructors `false` (0) and `true` (1) -/
def encBool (b : Bool) : UInt64 := UInt64.ofNat b.ctorIdx
theorem eB_t (b : Bool) : (b = true) = (1 = encBool b) := by cases b <;> decide
theorem eB_dec (p : Prop) (d : Decidable p) : encBool (@decide p d) = if p then 1 else 0 := by by_cases h : p <;> simp [h, encBool, Bool.ctorIdx]
theorem eB_and (a b : Bool) : encBool (a && b) = if (a && b) = true then 1 else 0 := by cases a <;> cases b <;> rfl
theorem eB_or (a b : Bool) : encBool (a || b) = if (a || b) = true then 1 else 0 := by cases a <;> cases b <;> rfl
theorem eB_not (a : Bool) : encBool (!a) = if (!a) = true then 1 else 0 := by cases a <;> rfl
theorem eB_beq {A : Type} [BEq A] (a b : A) : encBool (a == b) = if (a == b) = true then 1 else 0 := by cases (a == b) <;> rfl
theorem eB_bne {A : Type} [BEq A] (a b : A) : encBool (a != b) = if (a != b) = true then 1 else 0 := by cases (a != b) <;> rfl
theorem eB_inj (p q : Bool) : (p = q) = (encBool p = encBool q) := by cases p <;> cases q <;> decide
theorem eB_eq (p q : Bool) : ((p == q) = true) = (encBool p = encBool q) := by cases p <;> cases q <;> decide
theorem eB_ne (p q : Bool) : ((p != q) = true) = ¬ (encBool p = encBool q) := by cases p <;> cases q <;> decide
theorem eB_ite (c : Prop) [Decidable c] (x y : Bool) : ((if c then x else y) = true) = (1 = if c then encBool x else encBool y) := by
  split <;> exact eB_t _
theorem eB_dite (c : Prop) [Decidable c] (x : c → Bool) (y : ¬ c → Bool) :
    ((if h : c then x h else y h) = true) = (1 = if h : c then encBool (x h) else encBool (y h)) := by split <;> exact eB_t _
/-- `p = q` on `Bool` is the test on the numbers; `p = true` stays: the other rules have this form -/
simproc_decl boolEq (@Eq Bool _ _) := fun e => do
  let (x, y) := (e.appFn!.appArg!, e.appArg!)
  if y.isConstOf ``Bool.true then return .continue
  let r := mkApp3 (mkConst ``Eq [1]) (mkConst ``UInt64) (mkApp (mkConst ``encBool) x) (mkApp (mkConst ``encBool) y)
  return .visit { expr := r, proof? := some (mkApp2 (mkConst ``eB_inj) x y) }
def boolRules : List String := ["boolEq", "eB_ite", "eB_dite", "eB_dec", "eB_and", "eB_or", "eB_not", "eB_beq", "eB_bne", "eB_eq", "eB_ne"].map ("ProofGen." ++ ·) ++
  ["and_t", "or_t", "not_t", "dec_t", "beq64", "bne64", "beqN", "bneN"].map ("TermCheck." ++ ·)

/-- `e` is a fact about tags; their terms go to `ts` -/
partial def tagFact (ts : IO.Ref (Array Expr)) (e : Expr) : MetaM Bool := do
  if let some (T, a, b) := e.eq? then
    unless T == U do return false
    for x in [a, b] do unless x.isAppOf ``OfNat.ofNat || (← ts.get).contains x do ts.modify (·.push x)
    return true
  else if e.isAppOfArity ``Not 1 then tagFact ts e.appArg!
  else if e.isAppOfArity ``Or 2 then return (← tagFact ts e.appFn!.appArg!) && (← tagFact ts e.appArg!)
  else return false
/-- keeps only the facts `k = t`, `¬ k = t`, `k = t ∨ ..`, `t = t'` on words, with a variable for each `t`: `grind` stumbles over some of the terms `t` themselves -/
elab "tag_facts" : tactic => Elab.Tactic.withMainContext do
  let g ← Elab.Tactic.getMainGoal
  let ts ← IO.mkRef (#[] : Array Expr)
  let hs ← (← getLCtx).getFVars.filterM fun h => do
    let t ← instantiateMVars (← inferType h)
    if !(← isProp t) then return false
    tagFact ts t
  let tys ← hs.mapM fun h => do instantiateMVars (← inferType h)
  -- a larger term first: it may contain a smaller one
  let vs := (← ts.get).qsort fun a b => a.approxDepth > b.approxDepth
  let mut e := tys.foldr (fun a b => .forallE `h a b .default) (← g.getType)
  let mut us := #[]
  for v in vs do e := .forallE `v U (← kabstract e v) .default; us := us.push v
  if e.hasFVar then throwError "tag_facts: {e}"
  let g' ← mkFreshExprMVarAt {} #[] e .syntheticOpaque      -- nothing else in the context
  g.assign (mkAppN g' (us.reverse ++ hs)); Elab.Tactic.replaceMainGoal [g'.mvarId!]
/-- the two sides of `Enums.equal`: tests `k = c` on constructor numbers, in any order; that `c` is a constructor is a hypothesis of the goal -/
macro "enum_close" : tactic => `(tactic|
  (try term_rules) <;> (try simp only [T_K]) <;> intros <;>
  first
  | with_reducible rfl
  | ((try simp only [TermCheck.T_eq] at *) <;> (repeat' split) <;> first | with_reducible rfl | assumption | (exfalso; tag_facts; intros; grind) | grind -ring -linarith -lia -ac))
/-- the same without the last step: to show what is left -/
macro "enum_open" : tactic => `(tactic|
  (try term_rules) <;> (try simp only [T_K]) <;> intros <;> (try simp only [TermCheck.T_eq] at *) <;> (repeat' split) <;> (try with_reducible rfl) <;> (try assumption) <;> (try (exfalso; tag_facts; intros; grind)))
namespace Enums
/-- the literal `k`, as in nano's terms -/
def kE (k : Nat) : Expr := litOf ``UInt64 k

def isEnum (ns : Name) (t : Expr) : MetaM (Option InductiveVal) := do
  let .const C _ := t | return none
  unless C == ``Bool || ns.isPrefixOf ((privateToUserName? C).getD C) do return none
  let some (.inductInfo I) := (← getEnv).find? C | return none
  if I.isRec || I.numParams != 0 || I.numIndices != 0 || I.ctors.isEmpty || isStructure (← getEnv) C then return none
  for c in I.ctors do if (← getConstInfoCtor c).numFields != 0 then return none
  return some I
/-- a type whose constructors have fields: the user's, or `Option T`: its inductive type, its parameters, the field types of each constructor -/
def isSum (ns : Name) (t : Expr) : MetaM (Option (InductiveVal × Array Expr × Array (Array Expr))) := do
  let .const C _ := t.getAppFn | return none
  unless (C == ``Option && t.getAppNumArgs == 1) || (ns.isPrefixOf ((privateToUserName? C).getD C) && t.isConst) do return none
  let some (.inductInfo I) := (← getEnv).find? C | return none
  if I.isRec || I.numParams != t.getAppNumArgs || I.numIndices != 0 || I.ctors.isEmpty || isStructure (← getEnv) C then return none
  let fs ← I.ctors.toArray.mapM fun c => do
    let ct ← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams (I.levelParams.map fun _ => .zero)) t.getAppArgs
    forallTelescope ct fun xs _ => do
      let ts ← xs.mapM inferType
      return if ts.any fun a => xs.any fun x => a.containsFVar x.fvarId! then none else some ts
  let some fs := fs.mapM id | return none
  if fs.all (·.isEmpty) then return none
  return some (I, t.getAppArgs, fs)
/-- constructor `i` of the type `t` -/
def ctorE (I : InductiveVal) (t : Expr) (i : Nat) : Expr := mkAppN (.const I.ctors[i]! (I.levelParams.map fun _ => .zero)) t.getAppArgs
/-- a type in the name of a def -/
partial def tyStr (t : Expr) : String := "_".intercalate ((t.getAppFn.constName?.getD `t).getString! :: t.getAppArgs.toList.map tyStr)
def encN (ns : Name) (t : Expr) : Name := if t.isConstOf ``Bool then ``encBool else ns ++ `nano.low ++ Name.mkSimple s!"enc_{tyStr t}"
def getN (ns : Name) (t : Expr) (i k : Nat) : Name := ns ++ `nano.low ++ Name.mkSimple s!"get_{tyStr t}_{i}_{k}"

/-- the parts of a value `e` of a structure or of a type with fields, in nano's order, with their types -/
def partsOf (ns : Name) (t e : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  if let some (_, _, fs) ← isSum ns t then
    let gs := (Array.range fs.size).flatMap fun i => (Array.range fs[i]!.size).map fun k => (fs[i]![k]!, mkApp (mkConst (getN ns t i k)) e)
    return some (#[(U, mkApp (mkConst (encN ns t)) e)] ++ gs)
  let some ts ← isUserStruct ns t | return none
  let S := t.getAppFn.constName!; let fs := getStructureFields (← getEnv) S
  return some ((Array.range ts.size).map fun i => (ts[i]!, mkApp (mkAppN (.const (S ++ fs[i]!) t.getAppFn.constLevels!) t.getAppArgs) e))

partial def lowT (ns : Name) (t : Expr) : MetaM Expr := do
  let t ← whnfR t
  if (← isEnum ns t).isSome then return U
  if t.isAppOfArity ``Prod 2 then return mkApp2 (mkConst ``Prod [0, 0]) (← lowT ns t.appFn!.appArg!) (← lowT ns t.appArg!)
  match ← partsOf ns t (.bvar 0) with
  | none => return t
  | some ps => let us ← ps.mapM fun (t, _) => lowT ns t; return us.pop.foldr (fun a b => mkApp2 (mkConst ``Prod [0, 0]) a b) us.back!

/-- the parts of a value `e : t`: (the user's term, encoded; where it is in the pairs `v`) -/
partial def leaves (ns : Name) (t e v : Expr) : MetaM (Array (Expr × Expr)) := do
  let t ← whnfR t
  if (← isEnum ns t).isSome then return #[(mkApp (mkConst (encN ns t)) e, v)]
  if (← lowT ns t) == t then return #[(e, v)]
  if t.isAppOfArity ``Prod 2 then return (← leaves ns t.appFn!.appArg! (← fstE e) (← fstE v)) ++ (← leaves ns t.appArg! (← sndE e) (← sndE v))
  let some ps ← partsOf ns t e | throwError "nano_prove: leaves {t}"
  let mut v := v; let mut out := #[]
  for i in [0:ps.size] do
    let (t, p) := ps[i]!
    if i + 1 == ps.size then out := out ++ (← leaves ns t p v) else out := out ++ (← leaves ns t p (← fstE v)); v ← sndE v
  return out
partial def encU (ns : Name) (t e : Expr) : MetaM Expr := do
  let t ← whnfR t
  if (← isEnum ns t).isSome then return mkApp (mkConst (encN ns t)) e
  if (← lowT ns t) == t then return e
  if t.isAppOfArity ``Prod 2 then return ← pairE (← encU ns t.appFn!.appArg! (← fstE e)) (← encU ns t.appArg! (← sndE e))
  let some ps ← partsOf ns t e | throwError "nano_prove: encU {t}"
  let ps ← ps.mapM fun (t, p) => encU ns t p
  ps.pop.foldrM pairE ps.back!
/-- the value of type `t` whose words are all 0 -/
partial def dflt (ns : Name) (t : Expr) : MetaM Expr := do
  let t ← whnfR t
  if t == U then return kE 0
  if let some I ← isEnum ns t then return mkConst I.ctors[0]!
  if let some (I, _, fs) ← isSum ns t then return mkAppN (ctorE I t 0) (← fs[0]!.mapM (dflt ns))
  if let some ts ← isUserStruct ns t then
    return mkAppN (.const (getStructureCtor (← getEnv) t.getAppFn.constName!).name t.getAppFn.constLevels!) (t.getAppArgs ++ (← ts.mapM (dflt ns)))
  mkAppOptM ``default #[t, none]      -- a buffer: nano has no program that needs one here

def thm (n : Name) (t p : Expr) : MetaM Unit := do
  let p ← instantiateMVars p
  if p.hasMVar || t.hasMVar then throwError "nano_prove: {n} has a hole"
  addDecl (.thmDecl { name := n, levelParams := [], type := t, value := p })
def orL : List Expr → Expr | [] => mkConst ``False | [p] => p | p :: ps => mkApp2 (mkConst ``Or) p (orL ps)

/-- the rules for one enum or type with fields `t`: `enc`, `get_i_k`; their values at each constructor; `casesOn` as tests `k = enc y`; both of an `if`; every value has a constructor's number -/
def rules (ns : Name) (t : Expr) : MetaM (List String × Name) := do
  let (I, fs) ← match ← isEnum ns t with
    | some I => pure (I, I.ctors.toArray.map fun _ => #[])
    | none => match ← isSum ns t with | some (I, _, fs) => pure (I, fs) | none => throwError "nano_prove: rules {t}"
  let C := I.name; let ps := t.getAppArgs; let zs := I.levelParams.map fun _ => Level.zero
  let encE := mkConst (encN ns t)
  let cases (l : Level) := mkAppN (.const (C ++ `casesOn) (l :: zs)) ps
  if C != ``Bool then
    let encV := Expr.lam `c t (mkApp (mkConst ``UInt64.ofNat) (mkApp (mkAppN (.const (C ++ `ctorIdx) zs) ps) (.bvar 0))) .default
    addDecl (.defnDecl { name := encN ns t, levelParams := [], type := ← mkArrow t U, value := encV, hints := .regular 1, safety := .safe })
  let nm (s : String) := Name.str (ns ++ `nano.low) s!"{tyStr t}_{s}"
  let mut out := []
  let n := I.ctors.length
  -- `F i xs`, for constructor `i` with the fields `xs`
  let minors (F : Nat → Array Expr → MetaM Expr) : MetaM (Array Expr) := (Array.range n).mapM fun i =>
    withLocalDeclsD (fs[i]!.map fun d => (`x, fun _ => pure d)) fun xs => do mkLambdaFVars xs (← F i xs)
  let mut gets := #[]
  for i in [0:n] do for k in [0:fs[i]!.size] do
    let T := fs[i]![k]!; let d ← dflt ns T; let g := getN ns t i k
    let v ← withLocalDeclD `y t fun y => do mkLambdaFVars #[y] (mkAppN (cases 1) (#[.lam `y t T .default, y] ++ (← minors fun j xs => pure (if j == i then xs[k]! else d))))
    addDecl (.defnDecl { name := g, levelParams := [], type := ← mkArrow t T, value := v, hints := .regular 1, safety := .safe }); gets := gets.push (i, k, T, d)
  for i in [0:n] do
    let at' (s : String) (f : Array Expr → Expr → MetaM (Expr × Expr)) : MetaM String := do
      let (st, p) ← withLocalDeclsD (fs[i]!.map fun d => (`x, fun _ => pure d)) fun xs => do
        let (l, r) ← f xs (mkAppN (ctorE I t i) xs)
        return (← mkForallFVars xs (← mkEq l r), ← mkLambdaFVars xs (← mkEqRefl r))
      thm (nm s) st p; return s!"_root_.{nm s}"
    out := (← at' s!"at{i}" fun _ c => return (mkApp encE c, kE i)) :: out
    for (j, k, _, d) in gets do out := (← at' s!"get{j}_{k}_at{i}" fun xs c => return (mkApp (mkConst (getN ns t j k)) c, if i == j then xs[k]! else d)) :: out
  let own (i : Nat) (a y : Expr) : Expr := (mkAppN a ((Array.range fs[i]!.size).map fun k => mkApp (mkConst (getN ns t i k)) y))
  -- the recursors in the program: `casesOn`, and Lean's helpers for a `match` with a wildcard
  let sparse := (← getEnv).constants.map₂.toList.filterMap fun (s, ci) => if isSparse s && (ci.type.getUsedConstants.contains C) then some s else none
  for (f, k) in ((C ++ `casesOn) :: sparse).zipIdx do
    let ci ← getConstInfo f
    let sp := f != C ++ `casesOn
    let (st, p) ← withLocalDeclD `R (.sort 1) fun R => withLocalDeclD `y t fun y => do
      let g := mkApp (mkAppN (.const f (ci.levelParams.map fun l => if I.levelParams.contains l then .zero else 1)) ps) (.lam `y t R .default)
      -- an arm gets the constructor's fields; the `else` of a helper also a proof, which is left out here
      let tys ← forallTelescope (← inferType (mkApp g y)) fun zs _ => zs.mapM fun z => do
        forallTelescope (← inferType z) fun ws _ => do mkForallFVars (← ws.filterM fun w => do return !(← isProp (← inferType w))) R
      withLocalDeclsD (tys.map fun d => (`a, fun _ => pure d)) fun as => do
        let app (y : Expr) : MetaM Expr := do
          let mut e := mkApp g y
          for a in as do
            let .forallE _ d _ _ ← whnf (← inferType e) | throwError "nano_prove: {f}"
            e := mkApp e (← forallTelescope d fun ws _ => do mkLambdaFVars ws (mkAppN a (← ws.filterM fun w => do return !(← isProp (← inferType w)))))
          return e
        let arm (j : Nat) : MetaM Expr := withLocalDeclsD (fs[j]!.map fun d => (`x, fun _ => pure d)) fun xs => do
          let r ← whnf (← app (mkAppN (ctorE I t j) xs))
          let some a := as.find? (· == r.getAppFn) | throwError "nano_prove: {f}: arm {j}"
          return a
        let arms ← (Array.range n).mapM arm
        -- the arms with an own test; the others are the last argument
        let isOwn (j : Nat) := !sp || arms[j]! != as.back!
        let val (j : Nat) (y : Expr) := if isOwn j then own j arms[j]! y else as.back!
        let tests := (List.range n).filter fun j => if sp then isOwn j else j + 1 < n
        let rhs (y : Expr) : MetaM Expr := tests.foldrM (init := if sp then as.back! else val (n - 1) y) fun j e => do mkAppOptM ``ite #[R, ← mkEq (kE j) (mkApp encE y), none, val j y, e]
        let st (y : Expr) : MetaM Expr := do mkEq (← app y) (← rhs y)
        let mo ← withLocalDeclD `y t fun y => do mkLambdaFVars #[y] (← st y)
        let ms ← minors fun j xs => mkEqRefl (if isOwn j then mkAppN arms[j]! xs else as.back!)
        return (← mkForallFVars (#[R, y] ++ as) (← st y), ← mkLambdaFVars (#[R, y] ++ as) (mkAppN (cases .zero) (#[mo, y] ++ ms)))
    thm (nm s!"cases{k}") st p; out := s!"_root_.{nm s!"cases{k}"}" :: out
  for (g, T, q) in #[(encE, U, "")] ++ gets.map fun (i, k, T, _) => (mkConst (getN ns t i k), T, s!"{i}_{k}_") do
    for (l, k) in [``Trial.E_ite, ``Trial.E_dite, ``Trial.E_lit].zipIdx do
      let h := mkConst l
      let e ← if l == ``Trial.E_lit then withLocalDecl `A .implicit (.sort 1) fun A => mkLambdaFVars #[A] (mkApp4 h A t T g) else pure (mkApp3 h t T g)
      let st ← Core.transform (← inferType e) (pre := fun e => return if e.isAppOfArity ``Trial.E 4 then .visit (mkApp g e.appArg!) else .continue)
      thm (nm s!"{q}if{k}") st e; out := s!"{if l == ``Trial.E_lit then "↓" else ""}_root_.{nm s!"{q}if{k}"}" :: out
  let cov := nm "cover"
  let st (y : Expr) : MetaM Expr := do return orL (← (List.range n).mapM fun j => mkEq (kE j) (mkApp encE y))
  let mo ← withLocalDeclD `y t fun y => do mkLambdaFVars #[y] (← st y)
  let ms ← minors fun j xs => do
    let ps ← (List.range n).mapM fun i => mkEq (kE i) (mkApp encE (mkAppN (ctorE I t j) xs))
    let base := if j + 1 == n then mkApp2 (mkConst ``Eq.refl [1]) U (kE j) else mkApp3 (mkConst ``Or.inl) ps[j]! (orL (ps.drop (j + 1))) (mkApp2 (mkConst ``Eq.refl [1]) U (kE j))
    return (List.range j).foldr (fun i p => mkApp3 (mkConst ``Or.inr) ps[i]! (orL (ps.drop (i + 1))) p) base
  let (st, p) ← withLocalDeclD `y t fun y => do return (← mkForallFVars #[y] (← st y), ← mkLambdaFVars #[y] (mkAppN (cases .zero) (#[mo, y] ++ ms)))
  thm cov st p
  return (out, cov)

/-- the counter's place among the parameters of nano's loop `body` -/
def counter (body : Expr) (n : Nat) : MetaM (Option Nat) := lambdaBoundedTelescope body n fun xs b => do
  unless xs.size == n && b.isAppOfArity ``Nat.casesOn 4 do return none
  return xs.idxOf? b.getAppArgs[1]!

/-- nano's function `s` as a Lean def, and `low.s xs = nano's body` -/
def lowDef (r : Rd) (s : String) (n : Name) : MetaM Name := do
  let some (t, x) := r.given.lookup s | throwError "nano_prove: {s}"
  let ty := toE r t; let body := toE r x
  let en := n.appendAfter "_eq"
  let add (v : Expr) : MetaM Unit := do
    unless ← isTypeCorrect v do throwError "nano_prove: no Lean def for nano's `{s}`"
    addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 2, safety := .safe })
  if !(body.getUsedConstants.contains n) then
    add body
    let (t, p) ← forallTelescope ty fun xs _ => do
      let b := body.beta xs
      return (← mkForallFVars xs (← mkEq (mkAppN (mkConst n) xs) b), ← mkLambdaFVars xs (← mkEqRefl b))
    thm en t p
    return en
  -- a loop: `Nat.casesOn k z (fun k => s)` with a parameter `k`, and every call of itself has the new `k` there
  let some ix := ← counter body (← forallTelescope ty fun xs _ => return xs.size) | throwError "nano_prove: nano's `{s}` is not a loop on one of its parameters"
  let v ← forallTelescope ty fun xs R => do
    let b := body.beta xs; let bs := b.getAppArgs
    let ys := xs.eraseIdxIfInBounds ix; let mo ← mkForallFVars ys R; let nat := mkConst ``Nat
    let sc ← withLocalDeclD `k nat fun k => withLocalDeclD `ih mo fun ih => do
      let b ← Core.transform (bs[3]!.beta #[k]) (post := fun e => return .done (if e.isAppOfArity n xs.size && e.getAppArgs[ix]! == k then mkAppN ih (e.getAppArgs.eraseIdxIfInBounds ix) else e))
      if b.getUsedConstants.contains n then throwError "nano_prove: a call of `{s}` in itself is not on the loop's counter"
      mkLambdaFVars (#[k, ih] ++ ys) b
    mkLambdaFVars xs (mkAppN (mkConst ``Nat.rec [1]) (#[.lam `n nat mo .default, ← mkLambdaFVars ys bs[2]!, sc, xs[ix]!] ++ ys))
  add v
  let (t, p) ← forallTelescope ty fun xs _ => do
    let st (k : Expr) : MetaM Expr := do
      let as := xs.set! ix k; return ← mkEq (mkAppN (mkConst n) as) (body.beta as)
    let nat := mkConst ``Nat
    let mo ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (← st k)
    let rf (k : Expr) : MetaM Expr := mkEqRefl (mkAppN (mkConst n) (xs.set! ix k))
    let sc ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (← rf (mkApp (mkConst ``Nat.succ) k))
    return (← mkForallFVars xs (← st xs[ix]!), ← mkLambdaFVars xs (mkAppN (.const ``Nat.casesOn [0]) #[mo, xs[ix]!, ← rf (mkConst ``Nat.zero), sc]))
  thm en t p
  return en

/-- the values of an enum's type, or of a type with fields, in `e` that are no constructor, `if` or `match`: variables, calls, fields of these -/
def atoms (ns : Name) (e : Expr) : MetaM (Array Expr) := do
  let seen ← IO.mkRef (#[] : Array Expr); let env ← getEnv
  e.forEach' fun s => do
    unless s.hasLooseBVars || s.isSort do
      let h := s.getAppFn
      -- calls of the program's defs and fields (`casesOn` and the constructors have the enum's name first)
      if s.isFVar || (h.isConst && ns.isPrefixOf ((privateToUserName? h.constName!).getD h.constName!) && !isSparse h.constName! && !isCasesOnRecursor env h.constName! && !isMatcherCore env h.constName!) then
        let t ← inferType s
        if let some I ← (do if let some I ← isEnum ns t then return some I else return (← isSum ns t).map (·.1)) then
          unless I.ctors.contains (h.constName?.getD .anonymous) || (← seen.get).contains s do seen.modify (·.push s)
    return true
  seen.get

/-- `e : t` and the values inside it that have a constructor: its fields, the fields of these -/
partial def inside (ns : Name) (t e : Expr) : MetaM (Array Expr) := do
  let here := if (← isEnum ns t).isSome || (← isSum ns t).isSome then #[e] else #[]
  let some ps ← partsOf ns t e | return here
  return (← ps.mapM fun (t, p) => inside ns t p).foldl (· ++ ·) here

structure Rules where
  enums : List String        -- of `rules`
  covers : List (Expr × Name)
  calls : List String := []  -- `enc (g x ..) = low.g (enc x) ..`, for each part of the result
  helps : List String := []  -- `low.h xs = body` for the defs that only nano's table has

/-- runs `tac` on the goal `st`; the proof, or what is left -/
def byTac (st : Expr) (tac : String) : MetaM (Except MessageData Expr) := do
  let g ← mkFreshExprMVar st
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | throwError "nano_prove: tactic syntax {tac}"
  let s0 ← saveState
  tryCatchRuntimeEx (handler := fun e => do s0.restore; return .error e.toMessageData) do
    let (gs, _) ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 200000 * 1000, maxRecDepth := 100000 }) <| Elab.withEnableInfoTree false <| Elab.runTactic g.mvarId! stx      -- no info trees: Lean's linters would take seconds on them
    let pf := (← instantiateMVars g).replaceLevel fun | .mvar _ => some 1 | _ => none
    if let g' :: _ := gs then let w ← addMessageContextFull m!"{g'}"; s0.restore; return .error w
    if pf.hasSorry || pf.hasExprMVar then s0.restore; return .error "a hole in the proof"
    return .ok pf

/-! `x`: the number of a constructor, `d`: the constructor of a number -/
theorem eqNum {A : Type} (x : A → Nat) (d : Nat → A) (hd : ∀ a, d (x a) = a) (hb : ∀ a, x a < 2 ^ 64) (a b : A) :
    (a = b) = (UInt64.ofNat (x a) = UInt64.ofNat (x b)) := by
  refine propext ⟨fun h => h ▸ rfl, fun h => ?_⟩
  have h := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat_of_lt' (hb a), UInt64.toNat_ofNat_of_lt' (hb b)] at h
  rw [← hd a, ← hd b, h]
theorem beqDec {A : Type} (i : DecidableEq A) (a b : A) : (@BEq.beq A (@instBEqOfDecidableEq A i) a b = true) = (a = b) := by simp
theorem beqNum {A : Type} (i : BEq A) (x : A → Nat) (d : Nat → A) (hd : ∀ a, d (x a) = a) (h : ∀ a b, i.beq a b = (x a == x b)) (a b : A) : (i.beq a b = true) = (a = b) := by
  rw [h]; refine propext ⟨fun e => ?_, fun e => by simp [e]⟩
  rw [← hd a, ← hd b, beq_iff_eq.mp e]
theorem bneNum {A : Type} (i : BEq A) (p : Prop) (a b : A) (h : (i.beq a b = true) = p) : ((a != b) = true) = ¬ p := by
  rw [← h]; cases e : i.beq a b <;> simp [bne, BEq.beq, e]

/-- `=`, `==`, `!=` on the enum `C`, for the instances of `BEq C` in the program: the same test on the numbers -/
def eqRules (ns C : Name) (bodies : List Expr) : MetaM (List String) := do
  let CE := mkConst C; let enc (e : Expr) := mkApp (mkConst (encN ns CE)) e
  let used := bodies.any fun b => (b.find? fun e => (e.isAppOf ``Eq || e.isAppOf ``Ne || e.isAppOf ``BEq.beq || e.isAppOf ``bne) && e.getAppNumArgs ≥ 1 && e.getAppArgs[0]! == CE).isSome
  unless used do return []
  let seen ← IO.mkRef (#[] : Array Expr)
  for b in bodies do b.forEach' fun e => do
    if (e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``bne 4) && e.getAppArgs[0]! == CE then
      let i := e.getAppArgs[1]!
      if i.hasLooseBVars || i.hasFVar then throwError "nano_prove: an instance of `BEq {C}` that is not closed: {i}"
      unless (← seen.get).contains i do seen.modify (·.push i)
    return true
  let mut out := ["and_t", "or_t", "not_t", "dec_t", "ne_"].map ("TermCheck." ++ ·)      -- to reach a test inside `&&`, `!`, `≠`
  let add (s : String) (st : Expr → Expr → MetaM Expr) (tac : String) : MetaM String := do
    let st ← withLocalDeclD `a CE fun a => withLocalDeclD `b CE fun b => do mkForallFVars #[a, b] (← st a b)
    let p ← match ← byTac st tac with
      | .ok p => pure p
      | .error w => throwError "nano_prove: `{s}` on `{C}` is not shown to be the test on the numbers: {w}"
    let n := Name.str (ns ++ `nano.low) s!"{C.getString!}_{s}"; thm n st p
    return s!"_root_.{n}"
  let nums (a b : Expr) := mkEq (enc a) (enc b)
  let cs := (← getConstInfoInduct C).ctors.map (s!"_root_.{·}")
  let x := s!"_root_.{C}.ctorIdx (fun n => [{", ".intercalate cs}].getD n {cs.head!}) (by intro a; cases a <;> rfl)"
  let e ← add "eq" (fun a b => do mkEq (← mkEq a b) (← nums a b)) s!"exact ProofGen.Enums.eqNum {x} (by intro a; cases a <;> decide)"
  out := e :: out
  for (i, k) in (← seen.get).toList.zipIdx do
    let q ← add s!"beq{k}" (fun a b => do mkEq (← mkEq (mkApp4 (mkConst ``BEq.beq [0]) CE i a b) (mkConst ``Bool.true)) (← nums a b))
      s!"(intro a b; refine Eq.trans ?_ ({e} a b); first | exact ProofGen.Enums.beqDec _ a b | exact ProofGen.Enums.beqNum _ {x} (fun _ _ => rfl) a b)"
    let q' ← add s!"bne{k}" (fun a b => do mkEq (← mkEq (mkApp4 (mkConst ``bne [0]) CE i a b) (mkConst ``Bool.true)) (mkNot (← nums a b)))
      s!"(intro a b; exact ProofGen.Enums.bneNum _ _ a b ({q} a b))"
    out := q :: q' :: out
  return out

/-- what holds of the enum values in the user's term `b` (every value is a constructor; a `Bool` as a condition is the test on its number): theorems applied to each.  `calls`: also
for a call whose last argument is no variable -/
def facts (ns : Name) (R : Rules) (b : Expr) (calls : Bool := false) : MetaM (Array Expr × Array Expr) := do
  let mut cov := #[]; let mut bt := #[]
  for a in (← (← atoms ns b).mapM fun a => do inside ns (← inferType a) a).flatten do
    if (← inferType a).isConstOf ``Bool && (a.isFVar || a.getAppFn.isConst && a.isApp && (calls || !a.getAppArgs.back!.getAppFn.isConst)) then bt := bt.push (mkApp (mkConst ``eB_t) a)
    let some c := R.covers.lookup (← inferType a) | continue
    cov := cov.push (mkApp (mkConst c) a)
  return (cov, bt)

/-- `∀ xs, enc (f xs) = low.f (enc xs)`, and its parts as rules -/
def equal (r : Rd) (R : Rules) (f n en : Name) (s : String) : M Rules := do
  let ns := r.ns
  let some (_, x) := r.given.lookup s | throwError "nano_prove: {s}"
  let nano := toE r x
  let ci ← getConstInfo f
  if (Compiler.getImplementedBy? (← getEnv) f).isSome || isExtern (← getEnv) f then err m!"`{s}` has `implemented_by` or `extern`: Lean runs other code than its definition"
  let rec unf (e : Expr) : M Expr := do
    Core.transform (m := M) e (post := fun e => do
      if let some e := charLit e then return .done e
      if let some _ ← litStep e true then return .done e
      let h := e.getAppFn
      if let some c := h.constName? then if e.isApp && (← isMatcher c) then return .visit ((← instantiateValueLevelParams (← getConstInfo c) h.constLevels!).beta e.getAppArgs).hbeta
      return .done e)
  let (fb, q) ← match ← getUnfoldEqnFor? f (nonRec := false) with
    | none => pure (ci.value!, none)
    | some q => do
      let v ← forallTelescope (← getConstInfo q).type fun xs t => do
        let some (_, _, rhs) := t.eq? | err m!"eq_def of {f}"
        mkLambdaFVars xs rhs
      pure (v, some q)
  let strip (e : Expr) : M Expr := do Core.transform (← instantiateMVars e) (post := fun e => return .done e.consumeMData)
  let isLoop := nano.getUsedConstants.contains n
  -- `enc (f as) = low.f (enc as)`, with the rules `hyps` (local names) for the calls of the loop itself
  let side (as : Array Expr) (Rt : Expr) (hyps : List String) : M Expr := do
    let hole ← withLocalDeclD `r Rt fun z => do mkLambdaFVars #[z] (← encU ns Rt z)
    let c := mkAppN (mkConst f) as
    let b ← zetaReduce (← strip (← Core.betaReduce (← unf (← Core.betaReduce (fb.beta as)))))
    let bs ← as.mapM fun a => do encU ns (← inferType a) a
    let rhs ← strip (nano.beta bs)
    -- every enum value in the user's term is a constructor
    let b' ← Core.transform b (post := fun e => do
      if e.isAppOfArity ``Nat.casesOn 4 then      -- in a loop: the arm of `0` or `k + 1`, so that the calls of the loop itself are seen too
        let as := e.getAppArgs
        if as[1]!.isConstOf ``Nat.zero then return .visit as[2]!
        if as[1]!.isAppOfArity ``Nat.succ 1 then return .visit (as[3]!.beta #[as[1]!.appArg!])
      -- a pattern on a structure of the user: the fields
      if let .const (.str T "casesOn") _ := e.getAppFn then
        if ns.isPrefixOf T && isStructure (← getEnv) T && e.getAppNumArgs == 3 then
          let as := e.getAppArgs
          return .visit (as[2]!.beta ((getStructureFields (← getEnv) T).map fun f => mkApp (mkConst (T ++ f)) as[1]!))
      if e.isAppOf ``Prod.casesOn && e.getAppNumArgs == 5 then return .visit ((e.getAppArgs[4]!).beta #[← fstE e.getAppArgs[3]!, ← sndE e.getAppArgs[3]!]) else return .done e)
    let (cov, bt) ← facts ns R b'
    let goal ← mkEq (← mkAppM ``Trial.E #[hole, b]) rhs
    let goal ← cov.foldrM (init := goal) fun h g => do mkArrow (← inferType h) g
    let hyps := hyps ++ (List.range bt.size).map (s!"bt{·}") ++ (if R.covers.any (·.1.isConstOf ``Bool) then boolRules else [])
    let lits := ((← get).unf.toList.filterMap fun (k, n) => if k.appArg! == toExpr true then some s!"↓_root_.{n}" else none) ++ (if consIn b then putRules else [])
    let j := ", ".intercalate
    let tac := s!"((try simp only [{j (lits ++ ["↓Trial.lit_if", "↓Trial.E_lit", "Trial.E_ite", "Trial.E_dite", "Trial.E_nat", "Trial.E_natR", "Trial.E_prod"] ++ R.enums)}]) <;> " ++
      s!"(try dsimp only [{j (r.etas ++ ["Trial.E", "Trial.prod_casesOn"])}]) <;> " ++
      s!"(try simp only [{j (hyps ++ R.calls ++ R.helps ++ R.enums ++ r.fields ++ ["↓Trial.fst_lit", "↓Trial.snd_lit", "Trial.fst_ite", "Trial.snd_ite", "Trial.fst_dite", "Trial.snd_dite", "Trial.prod_casesOn", "Prod.eta"])}]) <;> " ++
      "enum_close)"
    -- for a variable or a field `b : Bool`: `(b = true) = (1 = enc b)`, as hypotheses
    let pf ← withLocalDeclsD ((← bt.mapM fun h => inferType h).zipIdx.map fun (t, i) => (Name.mkSimple s!"bt{i}", fun _ => pure t)) fun hs => do
      let .ok pf := ← (byTac goal tac : MetaM _) | do
        let .error w := ← (byTac goal (tac.replace "enum_close" "enum_open") : MetaM _) | err m!"`{s}`"
        err m!"`{s}`: nano's front end reads a term that is not shown equal to Lean's (no theorem); what is left to show:\n{w}"
      mkLambdaFVars hs pf
    let pf := pf.beta bt
    let h := mkAppN pf cov
    -- `enc (f as) = enc body = E enc body = nano's body = low.f (enc as)`
    let h0 ← match q with | some q => pure (mkAppN (mkConst q) as) | none => pure (((← unfoldEq c).map (·.2)).getD (mkApp2 (mkConst ``Eq.refl [1]) Rt c))
    let h0 ← mkEqTrans (← mkAppM ``congrArg #[hole, h0]) (← mkAppM ``Trial.E_rfl #[hole, b])
    mkEqTrans (← mkEqTrans h0 h) (← mkEqSymm (mkAppN (mkConst en) bs))
  let stmt (as : Array Expr) (Rt : Expr) : MetaM Expr := do
    mkEq (← encU ns Rt (mkAppN (mkConst f) as)) (mkAppN (mkConst n) (← as.mapM fun a => do encU ns (← inferType a) a))
  -- the parts of a proof `h` of `stmt as`
  let parts (as : Array Expr) (Rt h : Expr) : MetaM (Array (Expr × Expr)) := do
    let lowA := mkAppN (mkConst n) (← as.mapM fun a => do encU ns (← inferType a) a)
    let ls ← withLocalDeclD `v (← lowT ns Rt) fun v => do
      (← leaves ns Rt (mkAppN (mkConst f) as) v).mapM fun (u, p) => return (u, ← mkLambdaFVars #[v] p)
    let out ← ls.mapM fun (u, p) => do
      let st ← mkEq u (p.beta #[lowA])
      return (st, mkApp2 (mkConst ``id [0]) st (← mkCongrArg p h))
    -- a part of type `Bool` as a condition
    let bs ← (ls.zip out).filterMapM fun ((u, p), (_, q)) => do
      unless u.isAppOfArity ``encBool 1 do return none
      let one ← withLocalDeclD `w U fun w => do mkLambdaFVars #[w] (← mkEq (kE 1) w)
      let st ← mkEq (← mkEq u.appArg! (mkConst ``Bool.true)) (← mkEq (kE 1) (p.beta #[lowA]))
      return some (st, mkApp2 (mkConst ``id [0]) st (← mkEqTrans (mkApp (mkConst ``eB_t) u.appArg!) (← mkCongrArg one q)))
    return out ++ bs
  let (st, pf) ← forallTelescope ci.type fun xs Rt => do
    if !isLoop then return (← mkForallFVars xs (← stmt xs Rt), ← mkLambdaFVars xs (← side xs Rt []))
    let some ix := ← counter nano xs.size | err m!"`{s}`: no counter"
    let ys := xs.eraseIdxIfInBounds ix; let nat := mkConst ``Nat
    let at' (k : Expr) := xs.set! ix k
    let mo ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (← mkForallFVars ys (← stmt (at' k) Rt))
    let hz ← mkLambdaFVars ys (← side (at' (mkConst ``Nat.zero)) Rt [])
    let hs ← withLocalDeclD `k nat fun k => withLocalDeclD `ih (mo.beta #[k]) fun ih => do
      -- the parts of `ih` as hypotheses
      let ps ← parts (at' k) Rt (mkAppN ih ys)
      let hyT ← ps.mapM fun (st, _) => mkForallFVars ys st
      let hyP ← ps.mapM fun (_, p) => mkLambdaFVars ys p
      let body ← withLocalDeclsD (hyT.zipIdx.map fun (t, i) => (Name.mkSimple s!"ih{i}", fun _ => pure t)) fun hs => do
        mkLambdaFVars hs (← side (at' (mkApp (mkConst ``Nat.succ) k)) Rt ((List.range hs.size).map fun i => s!"ih{i}"))
      mkLambdaFVars (#[k, ih] ++ ys) (mkAppN body hyP)
    return (← mkForallFVars xs (← stmt xs Rt), ← mkLambdaFVars xs (mkAppN (mkConst ``Nat.rec [0]) (#[mo, hz, hs, xs[ix]!] ++ ys)))
  let pn := ns ++ `nano.low ++ Name.mkSimple s!"\"is_{s}"
  thm pn st pf
  let ps ← forallTelescope ci.type fun xs Rt => do
    (← parts xs Rt (mkAppN (mkConst pn) xs)).mapM fun (t, p) => return (← mkForallFVars xs t, ← mkLambdaFVars xs p)
  let mut calls := R.calls
  for ((t, p), i) in ps.zipIdx do
    let c := pn.appendAfter s!"_{i}"; thm c t p; calls := s!"_root_.{c}" :: calls
  return { R with calls }
end Enums

/-! ## checked mode, a program that takes a list of bytes apart or builds one (plan and rules: Testing/notes/PROOF_LISTS.md, ListRules.lean)
nano's def has a count, a list and an index for a list that is taken apart, and one more list, the output so far, if it builds. `low.f` is nano's own function (as with enums), and
  `low.f n x i a o = o ++ f (bytes n x i) a`      for all arguments, by induction for a loop; `cut x` for a list that stays whole.
At the end `low.m x = m (cut x)`; `cut x = x` for the inputs of a run (`Trial.small`). -/
namespace Lists
def L8 : Expr := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
/-- a list is taken apart, or built with `::` or `++` -/
def used (e : Expr) : Bool := (e.find? fun e => e.isAppOf ``List.casesOn || e.isAppOf ``List.cons || (e.isAppOf ``HAppend.hAppend && e.getAppArgs[0]! == L8)).isSome
/-- nano's own copy loops, as functions of the user -/
def ownDefs : List (String × Name) := [("%k", ``Trial.copy), ("%l", ``Trial.copy), ("%a", ``Trial.same), ("%j", ``Trial.same),
  ("\"b", ``Trial.tb), ("\"w", ``Trial.tw), ("\"i", ``Trial.ti)]
/-- nano's constant texts: `low.tx k` is the text with the number `k` (the last one also for every larger number, as in nano's `"p`) -/
def addTexts (ns : Name) (src : List UInt8) : MetaM (List String) := do
  let some ts := (ExprSpec.lexN src).bind fun w => StrSpec.texts (w.length + 1) w | throwError "nano_prove: the texts of the program"
  let ss ← ts.mapM fun w => do
    let some s := String.fromUTF8? (ByteArray.mk (w.map UInt64.toUInt8).toArray) | throwError "nano_prove: a text that is no UTF-8"
    return s
  let S := mkConst ``String; let tx := ns ++ `nano.low ++ `«"tx»; let n := ss.length
  let v ← withLocalDeclD `k U fun k => do
    mkLambdaFVars #[k] (← (List.range (n - 1)).foldrM (init := mkStrLit ss[n - 1]!) fun i e => do mkAppOptM ``ite #[S, ← mkEq (Enums.kE i) k, none, mkStrLit ss[i]!, e])
  addDecl (.defnDecl { name := tx, levelParams := [], type := ← mkArrow U S, value := v, hints := .regular 1, safety := .safe })
  let (st, p) ← withLocalDeclD `k U fun k => do return (← mkForallFVars #[k] (← mkEq (mkApp (mkConst tx) k) (v.beta #[k])), ← mkLambdaFVars #[k] (← mkEqRefl (mkApp (mkConst tx) k)))
  Enums.thm (tx.appendAfter "_eq") st p
  let mut out := []
  for i in [0:n] do
    let st ← mkEq (mkApp (mkConst tx) (Enums.kE i)) (mkStrLit ss[i]!); let c := tx.appendAfter s!"_{i}"
    let .ok p ← Enums.byTac st s!"decide +kernel" | throwError "nano_prove: text {i}"
    Enums.thm c st p; out := s!"_root_.{c}" :: out
  for (l, k) in [``Trial.E_ite, ``Trial.E_dite].zipIdx do
    let h := mkApp3 (mkConst l) U S (mkConst tx)
    let st ← Core.transform (← inferType h) (pre := fun e => return if e.isAppOfArity ``Trial.E 4 then .visit (mkApp (mkConst tx) e.appArg!) else .continue)
    let c := tx.appendAfter s!"_if{k}"; Enums.thm c st h; out := s!"_root_.{c}" :: out
  return out
/-- `low."p o k = puts o (low.tx k)` -/
def textP (ns : Name) (calls : List String) : MetaM (List String) := do
  let tx := ns ++ `nano.low ++ `«"tx»
  let pn := ns ++ `nano.low ++ Name.mkSimple "\"p"; let c := tx.appendAfter "_p"
  let st ← withLocalDeclD `o L8 fun o => withLocalDeclD `k U fun k => do mkForallFVars #[o, k] (← mkEq (mkApp2 (mkConst pn) o k) (mkApp2 (mkConst ``puts) o (mkApp (mkConst tx) k)))
  match ← Enums.byTac st (s!"(intro o k; rw [_root_.{pn.appendAfter "_eq"}]; simp only [{", ".intercalate calls}, Trial.tw, List.append_assoc, _root_.{tx.appendAfter "_eq"}]; (repeat' split) <;> " ++
      "(first | (exfalso; simp_all; done) | (refine Eq.trans ?_ (Trial.puts_app o _).symm; first | exact congrArg (o ++ ·) (by decide +kernel) | exact (List.append_nil o).symm | rfl)))") with
  | .ok p => Enums.thm c st p
  | .error e => throwError "nano_prove: nano's texts are not shown to be the program's: {e}"
  return [s!"_root_.{c}"]
def listRules : List String := ["Trial.bytes_zero", "Trial.bytes_succ", "Trial.cut_def", "Trial.rd8", "Trial.len_cut", "Trial.len'_cut", "Trial.rd_cut", "Trial.cut_cut", "Trial.copy_id", "Trial.same_id", "Trial.ti_id", "Trial.puts_app",
  "Trial.lit8", "Trial.app_ite", "Trial.ite_app", "put", "List.append_assoc", "List.cons_append", "List.nil_append", "List.append_nil",
  "Trial.cut_small", "List.length_cons", "List.length_nil", "Nat.reduceAdd", "Nat.reducePow", "Nat.reduceLT"]      -- `cut [a, b] = [a, b]`
/-- which of `k` lists that stay whole are read through `cut`: all; all but one (nano hands it on as it is); none; only one -/
def cuts (k : Nat) : List (List Bool) :=
  let one (b : Bool) := (List.range k).map fun i => (List.range k).map fun j => if i == j then b else !b
  (List.replicate k true :: (if k < 2 then [] else one false) ++ (if k == 0 then [] else [List.replicate k false]) ++ (if k < 3 then [] else one true)).eraseDups

/-- all terms in `e`, each once -/
def subterms (e : Expr) : Array Expr := Id.run do
  let mut out := #[]; let mut todo := #[e]; let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e; out := out.push e
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t x b _ => todo := ((todo.push t).push x).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out
/-- the arms of a `casesOn` whose value is known, projections, and applied functions -/
partial def step (e : Expr) : Expr := Id.run do
  let as := e.getAppArgs
  if e.isAppOf ``Nat.casesOn && as.size ≥ 4 then
    let k := as[1]!; let more := as.extract 4 as.size
    if k.isConstOf ``Nat.zero then return step (mkAppN as[2]! more).headBeta
    if k.isAppOfArity ``Nat.succ 1 then return step (mkAppN (as[3]!.beta #[k.appArg!]) more).headBeta
  if e.isAppOf ``List.casesOn && as.size ≥ 5 then
    let l := as[2]!; let more := as.extract 5 as.size
    if l.isAppOfArity ``List.nil 1 then return step (mkAppN as[3]! more).headBeta
    if l.isAppOfArity ``List.cons 3 then return step (mkAppN (as[4]!.beta #[l.appFn!.appArg!, l.appArg!]) more).headBeta
  return e.headBeta

/-- `∀ vs, low.f .. = o ++ enc (f ..)` (without `o` if the def does not build), as the theorem `low.is_f`; the rules it gives.  `cs`: which lists are read through `cut`.
An argument that is an enum or has one is the user's (nano's is `enc` of it); a structure without enums is nano's pairs (the user's is `dec` of them); the lists are nano's -/
def equalAt (cs : List Bool) (r : Rd) (R : Enums.Rules) (f n en : Name) (s : String) : M (List String) := do
  let some (t, x) := r.given.lookup s | throwError "nano_prove: {s}"
  let ns := r.ns; let nano := toE r x; let ci ← getConstInfo f
  if (Compiler.getImplementedBy? (← getEnv) f).isSome || isExtern (← getEnv) f then err m!"`{s}` has `implemented_by` or `extern`: Lean runs other code than its definition"
  let unf (e : Expr) : M Expr := Core.transform (m := M) e (post := fun e => do
    if let some e := charLit e then return .done e
    if let some _ ← litStep e true then return .done e
    let h := e.getAppFn
    if let some c := h.constName? then if e.isApp && (← isMatcher c) then return .visit ((← instantiateValueLevelParams (← getConstInfo c) h.constLevels!).beta e.getAppArgs).hbeta
    return .done (step e))
  let (fb, q) ← match ← getUnfoldEqnFor? f (nonRec := false) with
    | none => pure (ci.value!, none)
    | some q => do
      let v ← forallTelescope (← getConstInfo q).type fun xs t => do
        let some (_, _, rhs) := t.eq? | err m!"eq_def of {f}"
        mkLambdaFVars xs rhs
      pure (v, some q)
  let strip (e : Expr) : M Expr := do Core.transform (← instantiateMVars e) (post := fun e => return .done e.consumeMData)
  let pn := ns ++ `nano.low ++ Name.mkSimple s!"\"is_{ascii s}"
  let rich := !R.enums.isEmpty || !r.etas.isEmpty
  forallTelescope (toE r t) fun ps _ => forallTelescope ci.type fun xs Rt => do
    -- `as`: the user's arguments, `qs`: nano's, both over the variables `vs` (nano's parameters, but the user's own for an enum)
    let ty (i : Nat) : M Expr := do if h : i < ps.size then whnfR (← inferType ps[i]) else return .bvar 0
    let mut as := #[]; let mut vs := ps; let mut qs := ps; let mut us := #[]; let mut i := 0; let mut cs := cs
    for x in xs do
      let T ← whnfR (← inferType x)
      if T == L8 && (← ty i).isConstOf ``Nat && (← ty (i + 1)) == L8 && (← ty (i + 2)) == U then
        as := as.push (mkApp3 (mkConst ``Trial.bytes) ps[i]! ps[i + 1]! ps[i + 2]!); i := i + 3
      else
        let some p := ps[i]? | err m!"`{s}`: nano's parameters are not the user's"
        if T == L8 && (← ty i) == L8 then
          as := as.push (if cs.headD true then mkApp (mkConst ``Trial.cut) p else p); cs := cs.tail
        else if T.isConstOf ``String && (← ty i) == U then as := as.push (mkApp (mkConst (ns ++ `nano.low ++ `«"tx»)) p)
        else if T == (← ty i) then as := as.push p
        else if (← lowT ns T) == (← ty i) then as := as.push (← decL ns T p)
        else
          unless (← Enums.lowT ns T) == (← ty i) do err m!"`{s}`: a parameter of type {T}: not supported together with lists"
          let e ← Enums.encU ns T x
          as := as.push x; vs := vs.set! i x; qs := qs.set! i e; us := us.push (i, T)
        i := i + 1
    let Rt ← whnfR Rt
    let out := i + 1 == ps.size && Rt == L8
    unless out || i == ps.size do err m!"`{s}`: nano's parameters are not the user's"
    let app (a b : Expr) := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) L8 L8 L8 (mkApp2 (mkConst ``instHAppendOfAppend [0]) L8 (mkApp (mkConst ``List.instAppend [0]) (mkConst ``UInt8))) a b
    let text := Rt.isConstOf ``String; let post (e : Expr) := if text then mkApp (mkConst (ns ++ `nano.low ++ `«"tx»)) e else e
    let hole ← withLocalDeclD `r Rt fun z => do mkLambdaFVars (vs.push z) (← (if out then pure (app vs.back! z) else if text then pure z else Enums.encU ns Rt z))
    let at' (e : Expr) (ws : Array Expr) := e.replaceFVars vs ws
    let stmt (ws : Array Expr) : MetaM Expr := do mkEq (post (mkAppN (mkConst n) (qs.map (at' · ws)))) (hole.beta (ws.push (mkAppN (mkConst f) (as.map (at' · ws)))))
    let R0 ← if text then pure Rt else Enums.lowT ns Rt
    -- `low.f qs = nano's body = hole (the user's body) = hole (f as)`
    let side (ws : Array Expr) (hyps : List String) : M Expr := do
      let bs ← as.mapM fun a => do
        let a := at' a ws
        if a.isAppOfArity ``Trial.bytes 3 then
          let k := a.getAppArgs[0]!; let xi := #[a.getAppArgs[1]!, a.getAppArgs[2]!]
          let l := if k.isConstOf ``Nat.zero then some (mkAppN (mkConst ``Trial.bytes_zero) xi) else if k.isAppOfArity ``Nat.succ 1 then some (mkAppN (mkConst ``Trial.bytes_succ) (#[k.appArg!] ++ xi)) else none
          if let some h := l then return ((← instantiateMVars (← inferType h)).eq?.get!).2.2
        return a
      let ms := qs.map (at' · ws)
      let b ← zetaReduce (← strip (← unf (← Core.betaReduce (fb.beta bs))))
      let nb ← zetaReduce (← strip (← unf (← Core.betaReduce (nano.beta ms))))
      let ho := (hole.beta ws).headBeta
      let (cov, bt) ← Enums.facts ns R b true
      -- a computed `Bool` as an argument of a def of the program: by its two values
      -- (a call that gives a `Bool`: for all arguments, since its arguments are rewritten first)
      let bt ← bt.mapM fun h => do
        let c := h.appArg!; if c.isFVar || !c.getAppFn.isConst then return h
        forallTelescope (← inferType c.getAppFn) fun xs _ => do mkLambdaFVars xs (.app h.appFn! (mkAppN c.getAppFn xs))
      let nb0 := bt.size
      let bt := bt ++ (← (subterms b).filterMapM fun e => do
        let some c := e.getAppFn.constName? | return none
        if !ns.isPrefixOf ((privateToUserName? c).getD c) || e.hasLooseBVars then return none
        for (a, j) in e.getAppArgs.zipIdx do
          unless a.isFVar || a.getAppFn.isConstOf ``Bool.true || a.getAppFn.isConstOf ``Bool.false || a.isAppOf ``ite do
            if (← whnfR (← inferType a)).isConstOf ``Bool then
              let F ← withLocalDeclD `z (mkConst ``Bool) fun z => mkLambdaFVars #[z] (mkAppN e.getAppFn (e.getAppArgs.set! j z))
              return some (mkApp3 (mkConst ``Trial.arg_bool) (← inferType e) F a)
        return none)
      let goal ← mkEq (post nb) (← (if rich then mkAppM ``Trial.E #[ho, b] else pure (ho.beta #[b])))
      let goal ← cov.foldrM (init := goal) fun h g => do mkArrow (← inferType h) g
      let lits := ((← get).unf.toList.filterMap fun (k, n) => if k.appArg! == toExpr true then some s!"↓_root_.{n}" else none)
      let j := ", ".intercalate
      let es := ["↓Trial.lit_if", "↓Trial.E_lit", "Trial.E_ite", "Trial.E_dite", "Trial.E_nat", "Trial.E_natR", "Trial.E_prod"]
      let hyps := hyps ++ (List.range bt.size).map (fun i => if i < nb0 then s!"bt{i}" else s!"↓bt{i}") ++ (if R.covers.any (·.1.isConstOf ``Bool) then boolRules else [])
      let pre := if !rich then s!"(try simp only [{j (lits ++ ["↓Trial.lit_if"] ++ hyps ++ R.calls ++ listRules)}])" else
        s!"((try simp only [{j (lits ++ es ++ R.enums)}]) <;> (try dsimp only [{j (r.etas ++ ["Trial.E", "Trial.prod_casesOn"])}]) <;> " ++
        s!"(try simp only [{j (hyps ++ R.calls ++ R.enums ++ r.fields ++ ["↓Trial.fst_lit", "↓Trial.snd_lit", "Trial.fst_ite", "Trial.snd_ite", "Trial.fst_dite", "Trial.snd_dite", "Trial.prod_casesOn", "Prod.eta"] ++ listRules)}]))"
      let pf ← withLocalDeclsD ((← bt.mapM fun h => do Core.betaReduce (← inferType h)).zipIdx.map fun (t, i) => (Name.mkSimple s!"bt{i}", fun _ => pure t)) fun hs => do
        let mut found := none
        -- the tests first, by `dsimp` with their `Decidable` too: `simp` would leave that with the old test, and no rule for `if` would match
        let pre := "(try dsimp (config := { instances := true }) only [put, List.nil_append, List.cons_append]) <;> " ++ pre
        for tac in if rich then ["enum_close"] else ["with_reducible rfl", "term_rules", "term_split"] do
          if let .ok p := ← (Enums.byTac goal s!"({pre} <;> {tac})" : MetaM _) then found := some p; break
        let some pf := found | do
          let w := match ← (Enums.byTac goal s!"({pre} <;> (try term_rules))" : MetaM _) with | .error e => e | .ok _ => m!"nothing"
          err m!"`{s}`: nano's front end reads a term that is not shown equal to Lean's (no theorem); what is left to show:\n{w}"
        mkLambdaFVars hs pf
      let pf := mkAppN (pf.beta bt) cov
      let fa := mkAppN (mkConst f) bs
      let hf := match q with | some q => mkAppN (mkConst q) bs | none => mkApp2 (mkConst ``Eq.refl [1]) Rt fa
      let hf := mkApp6 (mkConst ``congrArg [1, 1]) Rt R0 fa b ho hf
      let lo := post (mkAppN (mkConst n) ms); let hb := ho.beta #[b]; let hfa := ho.beta #[fa]
      let e1 := mkApp6 (mkConst ``Eq.trans [1]) R0 lo (post nb) hb (← if text then mkCongrArg (mkConst (ns ++ `nano.low ++ `«"tx»)) (mkAppN (mkConst en) ms) else pure (mkAppN (mkConst en) ms)) pf
      return mkApp6 (mkConst ``Eq.trans [1]) R0 lo hb hfa e1 (mkApp4 (mkConst ``Eq.symm [1]) R0 hfa hb hf)
    -- the rules from `h ws : stmt ws`: for all variables, and with a constructor in the place of an enum's variable, where nano has its number; `at0`: the count is fixed
    let forms (at0 : Option (Nat × Expr)) (h : Array Expr → Expr) : MetaM (Array (Expr × Expr)) := do
      let base := match at0 with | some (i, k) => vs.set! i k | none => vs
      -- the constructors of each such type; the fields of one are new variables
      let cts ← us.mapM fun (_, T) => do
        if let some I ← Enums.isEnum ns T then return I.ctors.toArray.map fun c => (mkConst c, #[])
        if let some (I, _, fs) ← Enums.isSum ns T then return (Array.range fs.size).map fun c => (Enums.ctorE I T c, fs[c]!)
        return #[]
      withLocalDeclsD ((cts.flatten.flatMap (·.2)).map fun F => (`w, fun _ => pure F)) fun nw => do
      let mut l := #[(base, at0.toList.map fun (i, _) => vs[i]!, #[])]; let mut at1 := 0
      for ((i, _), ct) in us.zip cts do
        let mut l' := l
        for (c, fs) in ct do
          let a := nw.extract at1 (at1 + fs.size); at1 := at1 + fs.size
          l' := l' ++ l.map fun (ws, d, u) => (ws.set! i (mkAppN c a), vs[i]! :: d, u ++ a)
        l := l'
      l.mapM fun (ws, d, u) => do
        let st ← Core.transform (← stmt ws) (post := fun e => do
          let some a := e.getAppArgs.back? | return .done e
          let some c := a.getAppFn.constName? | return .done e
          unless (← getConstInfo c).isCtor && e.getAppFn.isConst do return .done e
          let T ← whnfR (← inferType a)
          if let some I ← Enums.isEnum ns T then return .done (if e.isAppOfArity (Enums.encN ns T) 1 then Enums.kE (I.ctors.idxOf c) else e)
          let some (I, _, fs) ← Enums.isSum ns T | return .done e
          if e.isAppOfArity (Enums.encN ns T) 1 then return .done (Enums.kE (I.ctors.idxOf c))
          for i in [0:fs.size] do for k in [0:fs[i]!.size] do
            if e.isAppOfArity (Enums.getN ns T i k) 1 then return .done (← if I.ctors[i]! == c then pure a.getAppArgs[T.getAppNumArgs + k]! else Enums.dflt ns fs[i]![k]!)
          return .done e)
        let fr := vs.filter (!d.contains ·) ++ u
        return (← mkForallFVars fr st, ← mkLambdaFVars fr (h ws))
    -- `low.f .. (if p then a else b) ..`, and the same for `f`, with the `if` outside, for an argument that is an enum or has one
    let mut push := []
    for (iu, _) in us do
      for (c, ws, e) in [(pn.appendAfter s!"_n{iu}", ps, mkAppN (mkConst n) ps), (pn.appendAfter s!"_u{iu}", vs, mkAppN (mkConst f) as)] do
        let z := ws[iu]!; let h := mkApp3 (mkConst ``Trial.E_ite) (← inferType z) (← inferType e) (← mkLambdaFVars #[z] e)
        let st ← Core.transform (← inferType h) (pre := fun e => return if e.isAppOfArity ``Trial.E 4 then .visit (e.getAppArgs[2]!.beta #[e.appArg!]) else .continue)
        let fr := ws.filter (e.containsFVar ·.fvarId!) |>.erase z
        Enums.thm c (← mkForallFVars fr st) (← mkLambdaFVars fr h); push := s!"_root_.{c}" :: push
    let (st, pf) ← match ← Enums.counter nano ps.size with
      | none =>
        if nano.getUsedConstants.contains n then err m!"`{s}`: no counter"
        pure (← mkForallFVars vs (← stmt vs), ← mkLambdaFVars vs (← side vs push))
      | some ix =>       -- a loop, or a `match` on the count: by cases
        let ys := vs.eraseIdxIfInBounds ix; let nat := mkConst ``Nat; let atK (k : Expr) := vs.set! ix k
        let mo ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (← mkForallFVars ys (← stmt (atK k)))
        let hz ← mkLambdaFVars ys (← side (atK (mkConst ``Nat.zero)) push)
        let hs ← withLocalDeclD `k nat fun k => withLocalDeclD `ih (mo.beta #[k]) fun ih => do
          let fs ← forms (some (ix, k)) fun ws => mkAppN ih (ws.eraseIdxIfInBounds ix)
          let body ← withLocalDeclsD (fs.zipIdx.map fun ((t, _), i) => (Name.mkSimple s!"ih{i}", fun _ => pure t)) fun hs => do
            mkLambdaFVars hs (← side (atK (mkApp (mkConst ``Nat.succ) k)) (((List.range hs.size).map fun i => s!"ih{i}") ++ push))
          mkLambdaFVars (#[k, ih] ++ ys) (mkAppN body (fs.map (·.2)))
        pure (← mkForallFVars vs (← stmt vs), ← mkLambdaFVars vs (mkAppN (mkConst ``Nat.rec [0]) (#[mo, hz, hs, vs[ix]!] ++ ys)))
    Enums.thm pn st pf
    let mut out := push
    for ((t, p), k) in (← forms none (mkAppN (mkConst pn) ·)).zipIdx do
      let c := if k == 0 then pn else pn.appendAfter s!"_{k}"
      if k > 0 then Enums.thm c t p
      out := s!"_root_.{c}" :: out
    return out
def equal (r : Rd) (R : Enums.Rules) (f n en : Name) (s : String) : M (List String) := do
  let k ← forallTelescope (toE r (r.given.lookup s).get!.1) fun ps _ => return ps.size
  let k ← forallTelescope (← getConstInfo f).type fun xs _ => do return min k (← xs.filterM fun x => do return (← whnfR (← inferType x)) == L8).size
  let mut first := none
  for cs in if s == "m" then [[true]] else cuts k do
    let s0 ← get; let e0 ← getEnv
    try return ← equalAt cs r R f n en s
    catch e => set s0; setEnv e0; first := first.orElse fun _ => some e
  throw first.get!
end Lists

def runIn (nat gen : Bool) (ns : Name) (file : String) : TermElabM Unit := do
  let t0 ← IO.monoMsNow
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do   -- prove.sh has the time limit
    let env ← getEnv
    let mine := env.constants.map₂.toList.filterMap fun (n, ci) =>
      let u := (privateToUserName? n).getD n
      if ci.isDefinition && ns.isPrefixOf u && u != ns && !env.isProjectionFn n && (!gen || !u.isInternal) then some (n, u) else none
    let isM (u : Name) := match u with | .str _ "m" => true | _ => false
    let given ← if gen then pure [] else do
      match ExprSpec.emitXs (← IO.FS.readBinFile file).toList with
      | .ok o => pure o | .error w => throwError "nano_prove: nano's front end rejects the text: {w}"
    let mut names : List (Name × String) := []
    let etas ← if gen then pure [] else etaThms ns
    let fields ← if etas.isEmpty then pure [] else fieldThms ns
    -- a program with enums
    let mut enums := []
    unless gen do for (n, _) in env.constants.map₂.toList do if (← Enums.isEnum ns (mkConst n)).isSome || (← Enums.isSum ns (mkConst n)).isSome then enums := mkConst n :: enums
    -- `Bool` as a type of a def, a field or a `let`
    let isB (e : Expr) := (e.find? fun | .letE _ t _ _ _ => t.isConstOf ``Bool | _ => false).isSome
    unless gen do
      let tys := (env.constants.map₂.toList.filterMap fun (n, ci) => if ci.isCtor && ns.isPrefixOf n then some ci.type else none) ++ mine.map fun (n, _) => ((env.find? n).get!).type
      if tys.any (·.getUsedConstants.contains ``Bool) || mine.any fun (n, _) => (((env.find? n).get!).value?.map isB).getD false then
        enums := mkConst ``Bool :: enums
    -- every `Option T` in the types and bodies
    unless gen do
      let os ← IO.mkRef (#[] : Array Expr)
      for (n, ci) in env.constants.map₂.toList do
        if (ci.isCtor && ns.isPrefixOf n) || mine.any (·.1 == n) then
          for e in ci.type :: ci.value?.toList do e.forEach fun e => do if e.isAppOfArity ``Option 1 && !e.hasLooseBVars && !(← os.get).contains e then os.modify (·.push e)
      for e in ← os.get do if (← Enums.isSum ns e).isSome then enums := e :: enums
    let low (s : String) := ns ++ `nano.low ++ Name.mkSimple s
    let mut own := []; let mut meets := []
    let lists := !gen && !nat && (given.any (fun (s, _, _) => (Lists.ownDefs.lookup s).isSome) || mine.any fun (n, _) => (((env.find? n).get!).value?.map Lists.used).getD false)
    unless enums.isEmpty && !lists do
      for (s, _, _) in given do
        names := (low s, s) :: names; own := (low s, ← Enums.lowDef { ns, gen, given, names } s (low s)) :: own
        match mine.filter fun (_, u) => u.getString! == s with
        | [(n, _)] => meets := (s, some n) :: meets
        | [] => meets := (s, none) :: meets
        | l => throwError "nano_prove: {l.length} Lean defs for nano's `{s}`"
    if enums.isEmpty && !lists then for (s, _, _) in given do
      match mine.filter fun (_, u) => u.getString! == s with
      | [(n, _)] => names := (← lowDef ns n s, s) :: names
      -- a def that only nano's table has (a helper of its front end): it is its own meaning
      | [] => names := (← helper { ns, gen, given, names } s, s) :: names
      | l => throwError "nano_prove: {l.length} Lean defs for nano's `{s}`"
    let [(m, _)] := mine.filter fun (_, u) => isM u | throwError "nano_prove: one def `m` is needed"
    let L8 := mkApp (mkConst ``List [0]) (mkConst ``UInt8)
    unless ← isDefEq (← inferType (mkConst m)) (← mkArrow L8 L8) do throwError "nano_prove: `m` is not `List UInt8 → List UInt8`"
    let mut rd : Rd := { ns, gen, nat, etas, fields, given, own, names := if gen then [(m, "m"), (``Trial.lit64, "nano_lit")] else names }
    unless enums.isEmpty && !lists do
      let mut R : Enums.Rules := { enums := [], covers := [] }
      for t in enums do
        let (l, c) ← Enums.rules ns t
        let l := l ++ (← if t.isConstOf ``Bool || (← Enums.isSum ns t).isSome then pure [] else Enums.eqRules ns t.constName! (mine.filterMap fun (n, _) => ((env.find? n).get!).value?))
        R := { R with enums := l ++ R.enums, covers := (t, c) :: R.covers }
      let mut s0 : St := {}
      for (s, f) in meets.reverse do
        let f := if lists then f.orElse fun _ => Lists.ownDefs.lookup s else f
        if s == "\"b" then R := { R with calls := (← Lists.addTexts ns (← IO.FS.readBinFile file).toList) ++ R.calls }
        if s == "\"p" then R := { R with calls := (← Lists.textP ns R.calls) ++ R.calls }; continue
        match f with
        | none => if lists then R := { R with calls := s!"_root_.{(low s).appendAfter "_eq"}" :: R.calls } else R := { R with helps := s!"_root_.{(low s).appendAfter "_eq"}" :: R.helps }
        | some f =>
          if lists then
            let (l, s') ← ((Lists.equal rd R f (low s) ((low s).appendAfter "_eq") s).run rd).run { s0 with auxN := s0.auxN }; R := { R with calls := l ++ R.calls }; s0 := s'
          else let (R', s') ← ((Enums.equal rd R f (low s) ((low s).appendAfter "_eq") s).run rd).run { s0 with auxN := s0.auxN }; R := R'; s0 := s'
    let once (rd : Rd) (n0 : Nat) := (((if gen then need m else for (s, _, _) in given do
      for (n, s') in names do if s' == s then need n) : M Unit).run rd).run { auxN := n0 }
    let table (st : St) := libRows st.libs ++ st.outs.toList.map fun d => (d.name, d.ty.x, d.val.x)
    let addThm (n : Name) (t p : Expr) := if nat then addThm n (cap t) (cap p) else addThm n t p
    let mut ((), st) ← once rd 0
    unless ((table st).map (·.1)).Nodup do throwError "nano_prove: a def of the program has the name of a helper: {(table st).map (·.1)}"
    let mut bytes := []
    if gen then
      let text (st : St) : MetaM (Except (Option MessageData) String) := do
        let o := table st
        let some t0 := ExprSpec.decProg o | throwError "nano_prove: a term is outside nano's text"
        -- the readable text, if nano reads it as the same table; the plain one (names by depth) otherwise, and that is said
        let good (t : String) := match ExprSpec.emitXs t.toUTF8.toList with | .ok o' => o' == o | _ => false
        let t := (Names.prog o ((libRows st.libs).map (fun (_, _, x) => (ofX x).n) ++ st.outs.toList.map (·.val.n))).getD t0
        let t ← if good t || !good t0 then pure t else do IO.println "nano_prove: NOTE: the text has generated names"; pure t0
        IO.FS.writeFile (file ++ ".nano") t
        match ExprSpec.emitXs t.toUTF8.toList with
        | .error "num" => return .error none
        | .error w => return .error (some m!"nano_prove: nano's front end rejects the generated text: {w} (nano takes the first `List UInt8` parameter of a def as the program's input: a def that takes only another list, e.g. the output so far, must take the input before it; and the input itself cannot be a result)\n{t}")
        | .ok o' => return if o' == o then .ok t else .error (some m!"nano_prove: nano's front end reads the generated text as another table\n{t}")
      let mut tx ← text st
      for _ in [0:12] do
        if tx matches .ok _ then break
        let lv (n : String) := (rd.lvls.lookup n).getD 0
        let all := (table st).map (·.1)
        let bad ← if tx matches .error (some _) then pure all else pure (badDefs (ExprSpec.decProg (table st)).get!)
        let bad := if bad.isEmpty then all else bad
        if bad.all (lv · ≥ 3) then break
        rd := { rd with lvls := all.map fun n => (n, if bad.contains n then min 3 (lv n + 1) else lv n) }
        let ((), st') ← once rd st.auxN
        st := st'; tx ← text st
      match tx with
      | .ok t => bytes := t.toUTF8.toList
      | .error (some w) => throwError w
      | .error none => throwError "nano_prove: nano's front end rejects the generated text: num (defs {badDefs (ExprSpec.decProg (table st)).get!})\n{(ExprSpec.decProg (table st)).get!}"
    else
      unless given == table st do throwError "nano_prove: another table"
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
    -- with lists the program is shown to compute `m` of the input as nano reads it, `cut`
    let mcE := if lists then .lam `x L8 (mkApp mE (mkApp (mkConst ``Trial.cut) (.bvar 0))) .default else mE
    let evM ← withLocalDeclD `input L8 fun s => do
      let v := mkApp (mkConst ``ExprSpec.V.l) s
      let env := listE vT [v]
      let b0 := (T.bv 0).e
      let P := P rd
      let pf := mkAppN (mkConst (nn ++ `ev_m)) #[env, listE xT [b0], s,
        mkAppN (mkConst ``ExprSpec.EvL.cons) #[P, env, b0, listE xT [], v, listE vT [], bvP rd env 0 v, mkApp2 (mkConst ``ExprSpec.EvL.nil) P env]]
      let st := mkApp4 (mkConst ``ExprSpec.Ev) P env (mkConst ``ExprSpec.mainX) (mkApp (mkConst ``ExprSpec.V.l) (mcE.beta #[s]))
      let pf ← if lists then do
          let f ← withLocalDeclD `o L8 fun o => do mkLambdaFVars #[o] (mkApp4 (mkConst ``ExprSpec.Ev) P env (mkConst ``ExprSpec.mainX) (mkApp (mkConst ``ExprSpec.V.l) o))
          mkEqMP (← mkCongrArg f (mkApp (mkConst (ns ++ `nano.low ++ `«"is_m»)) s)) pf
        else if enums.isEmpty then pure pf else do
        let f ← withLocalDeclD `o L8 fun o => do mkLambdaFVars #[o] (mkApp4 (mkConst ``ExprSpec.Ev) P env (mkConst ``ExprSpec.mainX) (mkApp (mkConst ``ExprSpec.V.l) o))
        mkEqMP (← mkCongrArg f (← mkEqSymm (mkApp (mkConst (ns ++ `nano.low ++ `«"is_m»)) s))) pf
      return (← mkForallFVars #[s] st, ← mkLambdaFVars #[s] pf)
    addThm (nn ++ `computes) evM.1 evM.2
    let t2 ← IO.monoMsNow
    let srcN := nn ++ `src
    TextCheck.addSrc nn bytes
    let srcE := mkConst srcN; let tabE := mkConst (tableN rd)
    let concl := mkApp2 (mkConst ``Trial.CodeComputes) srcE mE
    let concl := if nat then mkApp2 (mkConst ``And) concl (mkApp2 (mkConst ``NatTrial.RightOrStops) srcE mE) else concl
    let errT := mkConst ``String
    let readT ← mkEq (mkApp (mkConst ``ExprSpec.emitXs) srcE)
      (mkApp3 (mkConst ``Except.ok [0, 0]) errT (mkApp (mkConst ``List [0]) row) tabE)
    let small' (c : Name) (h : Expr) := if lists then mkApp3 (mkConst c) srcE mE h else h
    let fin (h : Expr) := mkAppN (mkConst (if nat then ``NatTrial.both else ``Trial.codeComputes)) #[srcE, tabE, mcE, mkConst (nn ++ `computes), h] |> small' ``Trial.small
    -- NANO_TEXT=skip (the fuzzer): the check of the text is left as a hypothesis, which stays in the statement
    let reads ← if (← IO.getEnv "NANO_TEXT") == some "skip" then pure none else some <$> TextCheck.check nn bytes tabE addThm
    let small := reads.isSome
    let conclL := mkApp2 (mkConst ``Trial.CodeComputesLoaded) srcE mE
    let finL (h : Expr) := mkAppN (mkConst (if nat then ``NatTrial.codeComputesLoaded else ``Trial.codeComputesLoaded)) #[srcE, tabE, mcE, mkConst (nn ++ `computes), h] |> small' ``Trial.smallLoaded
    if let some h := reads then
      addThm (nn ++ `reads) readT h
      addThm (nn ++ `correct) concl (fin (mkConst (nn ++ `reads)))
      addThm (nn ++ `correct_loaded) conclL (finL (mkConst (nn ++ `reads)))
    else
      addThm (nn ++ `correct_if_read) (.forallE `text_is_read_as_table readT concl .default) (.lam `h readT (fin (.bvar 0)) .default)
      addThm (nn ++ `correct_loaded_if_read) (.forallE `text_is_read_as_table readT conclL .default) (.lam `h readT (finL (.bvar 0)) .default)
    let t3 ← IO.monoMsNow
    -- the final environment holds the theorems themselves (not promises)
    for d in st.outs do for (n, _, _) in d.decls do
      let some (.thmInfo _) := (← getEnv).toKernelEnv.find? n | throwError "nano_prove: {n} is missing"
    let main := nn ++ (if small then `correct else `correct_if_read)
    let ax ← collectAxioms main
    for a in ax do unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "nano_prove: axiom {a}"
    logInfo m!"nano_prove ok: {main}; m = {m}; {o.length} defs, {bytes.length} bytes; translate {t1 - t0} ms, kernel {t2 - t1} ms, text {t3 - t2} ms{if small then "" else " (text: NOT in the kernel, a hypothesis)"}; axioms {ax}{if nat then "; MODE nat: a number that does not fit in 64 bits, or a recursion of 2^64 steps, stops the program" else ""}"

def run (gen : Bool) (file : String) : Elab.Command.CommandElabM Unit := do
  let ns ← getCurrNamespace
  Elab.Command.liftTermElabM do
    let s ← saveState
    try runIn false gen ns file
    catch e =>
      unless gen && ((← e.toMessageData.toString).splitOn natMark).length > 1 do throw e
      s.restore
      runIn true gen ns file

/-- the theorem's statement with `CodeComputes` written out, for the report -/
elab "nano_statement" : command => do
  let nn := (← getCurrNamespace) ++ `nano
  Elab.Command.liftTermElabM do
    for s in ["correct", "correct_if_read", "correct_loaded", "correct_loaded_if_read"] do
      let n := nn ++ .mkSimple s
      let some ci := (← getEnv).find? n | continue
      let t ← deltaExpand ci.type fun c => c == ``Trial.CodeComputes || c == ``NatTrial.RightOrStops || c == ``Trial.CodeComputesLoaded
      let f ← withOptions (fun o => (o.setBool `pp.unicode.fun true).set `pp.maxSteps (100000 : Nat)) <| do ppExpr (← Core.betaReduce t)
      IO.println s!"STATEMENT {n}\ntheorem {n} :\n  {(f.nest 2).pretty 120}\nEND"

elab "nano_prove" k:ident f:str : command => do
  match k.getId with
  | `gen => run true f.getString
  | `check => run false f.getString
  | _ => throwError "nano_prove gen|check"
end ProofGen

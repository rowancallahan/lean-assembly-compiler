/- Nano/Expr/ExprSpec: the REFERENCE Expr emitter (Testing/notes/archive/EXPR.md). `X` = the Lean `Expr` fragment, `ser` = the
S format, `emitProg` = for each def of `pDefs`'s output, the Expr its AST means. The IR erases three things the Expr
needs; they come from the token stream in source order (= the IR's pre-order): `let x` vs `let (a, b)`, `[]` vs `bnew`,
and the def names / parameter shapes (`DefI`). -/
import Nano.Parser.ParSpec
import Nano.Parser.NumSpec
import Nano.Lexer.DsSpec
import Nano.Lexer.LaySpec
import Nano.Base.OpTab
import Nano.Base.CmpTab
namespace ExprSpec
open ParSpec

/-- the fragment: bvar, const (closed levels), app, lam, forallE, letE (nondep flag), nat literal -/
inductive X | bv (i : Nat) | c (n : String) (ls : List Nat) | app (f a : X) | lam (t b : X) | pi (t b : X)
  | lt (nd : Bool) (t v b : X) | nat (k : Nat)
  deriving Repr, DecidableEq, Inhabited

def X.ser : X → String
  | .bv i => s!"#{i}"
  | .c n [] => s!"c {n}"
  | .c n ls => s!"c {n}.\{{",".intercalate (ls.map toString)}}"
  | .app f a => s!"@ {f.ser} {a.ser}"
  | .lam t b => s!"\\ {t.ser} {b.ser}"
  | .pi t b => s!"> {t.ser} {b.ser}"
  | .lt nd t v b => s!"{if nd then "h" else "="} {t.ser} {v.ser} {b.ser}"
  | .nat k => s!"n{k}"

def apps (f : X) : List X → X := List.foldl X.app f
def U : X := .c "UInt64" []

def shTy : Sh → X
  | .uw => U | .b8 | .big | .w32 | .huge | .ix => U | .arr _ => .c "Buf" [] | .bf => .c "Buf" [] | .ls => .app (.c "List" [0]) (.c "UInt8" []) | .nt => .c "Nat" []
  | .p a b => apps (.c "Prod" [0, 0]) [shTy a, shTy b]
/-- a byte is the `UInt64` that holds it -/
def wSh : Sh → Sh | .b8 => .uw | .big => .uw | .w32 => .uw | .huge => .uw | .ix => .uw | .arr _ => .bf | .p a b => .p (wSh a) (wSh b) | s => s
def wPs : Ps → Ps | .sh s => .sh (wSh s) | p => p
def DefI.words (d : DefI) : DefI := { d with params := d.params.map wPs, res := wSh d.res }
def psSh : Ps → Sh | .inp => .ls | .fuel => .nt | .sh s => s

def lit (s : Sh) (k : Nat) : X :=
  match s with
  | .nt => apps (.c "OfNat.ofNat" [0]) [.c "Nat" [], .nat k, .app (.c "instOfNatNat" []) (.nat k)]
  | _ => apps (.c "OfNat.ofNat" [0]) [U, .nat k, .app (.c "UInt64.instOfNat" []) (.nat k)]

/-- `.bin` op code → (class op, instance): the operator table's `lc` column (Nano/Base/OpTab) -/
def binX (op : Nat) (a b : X) : X :=
  let (f, i, j) := (OpTab.row op).lc
  apps (.c f [0, 0, 0]) [U, U, U, apps (.c i [0]) [U, .c j []], a, b]

/-- the operators between Nats, by the operator's code: + - * / % -/
abbrev NatOp (op : Nat) : Prop := op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 9 ∨ op = 10

/-- the name of the operator's function in Lean -/
def binName (op : Nat) : String :=
  if op = 1 then "HAdd.hAdd" else if op = 2 then "HSub.hSub" else if op = 3 then "HMul.hMul" else if op = 9 then "HDiv.hDiv" else "HMod.hMod"

/-- Lean's operator on Nats, by the operator's code -/
def binN (op : Nat) (a b : X) : X :=
  let (i, j) := if op = 1 then ("instHAdd", "instAddNat") else if op = 2 then ("instHSub", "instSubNat")
    else if op = 3 then ("instHMul", "instMulNat") else if op = 9 then ("instHDiv", "Nat.instDiv") else ("instHMod", "Nat.instMod")
  let N := X.c "Nat" []
  apps (.c (binName op) [0, 0, 0]) [N, N, N, apps (.c i [0]) [N, .c j []], a, b]

/-- shift free bvars ≥ `c` by `d` -/
def X.lift (d : Nat) : Nat → X → X
  | k, .bv i => .bv (if i < k then i else i + d)
  | k, .app f a => .app (f.lift d k) (a.lift d k)
  | k, .lam t b => .lam (t.lift d k) (b.lift d (k + 1))
  | k, .pi t b => .pi (t.lift d k) (b.lift d (k + 1))
  | k, .lt nd t v b => .lt nd (t.lift d k) (v.lift d k) (b.lift d (k + 1))
  | _, e => e
/-- substitute `v` for bvar `k` (and lower the bvars above it) -/
def X.inst (v : X) : Nat → X → X
  | k, .bv i => if i = k then v.lift k 0 else .bv (if i < k then i else i - 1)
  | k, .app f a => .app (X.inst v k f) (X.inst v k a)
  | k, .lam t b => .lam (X.inst v k t) (X.inst v (k + 1) b)
  | k, .pi t b => .pi (X.inst v k t) (X.inst v (k + 1) b)
  | k, .lt nd t w b => .lt nd (X.inst v k t) (X.inst v k w) (X.inst v (k + 1) b)
  | _, e => e
/-- bvar `k` occurs -/
def X.uses : Nat → X → Bool
  | k, .bv i => i = k
  | k, .app f a => f.uses k || a.uses k
  | k, .lam t b => t.uses k || b.uses (k + 1)
  | k, .pi t b => t.uses k || b.uses (k + 1)
  | k, .lt _ t v b => t.uses k || v.uses k || b.uses (k + 1)
  | _, _ => false
/-- drop the LEADING `letE`s whose variable is unused (nested ones stay) -/
def X.dropHead : X → X
  | .lt nd t v b => if b.uses 0 then .lt nd t v b else X.inst (.bv 0) 0 b.dropHead
  | e => e

/-- the BEq instance Lean 4.35.0-rc3 elaborates for `==` on UInt64 (through `Std.LinearOrderPackage`; the instance is
private in `Init.Data.UInt.Package`, its name has a numeric component); `Nat` keeps `instBEqOfDecidableEq` -/
def beqInstU : X :=
  apps (.c "Std.PreorderPackage.toBEq" [0]) [U, apps (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) [U,
    apps (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) [U,
      .c "instLinearOrderPackageUInt64" []]]]

/-- for `<`, Lean's `UInt64.decLt` instance takes the operands with their LEADING unused `have`s dropped (observed on fuzz
programs with `let` inside a condition); for `==` the `instDecidableEqBool` instance keeps them as they are -/
def iteC (r : Sh) (n : Bool) (cmp : Nat) (a b t e : X) : X :=
  let T := if n then X.c "Nat" [] else U
  if cmp = 1 then
    let q := apps (.c "BEq.beq" [0]) [T, if n then apps (.c "instBEqOfDecidableEq" [0]) [T, .c "instDecidableEqNat" []]
      else beqInstU, a, b]
    apps (.c "ite" [1]) [shTy r, apps (.c "Eq" [1]) [.c "Bool" [], q, .c "Bool.true" []],
      apps (.c "instDecidableEqBool" []) [q, .c "Bool.true" []], t, e]
  else
    apps (.c "ite" [1]) [shTy r, apps (.c "LT.lt" [0]) [T, .c (if n then "instLTNat" else "instLTUInt64") [], a, b],
      apps (.c (if n then "Nat.decLt" else "UInt64.decLt") []) [a.dropHead, b.dropHead], t, e]
/-- code 4, `a > b`: Lean's `b < a` -/
def iteX (r : Sh) (n : Bool) (cmp : Nat) (a b t e : X) : X := if cmp = 4 then iteC r n 2 b a t e else iteC r n cmp a b t e

/-- prim ids 1..9 (ParSpec.primSig; `.blt` 1..3: the same names for a built list): name, parameter kinds incl. the input, result -/
def primInfo : Nat → String × List Ps × Sh
  | 1 => ("len'", [.inp], .nt) | 2 => ("rd", [.inp, .sh .uw], .uw) | 3 => ("len", [.inp], .uw)
  | 4 => ("put", [.sh .ls, .sh .uw], .ls) | 6 => ("bsize", [.sh .bf], .uw) | 7 => ("bget", [.sh .bf, .sh .uw], .uw)
  | 8 => ("bset", [.sh .bf, .sh .uw, .sh .uw], .bf) | _ => ("bpush", [.sh .bf, .sh .uw], .bf)

/-- the side info: `let` forms (true = `let (a, b)`) and nil forms (true = `[]`), in source order -/
def sideLets : List Tok → List Bool
  | .k 2 :: .k 6 :: r => true :: sideLets r
  | .k 2 :: r => false :: sideLets r
  | _ :: r => sideLets r
  | [] => []
def sideNils : List Tok → List Bool
  | .k 30 :: .k 31 :: r => true :: sideNils r
  | .k 43 :: r | .k 141 :: r | .k 146 :: r => false :: sideNils r
  | _ :: r => sideNils r
  | [] => []

/-! ## annotated nodes: the IR plus what it erases (`let` form, nil form), from the token side info -/
inductive Na
  | const (v : UInt64) | loc (slot w : Nat) | bin (op : Nat) (a b : Na) | ite (cmp : Nat) (a b t e : Na)
  | letE (pr : Bool) (slot w : Nat) (v b : Na) | pair (cs : List Na) | call (id : Nat) (args : List Na)
  | nat (op : Nat) (a b : Na) | prim (p : Nat) (args : List Na) | blt (p : Nat) (args : List Na) | con (h : Bool) (e : Na) | nil (lst : Bool) | loop (z s : Na) | cont (e : Na)

mutual
def Na.erase : Na → Nd
  | .const v => .const v | .loc s w => .loc s w | .bin op a b => .bin op a.erase b.erase
  | .ite c a b t e => .ite c a.erase b.erase t.erase e.erase | .letE _ s w v b => .letE s w v.erase b.erase
  | .pair cs => .pair (Na.eraseL cs) | .call i as => .call i (Na.eraseL as) | .prim p as => .prim p (Na.eraseL as)
  | .blt p as => bltNd p (Na.eraseL as)
  | .con h e => if h then hide e.erase else .pair [e.erase]
  | .nat op a b => if op = 9 ∨ op = 10 then .pair [.bin op a.erase b.erase] else .prim (10 + op) [a.erase, b.erase]
  | .nil _ => .prim 5 [] | .loop z s => .loop z.erase s.erase | .cont e => .cont e.erase
def Na.eraseL : List Na → List Nd
  | [] => [] | a :: as => a.erase :: Na.eraseL as
end

/-- side info state: the remaining `let` and nil flags -/
abbrev Sd := List Bool × List Bool

mutual
/-- annotate in pre-order, consuming the side flags -/
def annot : Nd → Sd → Option (Na × Sd)
  | .const v, st => some (.const v, st)
  | .bin 4 (.prim 7 as) (.pair [.const 255]), st => do let (as', st) ← annotL as st; pure (.blt 2 as', st)
  | .pair [.pair [.pair [a]]], st => do let (a', st) ← annot a st; pure (.con true a', st)   -- the conversions, `ParSpec.mark`
  | .pair [.bin 9 a b], st => do let (a', st) ← annot a st; let (b', st) ← annot b st; pure (.nat 9 a' b', st)
  | .pair [.bin 10 a b], st => do let (a', st) ← annot a st; let (b', st) ← annot b st; pure (.nat 10 a' b', st)
  | .pair [.bin op a b], st => do let (e, st) ← annot (.bin op a b) st; pure (.con false e, st)
  | .pair [.pair [.prim 6 as]], st => do let (as', st) ← annotL as st; pure (.blt 1 as', st)
  | .pair [.prim 7 as], st => do let (as', st) ← annotL as st; pure (.con false (.prim 7 as'), st)   -- `a[0]!`
  | .pair [.prim 6 as], st => do let (as', st) ← annotL as st; pure (.blt 3 as', st)
  | .prim 11 [a, b], st => do let (a', st) ← annot a st; let (b', st) ← annot b st; pure (.nat 1 a' b', st)
  | .prim 12 [a, b], st => do let (a', st) ← annot a st; let (b', st) ← annot b st; pure (.nat 2 a' b', st)
  | .prim 13 [a, b], st => do let (a', st) ← annot a st; let (b', st) ← annot b st; pure (.nat 3 a' b', st)
  | .loc s w, st => some (.loc s w, st)
  | .bin op a b, st => do let (a', st) ← annot a st; let (b', st) ← annot b st; pure (.bin op a' b', st)
  | .ite c a b t e, st => do
    let (a', st) ← annot a st; let (b', st) ← annot b st; let (t', st) ← annot t st; let (e', st) ← annot e st
    pure (.ite c a' b' t' e', st)
  | .letE s w v b, (pr :: ls, ns) => do
    let (v', st) ← annot v (ls, ns); let (b', st) ← annot b st; pure (.letE pr s w v' b', st)
  | .letE _ _ _ _, ([], _) => none
  | .pair cs, st => do let (cs', st) ← annotL cs st; pure (.pair cs', st)
  | .call i as, st => do let (as', st) ← annotL as st; pure (.call i as', st)
  | .prim 5 [], (ls, n :: ns) => some (.nil n, (ls, ns))
  | .prim 5 [], (_, []) => none
  | .prim p as, st => do let (as', st) ← annotL as st; pure (.prim p as', st)
  | .loop z s, st => do let (z', st) ← annot z st; let (s', st) ← annot s st; pure (.loop z' s', st)
  | .cont e, st => do let (e', st) ← annot e st; pure (.cont e', st)
def annotL : List Nd → Sd → Option (List Na × Sd)
  | [], st => some ([], st)
  | a :: as, st => do let (a', st) ← annot a st; let (as', st) ← annotL as st; pure (a' :: as', st)
end

/-- binder stack (innermost first; position = de Bruijn index): slot and kind -/
abbrev Bs := List (Nat × Ps)

/-- the innermost binder satisfying q: its index -/
def findB (q : Nat × Ps → Bool) : Bs → Option Nat
  | [] => none
  | b :: bs => if q b then some 0 else (findB q bs).map (· + 1)

/-- the innermost value binder of slot s: (index, shape) -/
def findSlot (s : Nat) : Bs → Option (Nat × Sh)
  | [] => none
  | (s', .sh sh) :: bs => if s' = s then some (0, sh) else (findSlot s bs).map fun (i, sh) => (i + 1, sh)
  | (s', .fuel) :: bs => if s' = s then some (0, .nt) else (findSlot s bs).map fun (i, sh) => (i + 1, sh)
  | _ :: bs => (findSlot s bs).map fun (i, sh) => (i + 1, sh)

def inpX (bs : Bs) : Option X := (findB (fun b => b.2 == .inp) bs).map .bv

/-- a slot s is fresh: every binder ends at or below it -/
def fresh (s : Nat) (bs : Bs) : Bool := bs.all fun b => b.1 + b.2.width ≤ s

/-- an inferred shape agrees with the claimed one (a CONTINUE has none) -/
def agree (r : Sh) : Option Sh → Bool | none => true | some t => t == r

/-- the expected component shapes of a pair -/
def expSplit : Option Sh → Option Sh × Option Sh
  | some (.p x y) => (some x, some y)
  | _ => (none, none)

structure Cx where
  defs : List DefI
  self : String × List Ps   -- the loop's name and state kinds (CONTINUE)
  res : Sh := .uw           -- the def's result shape: a CONTINUE (the self call) has it, so it is accepted only there
  j : Nat := 0              -- the counter's place among the loop's parameters in the source (`DefI.cj`)
  loop : Bool := false      -- the def's first parameter is the fuel (a CONTINUE is the self call of a fuel loop)

/-- a Nat, or a plain number that nothing outside decides (a comparison's side, a `let`'s value): then Lean makes it a Nat -/
def natE (ds : List DefI) (bs : Bs) : Na → Bool
  | .const _ => true
  | .loc s _ => (match findSlot s bs with | some (_, .nt) => true | _ => false)
  | .ite _ _ _ t e => natE ds bs t && natE ds bs e
  | .call i _ => (match ds[i]? with | some d => d.res == .nt | none => false)
  | .nat _ _ _ => true
  | .prim p _ => p == 1
  | .blt p _ => p == 1
  | _ => false

/-- the shapes to ask a tuple's fields for: `expSplit`; if none is known, Nat for a Nat: `(if c then 3 else k, a)` -/
def expP (ds : List DefI) (bs : Bs) (exp : Option Sh) (a b : Na) : Option Sh × Option Sh :=
  let n (e : Na) := if natE ds bs e then some Sh.nt else none
  ((expSplit exp).1 <|> n a, (expSplit exp).2 <|> n b)

def nameS (n : List Nat) : String := String.ofList (n.map Char.ofNat)

/-- leading input parameters: their count and the rest -/
def leadInp : List Ps → Nat × List Ps
  | .inp :: ps => let (n, r) := leadInp ps; (n + 1, r)
  | ps => (0, ps)

/-- the arguments of a parameter list that is all input parameters -/
def inps (bs : Bs) : List Ps → Option (List X)
  | [] => some []
  | .inp :: ps => do some ((← inpX bs) :: (← inps bs ps))
  | _ => none

/-- G5: the fuel argument of a non-tail self-call is the fuel binder's slot, `LOCAL s 1` -/
def isFuelAt (s : Nat) : Na → Bool
  | .loc s' w => s' == s && w == 1
  | _ => false

mutual
/-- emit `e` at expected shape `exp` (none: no expected type, as for a `let` value): the Expr and the shape of its
value (none for a CONTINUE). Every typing / slot fact the correctness proof uses is CHECKED here (none = reject):
operand and argument shapes, binder widths, fresh `let` slots, branch shapes. -/
def emit (cx : Cx) (bs : Bs) (exp : Option Sh) : Na → Option (X × Option Sh)
  | .const v => let s := (match exp with | some .nt => Sh.nt | _ => .uw); some (lit s v.toNat, some s)
  | .loc s w => do
    let (i, sh) ← findSlot s bs
    if w = sh.width ∧ 0 < w then some (.bv i, some sh) else none
  | .bin op a b => do
    let (x, sa) ← emit cx bs (some .uw) a
    let (y, sb) ← emit cx bs (some .uw) b
    if sa = some .uw ∧ sb = some .uw ∧ OpTab.OpOk op then some (binX op x y, some .uw) else none
  | .nat op a b => do
    let (x, sa) ← emit cx bs (some .nt) a
    let (y, sb) ← emit cx bs (some .nt) b
    if sa = some .nt ∧ sb = some .nt ∧ NatOp op then some (binN op x y, some .nt) else none
  | .ite cmp a b t e => do
    let n := natE cx.defs bs a && natE cx.defs bs b
    let o := if n then Sh.nt else .uw
    let (x, sa) ← emit cx bs (some o) a
    let (y, sb) ← emit cx bs (some o) b
    let (tx, ts) ← emit cx bs exp t
    let (ex, es) ← emit cx bs exp e
    let r ← exp <|> ts <|> es
    if sa = some o ∧ sb = some o ∧ CmpTab.CmpOk cmp ∧ agree r ts ∧ agree r es then
      some (iteX r n cmp x y tx ex, some r) else none
  | .letE pr s w v b => do
    let n := !pr && natE cx.defs bs v
    let (vx, vs) ← emit cx bs (if n then some .nt else none) v
    let vsh ← vs
    if ¬ (vsh.width = w ∧ fresh s bs ∧ (n → vsh = .nt)) then none else
    if pr then
      match vsh with
      | .p l r => do
        let (bx, bsh) ← emit cx ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b
        let R ← exp <|> bsh
        if agree R bsh then
          some (apps (.c "Prod.casesOn" [1, 0, 0]) [shTy l, shTy r, .lam (shTy vsh) (shTy R), vx,
            .lam (shTy l) (.lam (shTy r) bx)], some R) else none
      | _ => none
    else do
      let (bx, bsh) ← emit cx ((s, .sh vsh) :: bs) exp b
      some (.lt true (shTy vsh) vx bx, bsh)
  | .pair [a, b] => do
    let (ea, eb) := expP cx.defs bs exp a b
    let (ax, sa) ← emit cx bs ea a
    let (bx, sb) ← emit cx bs eb b
    let A ← sa
    let B ← sb
    if agree A ea ∧ agree B eb then some (apps (.c "Prod.mk" [0, 0]) [shTy A, shTy B, ax, bx], some (.p A B))
    else none
  | .pair _ => none
  | .call i as => do
    let d ← cx.defs[i]?
    if nameS d.name = cx.self.1 then
      -- G5: a non-tail self-call of a fuel loop, `CALL self (LOCAL 0 1, args..)`: the X of a CONTINUE, as a value
      if cx.loop = false then none else
      emitSelf cx bs d as
    else
    let xs ← args cx bs d.params as
    some (apps (.c (nameS d.name) []) (mv d.cj xs), some d.res)
  | .nil lst => some (if lst then (.app (.c "List.nil" [0]) (.c "UInt8" []), some .ls) else (.c "bnew" [], some .bf))
  | .prim p as => do
    if p = 5 ∨ p = 0 ∨ 9 < p then none else
    let (n, ps, r) := primInfo p
    some (apps (.c n []) (← args cx bs ps as), some r)
  | .blt p as => do
    if p = 0 ∨ 3 < p then none else
    let (n, ps, r) := primInfo p
    some (apps (.c n []) (← args cx bs (ps.map fun q => if q == .inp then .sh .ls else q) as), some r)
  | .con _ e => do   -- a conversion between UInt8 and UInt64: a byte is the word that holds it
    let (x, s) ← emit cx bs (some .uw) e
    if s = some .uw then some (x, some .uw) else none
  | .loop _ _ => none
  | .cont e => do
    if exp ≠ some cx.res ∨ cx.loop = false then none else
    let (n, sps) := cx.self
    let fi ← findB (fun b => b.2 == .fuel) bs
    if (sps.filter (· != .inp)).length = 1 then
      let p ← sps.find? (· != .inp)
      let (x, sx) ← emit cx bs (some (psSh p)) e
      if sx ≠ some (psSh p) then none else
      let xs ← sps.mapM fun q => if q == .inp then inpX bs else some x
      some (apps (.c n []) (mv cx.j (.bv fi :: xs)), none)
    else
      match e with
      | .pair cs => do some (apps (.c n []) (mv cx.j (.bv fi :: (← args cx bs sps cs))), none)
      | _ => none

/-- arguments for parameter kinds `ps` (the input re-inserted), each of its parameter's shape; structural on the
argument nodes (leading input parameters are taken first, see `leadInp`) -/
def args (cx : Cx) (bs : Bs) : List Ps → List Na → Option (List X)
  | ps, [] => inps bs ps
  | ps, a :: as =>
    match leadInp ps with
    | (n, p :: ps') => do
      let ix ← if n = 0 then some (.bv 0) else inpX bs
      let (x, sx) ← emit cx bs (some (psSh p)) a
      -- a `Nat` below 2^64 (`a.size`, `w.toNat`) for a `Nat` parameter: the word that holds it, made a `Nat`
      if psSh p = .nt ∧ sx = some .uw then some (List.replicate n ix ++ .app (.c "UInt64.toNat" []) x :: (← args cx bs ps' as)) else
      if sx ≠ some (psSh p) then none else
      some (List.replicate n ix ++ x :: (← args cx bs ps' as))
    | (_, []) => none
/-- G5: a non-tail self-call `CALL self (LOCAL s 1, args..)` (`s` = the fuel binder's slot): the def applied to the
fuel binder (the step's predecessor) and the arguments -/
def emitSelf (cx : Cx) (bs : Bs) (d : DefI) : List Na → Option (X × Option Sh)
  | [] => none
  | a0 :: rest =>
    if d.params.head? ≠ some .fuel then none else do
    let fi ← findB (fun b => b.2 == .fuel) bs
    let b ← bs[fi]?
    if isFuelAt b.1 a0 = false then none else do
    let xs ← args cx bs (d.params.drop 1) rest
    some (apps (.c (nameS d.name) []) (mv d.cj (.bv fi :: xs)), some d.res)
end

/-- parameter binders from slot `s` -/
def binders (s : Nat) : List Ps → Bs → Bs
  | [], bs => bs
  | p :: ps, bs => binders (s + p.width) ps ((s, p) :: bs)

def piX (ps : List Ps) (r : X) : X := ps.foldr (fun p a => .pi (shTy (psSh p)) a) r
def lamX (ps : List Ps) (b : X) : X := ps.foldr (fun p a => .lam (shTy (psSh p)) a) b

/-- one def: (type, value); the body's shape must be the result shape -/
def emitDef (defs : List DefI) (di : DefI) (b : Na) : Option (X × X) := do
  let ty := piX (mv di.cj di.params) (shTy di.res)
  let cx : Cx := { defs, self := (nameS di.name, di.params.drop 1), res := di.res, j := di.cj, loop := di.params.head? == some .fuel }
  let bs := (mv di.cj (binders 0 di.params []).reverse).reverse
  match b with
  | .loop z s =>
    if di.params.head? ≠ some .fuel then none else
    let (zx, zs) ← emit cx bs (some di.res) z
    let (sx, ss) ← emit cx ((0, .fuel) :: bs) (some di.res) s
    if agree di.res zs ∧ agree di.res ss ∧ zs.isSome then
      some (ty, lamX (mv di.cj di.params) (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res), .bv (bs.length - 1 - di.cj), zx,
        .lam (.c "Nat" []) sx])) else none
  | b =>
    let (bx, bsh) ← emit cx bs (some di.res) b
    if bsh = some di.res then some (ty, lamX (mv di.cj di.params) bx) else none

/-- names a program may not use for its defs: the fragment's fixed constants -/
def reserved (n : String) : Bool :=
  n.toList.any (· == '.') || n ∈ ["ite", "rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush",
    "Nat", "instOfNatNat", "cond", "instHMod", "instHAdd", "instAddNat", "outParam", "instHMul", "instMulUInt64", "instAddUInt64", "instMulNat", "instHSub", "instSubUInt64", "instSubNat", "List", "UInt8", "UInt64", "Bool", "instHAndOfAndOp", "instAndOpUInt64", "instHOrOfOrOp", "instOrOpUInt64", "instHShiftLeftOfShiftLeft", "instShiftLeftUInt64", "instHShiftRightOfShiftRight", "instShiftRightUInt64", "instHDiv",
    "instHXorOfXorOp", "instXorOpUInt64", "instDivUInt64", "instModUInt64", "Eq", "DecidableEq", "instBEqOfDecidableEq", "instDecidableEqUInt64", "instDecidableEqNat", "Prod", "instLTNat", "instLTUInt64", "Buf", "bgetN", "bsetN", "instHAppendOfAppend", "instDecidableEqBool", "instLinearOrderPackageUInt64"]

/-- the Exprs of a parsed program (defs `ds`, bodies `as` from position `i`, side flags `st`): (name, type, value)
per def; def `i` must have id `i` -/
def emitAll (ds : List DefI) (i : Nat) : List DefA → Sd → Option (List (String × X × X))
  | [], ([], []) => some []
  | [], _ => none
  | da :: as, st => do
    if da.id ≠ i then none else
    let (b, st) ← annot da.body st
    let di ← ds[i]?
    let (t, v) ← emitDef ds di b
    let rest ← emitAll ds (i + 1) as st
    some ((nameS di.name, t, v) :: rest)

def binNames : List String := ["HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HAnd.hAnd", "HOr.hOr", "HShiftLeft.hShiftLeft",
  "HShiftRight.hShiftRight", "HXor.hXor", "HDiv.hDiv", "HMod.hMod"]
def primNames : List String := ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"]
/-- the constant names `Ev`'s rules read -/
def fragNames : List String := ["OfNat.ofNat", "ite", "Prod.mk", "Prod.casesOn", "Nat.casesOn", "List.nil"] ++ binNames ++
  primNames

/-- the decidable form of `NamesOK` -/
def namesB (e : List (String × X × X)) : Bool := (e.map (·.1)).all fun n => !(fragNames.contains n)

/-- an `ite`'s decision term is the emitter's (`iteX`): `<` with the operands' leading unused `let`s dropped, or
`instDecidableEqBool` on the `Eq`'s sides -/
def ddShapeB : X → X → Bool
  | .app (.app (.app (.app (.c "LT.lt" _) _) _) a) b, .app (.app (.c dn []) a') b' =>
    (dn == "UInt64.decLt" || dn == "Nat.decLt") && a' == a.dropHead && b' == b.dropHead
  | .app (.app (.app (.c "Eq" _) _) q) tt, .app (.app (.c "instDecidableEqBool" []) q') tt' => q' == q && tt' == tt
  | _, _ => false

/-- every `ite` node (through applications, `let` values / bodies, `λ` bodies) has the emitter's decision term -/
def ddAllB : X → Bool
  | .app (.app (.app (.app (.app (.c "ite" _) T) c) dd) t) f =>
    ddShapeB c dd && ddAllB T && ddAllB c && ddAllB dd && ddAllB t && ddAllB f
  | .app f a => ddAllB f && ddAllB a
  | .lt _ _ v b => ddAllB v && ddAllB b
  | .lam _ b => ddAllB b
  | _ => true

/-- the lexer's token words of a text, computed (`LexSpec.LexesN`: the reference lexer on the text, with a `;` token
at each of `LaySpec.sites` when a `let` has no `;`) -/
def lexN (src : List UInt8) : Option (List UInt64) :=
  (lexAll (src.length + 1) src).bind fun w =>
    if LexSpec.bal w then some w else LexSpec.lexS src.length (2 * src.length + 2) (LaySpec.sites src) src

/-- the Exprs of a program text -/
def emitXs (src : List UInt8) : Except String (List (String × X × X)) := do
  let some ws := lexN src | throw "lex"
  let some ts := DsSpec.ds ws | throw "desugar"
  let some toks := tokens ts | throw "tokens"
  let some (ds, as) := pDefs (8 * toks.length + 8) (toks.length + 1) [] toks | throw "parse"
  let ds := ds.map ExprSpec.DefI.words
  unless (match ds.getLast? with | some d => isMain d | none => false) do throw "main"
  if !NumSpec.numOkP as then throw "num"
  let some o := emitAll ds 0 as (sideLets toks, sideNils toks) | throw "emit"
  let ns := o.map (·.1)
  if ns.eraseDups.length ≠ ns.length ∨ ns.any reserved then throw "names"
  unless namesB o do throw "frag names"
  unless (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls) do throw "main sig"
  unless o.all (fun e => ddAllB e.2.2) do throw "dd"
  unless LaySpec.layOk src do throw "layout"
  pure o

/-- the S text of a program: one `D name type value` line per def -/
def emitProg (src : List UInt8) : Except String String := do
  pure (String.join ((← emitXs src).map fun (n, t, v) => s!"D {n} {t.ser} {v.ser}\n"))

end ExprSpec

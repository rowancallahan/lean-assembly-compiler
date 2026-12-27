/- Testing/natnative/nat1/NatPass: THE TYPE PASS with `Nat` (Testing/notes/NAT1.md).  RULES ONLY: a prototype beside the compiler; nothing in nano uses it.

It stands where the number rule (Nano/Parser/NumSpec.lean) stands, on the tree after the parser, and grows out of it.  The parser (ParNat) treats `Nat` and `UInt64`
as the same kind of word; the pass knows every def's true types, gives each expression ONE type, and writes the operators on `Nat` with codes of their own.

  1. A type is KNOWN for: a variable, a call, a primitive, and from outside (an argument, a def's result, a branch or the end of a `let` block there).
  2. A plain number takes the type of its operator tree or comparison.  If that is UInt64, no operand to the number's right may contain a shift, a `let` or a `match`.
  3. If nothing decides, a number is a `Nat`, at once: `let k := 3` makes `k` a Nat for good.
  4. The two types never mix.  `+ - * / %`, `==` and the order work on both; shifts and bit operators only on UInt64.
  5. A block (`let`, `match`) stands only where its type is known from outside.

Differences to today's rule: `Nat` operators are allowed (today every `Nat` arithmetic is refused), `Nat` may be a parameter, a result, a tuple field, and the `n` of
`| n + 1` is a value.  The rules 2, 3 and 5 are today's.

`inf`: the type of an expression where nothing is known from outside.  `el`: the expression at a known type: the tree with the checked `Nat` operators, for `Sem` (NatSem),
and the Lean term it means. -/
import Nano.Expr.ExprSpec
import ParNat
namespace NatPass
open ParSpec ExprSpec

/-! ## `Nat` operators: nano's code, Lean's term.  Codes 11..15: the operator of code 1, 2, 3, 9, 10 on Nats, checked (NatSem.natop) -/
def natCode : Nat → Option (Nat × String × String × String)
  | 1 => some (11, "HAdd.hAdd", "instHAdd", "instAddNat") | 2 => some (12, "HSub.hSub", "instHSub", "instSubNat")
  | 3 => some (13, "HMul.hMul", "instHMul", "instMulNat") | 9 => some (14, "HDiv.hDiv", "instHDiv", "Nat.instDiv")
  | 10 => some (15, "HMod.hMod", "instHMod", "Nat.instMod") | _ => none
def N : X := .c "Nat" []
def natBin (f i j : String) (a b : X) : X := apps (.c f [0, 0, 0]) [N, N, N, apps (.c i [0]) [N, .c j []], a, b]

/-! ## `a > b`: the desugaring writes `(a ^^^ M) < (b ^^^ M)`, M = 2^64 - 1 (DsSpec.cmpDs).  On Nats that is wrong from 2^64 on, so the pass marks the form first
(comparison code 5) and gives a Nat `b < a`, a UInt64 the old form back.  A text that itself holds
`^^^ M` is not marked (`hasXM`): its Nat `>` are refused.  (In the compiler the desugaring should write a mark of its own instead.) -/
def M : UInt64 := 18446744073709551615
def hasXM : List UInt64 → Bool | [] => false | a :: l => DsSpec.XM.isPrefixOf (a :: l) || hasXM l
mutual
def mark : Na → Na
  | .ite c a b t e =>
    let a := mark a; let b := mark b; let t := mark t; let e := mark e
    match c, a, b with
    | 2, .bin 8 a' (.const m), .bin 8 b' (.const m') => if m = M ∧ m' = M then .ite 5 a' b' t e else .ite c a b t e
    | _, _, _ => .ite c a b t e
  | .bin o a b => .bin o (mark a) (mark b)
  | .letE p s w v b => .letE p s w (mark v) (mark b)
  | .pair cs => .pair (markL cs) | .call i as => .call i (markL as) | .prim p as => .prim p (markL as)
  | .loop z s => .loop (mark z) (mark s) | .cont e => .cont (mark e)
  | e => e
def markL : List Na → List Na | [] => [] | a :: as => mark a :: markL as
end

/-! ## the types -/
/-- `num`: only plain numbers, `ar`: with an operator, `um`: UInt64, but a plain number in the operator tree still waits for that type, `k s`: known -/
inductive T | num | ar | um | k (s : Sh) deriving DecidableEq, Repr
/-- the type if nothing else decides -/
def T.dflt : T → Sh | .num | .ar => .nt | .um => .uw | .k s => s

/-- the operands of one operator or comparison, or the two branches of an `if` (`ev`: the right one holds a shift or a `let`) -/
def join (ev : Bool) : T → T → Option T
  | .num, .num => some .num
  | .num, .ar | .ar, .num | .ar, .ar => some .ar
  | .k .nt, .num | .k .nt, .ar | .num, .k .nt | .ar, .k .nt => some (.k .nt)
  | .k .uw, .num | .k .uw, .ar | .k .uw, .um => some .um
  | .um, .k .nt => none
  | .num, .k .uw | .num, .um | .ar, .k .uw | .ar, .um | .um, .num | .um, .ar | .um, .um | .um, .k .uw => if ev then none else some .um
  | .k s, .k t => if s = t then some (.k s) else none
  | _, _ => none

def word : T → Bool | .k .uw | .k .nt | .num | .ar | .um => true | _ => false
def isU : T → Bool | .k .uw | .um => true | _ => false

/-- the type of an operator's result -/
def opT (op : Nat) : T → Option T
  | .num | .ar => some .ar
  | .k .nt => if (natCode op).isSome then some (.k .nt) else none
  | t => if word t then some t else none

/-- the type an expression has by itself may stand where `s` is asked for -/
def fits (s : Sh) : T → Bool
  | .num | .ar => s = .uw || s = .nt
  | .um => s = .uw
  | .k t => t = s

/-- a variable: its index and type; the `n` of `| n + 1` is a Nat -/
def look (s : Nat) : Bs → Option (Nat × Sh)
  | [] => none
  | (s', .sh sh) :: bs => if s' = s then some (0, sh) else (look s bs).map fun (i, sh) => (i + 1, sh)
  | (s', .fuel) :: bs => if s' = s then some (0, .nt) else (look s bs).map fun (i, sh) => (i + 1, sh)
  | _ :: bs => (look s bs).map fun (i, sh) => (i + 1, sh)

/-- a shift or a `let` somewhere -/
def ev (e : Na) : Bool := NumSpec.ev e.erase

/-- only plain numbers -/
def pl : Nd → Bool
  | .const _ => true
  | .bin op a b => !NumSpec.isShift op && pl a && pl b
  | .ite _ _ _ t e => pl t && pl e
  | _ => false
mutual
/-- a plain number waits somewhere for the type of its operator tree or of the other branch: `n + 1` (`NumSpec.openP` of keep_round1_numfix2 is a slightly coarser form) -/
def num : Nd → Bool
  | .bin op a b => (!NumSpec.isShift op && pl a != pl b) || num a || num b
  | .ite _ a b t e => pl t != pl e || num a || num b || num t || num e
  | .letE _ _ v b => num v || num b
  | .pair cs | .call _ cs | .prim _ cs => nums cs
  | .loop z s => num z || num s
  | .cont e => num e
  | _ => false
def nums : List Nd → Bool | [] => false | c :: cs => num c || nums cs
end
/-- a block with such a scrutinee: Lean postpones it, and a comparison may meet its variable while its value is open -/
def waits : Nd → Bool | .letE _ _ v b => num v || waits b | _ => false
/-- `let x : T := E` is `@ E` or `@n E` -/
def openLet (ds : List DefI) : Na → Bool
  | .call i [e] => (match ds[i]? with | some d => d.name.head? == some 64 | none => false) && waits e.erase
  | _ => false

/-- the type of an expression where nothing is known from outside -/
def inf (ds : List DefI) (bs : Bs) : Na → Option T
  | .const _ => some .num
  | .loc s _ => (look s bs).map fun (_, sh) => .k sh
  | .nil l => some (.k (if l then .ls else .bf))
  | .bin op a b => do
    let p ← inf ds bs a
    let q ← inf ds bs b
    if NumSpec.isShift op then (if isU p ∧ q ≠ .k .nt ∧ word q then some (.k .uw) else none) else (join (ev b) p q).bind (opT op)
  | .ite _ a b t e => do
    let p ← inf ds bs a
    let q ← inf ds bs b
    let c ← join (ev b) p q
    if !word c then none else
    let p ← inf ds bs t
    let q ← inf ds bs e
    (join (ev e && (p = .num || p = .ar)) p q).map fun t => if t = .um then .k .uw else t
  | .pair [a, b] => do
    let p ← inf ds bs a
    let q ← inf ds bs b
    some (.k (.p p.dflt q.dflt))
  | .call i _ => ds[i]?.map fun d => .k d.res
  | .prim p _ => some (.k (primInfo p).2.2)
  | _ => none

/-- the defs with number 0, 1, 2, which no text defines: `toN a` (Lean: `a.toNat`), `ofN n` (`UInt64.ofNat n`, the low 64 bits) and `@n E` (`(E : Nat)`, from
`let x : Nat := E`).  On words each is the identity -/
def builtin : List DefI :=
  [⟨"toN".toList.map Char.toNat, [.sh .uw], .nt, false, 1⟩, ⟨"ofN".toList.map Char.toNat, [.sh .nt], .uw, false, 1⟩, ⟨"@n".toList.map Char.toNat, [.sh .nt], .nt, false, 1⟩]

structure Cx where
  defs : List DefI
  self : String × List Ps
  res : Sh
  loop : Bool

mutual
/-- the expression where its type is known to be `s` -/
def el (cx : Cx) (bs : Bs) (s : Sh) : Na → Option (Nd × X)
  | .const v => if s = .uw ∨ s = .nt then some (.const v, lit s v.toNat) else none
  | .loc l w => do
    let (i, sh) ← look l bs
    if sh = s ∧ w = s.width then some (.loc l w, .bv i) else none
  | .nil l => if s = (if l then .ls else .bf) then some (.prim 5 [], if l then .app (.c "List.nil" [0]) (.c "UInt8" []) else .c "bnew" []) else none
  | .bin op a b => do
    let t ← inf cx.defs bs (.bin op a b)
    if !fits s t then none else
    let (na, xa) ← el cx bs s a
    let (nb, xb) ← el cx bs s b
    if s = .nt then (natCode op).map fun (o, f, i, j) => (.bin o na nb, natBin f i j xa xb)
    else if OpTab.OpOk op then some (.bin op na nb, binX op xa xb) else none
  | .ite c a b t e => do
    let p ← inf cx.defs bs a
    let q ← inf cx.defs bs b
    let r ← join (ev b) p q
    let o := r.dflt   -- the type of the comparison
    if !word r then none else
    let (na, xa) ← el cx bs o a
    let (nb, xb) ← el cx bs o b
    let (nt, xt) ← el cx bs s t
    let (ne, xe) ← el cx bs s e
    let n := o = .nt
    if c = 5 then
      if n then some (.ite 5 na nb nt ne, iteX s true 2 xb xa xt xe)
      else some (.ite 2 (.bin 8 na (.const M)) (.bin 8 nb (.const M)) nt ne, iteX s false 2 (binX 8 xa (lit .uw M.toNat)) (binX 8 xb (lit .uw M.toNat)) xt xe)
    else if CmpTab.CmpOk c then some (.ite c na nb nt ne, iteX s n c xa xb xt xe) else none
  | .letE pr l w v b => do
    if openLet cx.defs v then none else
    let t ← inf cx.defs bs v
    let sv := t.dflt
    if ¬ (sv.width = w ∧ fresh l bs) then none else
    let (nv, xv) ← el cx bs sv v
    if pr then
      match sv with
      | .p x y => do
        let (nb, xb) ← el cx ((l + x.width, .sh y) :: (l, .sh x) :: bs) s b
        some (.letE l w nv nb, apps (.c "Prod.casesOn" [1, 0, 0]) [shTy x, shTy y, .lam (shTy sv) (shTy s), xv, .lam (shTy x) (.lam (shTy y) xb)])
      | _ => none
    else do
      let (nb, xb) ← el cx ((l, .sh sv) :: bs) s b
      some (.letE l w nv nb, .lt true (shTy sv) xv xb)
  | .pair [a, b] =>
    match s with
    | .p x y => do
      let (na, xa) ← el cx bs x a
      let (nb, xb) ← el cx bs y b
      some (.pair [na, nb], apps (.c "Prod.mk" [0, 0]) [shTy x, shTy y, xa, xb])
    | _ => none
  | .pair _ => none
  | .call i as => do
    let d ← cx.defs[i]?
    if d.res ≠ s then none else
    if i = 2 then
      match as with
      | [a] => el cx bs .nt a
      | _ => none
    else if nameS d.name = cx.self.1 then
      if cx.loop = false then none else
      match as with
      | a0 :: rest => do
        let fi ← findB (fun b => b.2 == .fuel) bs
        let b ← bs[fi]?
        if isFuelAt b.1 a0 = false then none else
        let (ns, xs) ← els cx bs (d.params.drop 1) rest
        some (.call i (a0.erase :: ns), apps (.c (nameS d.name) []) (.bv fi :: xs))
      | [] => none
    else do
      let (ns, xs) ← els cx bs d.params as
      some (.call i ns, apps (.c (nameS d.name) []) xs)
  | .prim p as => do
    if p = 5 ∨ p = 0 ∨ 9 < p then none else
    let (n, ps, r) := primInfo p
    if r ≠ s then none else
    let (ns, xs) ← els cx bs ps as
    some (.prim p ns, apps (.c n []) xs)
  | .loop _ _ => none
  | .cont e => do
    if s ≠ cx.res ∨ cx.loop = false then none else
    let (n, sps) := cx.self
    let fi ← findB (fun b => b.2 == .fuel) bs
    if (sps.filter (· != .inp)).length = 1 then
      let p ← sps.find? (· != .inp)
      let (ne, x) ← el cx bs (psSh p) e
      let xs ← sps.mapM fun q => if q == .inp then inpX bs else some x
      some (.cont ne, apps (.c n []) (.bv fi :: xs))
    else
      match e with
      | .pair cs => do
        let (ns, xs) ← els cx bs sps cs
        some (.cont (.pair ns), apps (.c n []) (.bv fi :: xs))
      | _ => none
/-- arguments, each at its parameter's type (the input re-inserted) -/
def els (cx : Cx) (bs : Bs) : List Ps → List Na → Option (List Nd × List X)
  | ps, [] => (inps bs ps).map ([], ·)
  | ps, a :: as =>
    match leadInp ps with
    | (n, p :: ps') => do
      let ix ← if n = 0 then some (.bv 0) else inpX bs
      let (na, x) ← el cx bs (psSh p) a
      let (ns, xs) ← els cx bs ps' as
      some (na :: ns, List.replicate n ix ++ x :: xs)
    | (_, []) => none
end

/-- one def: its tree for `Sem`, its Lean type and value -/
def elDef (ds : List DefI) (di : DefI) (b : Na) : Option (Nd × X × X) := do
  let ty := piX di.params (shTy di.res)
  let lp := di.params.head? == some .fuel
  let cx : Cx := { defs := ds, self := (nameS di.name, di.params.drop 1), res := di.res, loop := lp }
  let bs := binders 0 di.params []
  match b with
  | .loop z s =>
    if !lp then none else
    let (nz, xz) ← el { cx with loop := false } bs di.res z
    let (ns, xs) ← el cx ((0, .fuel) :: bs) di.res s
    some (.loop nz ns, ty, lamX di.params (apps (.c "Nat.casesOn" [1]) [.lam N (shTy di.res), .bv (bs.length - 1), xz, .lam N xs]))
  | b => do
    let (n, x) ← el { cx with loop := false } bs di.res b
    some (n, ty, lamX di.params x)

/-- the defs of a program (`ds`: with the built-in ones; `as` from number `i`), with the side flags of the text; `mk`: mark `>` -/
def elAll (ds : List DefI) (mk : Bool) (i : Nat) : List DefA → Sd → Option (List (String × X × X) × List DefA)
  | [], ([], []) => some ([], [])
  | [], _ => none
  | da :: as, st => do
    if da.id ≠ i ∨ !NumSpec.nilOk (2 ^ 24) da.body then none else
    let (b, st) ← annot da.body st
    let di ← ds[i]?
    let (n, t, v) ← elDef ds di (if mk then mark b else b)
    let (r, rs) ← elAll ds mk (i + 1) as st
    some ((nameS di.name, t, v) :: r, { da with body := n } :: rs)

/-! ## `let x : Nat := E`: AscSpec's rewrite of `let x : UInt64 := E`, with the built-in def `@n` -/
def ID : List UInt64 := [14, 1, 64, 1, 110, 0]
def ascHead (r : List UInt64) : Option (List UInt64 × List UInt64) :=
  match DsSpec.splitTok r with
  | some (n, r1) => if n.head? = some 14 ∧ r1.take 3 = [8, 35, 9] then some (n, r1.drop 3) else none
  | none => none
def asc : Nat → List UInt64 → List Bool → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, ts, st => (DsSpec.splitTok ts).bind fun (a, r) =>
    if a = [2] then
      match ascHead r with
      | some (n, r2) => (asc f r2 (true :: st)).map fun o => 2 :: n ++ 9 :: ID ++ 6 :: o
      | none => (asc f r (false :: st)).map (2 :: ·)
    else if a = [13] then (asc f r st.tail).map fun o => (if st.head? = some true then [7] else []) ++ 13 :: o
    else (asc f r st).map (a ++ ·)

/-- the text's defs: Lean terms, and trees for `Sem` -/
def front (src : List UInt8) : Except String (List (String × X × X) × List DefA) := do
  let some ws := lexN src | throw "lex"
  let some ts := DsSpec.ds ws | throw "desugar"
  let some ts := asc (ts.length + 1) ts [] | throw "desugar"
  let some toks := tokens ts | throw "tokens"
  let some (ds, as) := ParNat.pDefs (8 * toks.length + 8) (toks.length + 1) builtin toks | throw "parse"
  unless (match ds.getLast? with | some d => ParNat.isMain d | none => false) do throw "main"
  let some (o, ns) := elAll ds (!hasXM ws) 3 as (sideLets toks, sideNils toks) | throw "types"
  let nm := o.map (·.1)
  if nm.eraseDups.length ≠ nm.length ∨ nm.any reserved then throw "names"
  unless namesB o do throw "fragnames"
  unless LaySpec.layOk src do throw "layout"
  pure (o, ns)
def emitXs (src : List UInt8) : Except String (List (String × X × X)) := (front src).map (·.1)
end NatPass

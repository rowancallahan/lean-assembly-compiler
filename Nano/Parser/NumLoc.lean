/- Nano/Parser/NumLoc: THE NUMBER RULE, a proposal to replace `NumSpec.numOkP` (Testing/notes/NUM_RULE.md).  Not used by the compiler yet.

Lean gives a plain number a type late, from its surroundings, and `Nat` if nothing decides.  nano computes every number as a UInt64, so it must
accept a program only if Lean gives each number that type, or a Nat type that cannot make a difference.  Nothing waits here:

  A plain number is a UInt64 only
  (a) where the type is known from outside: an argument, a def's result, a branch or the end of a `let` block there, a shift amount; or
  (b) in an operator tree or comparison with an operand whose type is known, if no operand to its right contains a shift, a `let` or a `match`.
  Everywhere else it is a Nat, and a `let` fixes the type of its variable at once: `let k := 3` makes `k` a Nat for good.
  The two types never mix, there is no arithmetic on Nats, and no Nat in a tuple.

A type is known at once for: a variable, a call, a primitive, a shift or operator tree with such an operand, an `if` with such a branch.  It is
NOT known for a block (`let`, and so `match`, which is a `let` after desugaring): Lean may postpone it.  A block is accepted only in (a), also if it
holds nothing but numbers: `let k := (match 3 with | 63 => 3 | _ => 64); if k < 5 …` is an error in Lean.
`ty` also returns the slots that hold a Nat (`emitXs` writes their type).  With Nat in the language the same pass would give each operator its type. -/
import Nano.Parser.NumSpec
namespace NumLoc
open ParSpec

/-- per word: `n` a Nat, `u` anything else (a UInt64 or a buffer; the parser keeps those two apart) -/
inductive Ty | u | n deriving DecidableEq, Repr

/-- the type found from the inside: `num ar`: made of plain numbers only (`ar`: with an operator); `ty`: known, per word -/
inductive T | num (ar : Bool) | ty (ts : List Ty) deriving DecidableEq

structure S where
  t : T
  /-- a plain number stands in the operator tree -/
  nm : Bool
  /-- the slots of Nats -/
  ns : List Nat

/-- the type when nothing from outside decides: Nat, but no arithmetic on Nats -/
def close : T → Option (List Ty)
  | .num false => some [.n]
  | .num true => none
  | .ty ts => some ts

/-- the operands `x`, `y` of one operator or comparison (`ev`: `y` holds a shift or a `let`): the common type -/
def join (ev : Bool) (x y : S) : Option S :=
  let nm := x.nm || y.nm
  let ns := x.ns ++ y.ns
  match x.t, y.t with
  | .num a, .num b => some ⟨.num (a || b), nm, ns⟩
  | .ty [.u], .ty [.u] => if x.nm && ev then none else some ⟨.ty [.u], nm, ns⟩
  | .ty [.u], .num _ => if x.nm && ev then none else some ⟨.ty [.u], nm, ns⟩
  | .num _, .ty [.u] => if ev then none else some ⟨.ty [.u], nm, ns⟩
  | .ty [.n], .ty [.n] | .ty [.n], .num false | .num false, .ty [.n] => some ⟨.ty [.n], nm, ns⟩
  | _, _ => none

/-- the slots from `s` on get the types `ts` -/
def bind (en : List Ty) (s : Nat) (ts : List Ty) : List Ty :=
  en.take s ++ List.replicate (s - en.length) .u ++ ts ++ en.drop (s + ts.length)
def nats (s : Nat) (ts : List Ty) : List Nat := (List.range ts.length).filterMap fun i => if ts[i]? = some .n then some (s + i) else none

def R : Nat := 2 ^ 24
abbrev ev (e : Nd) : Bool := NumSpec.reach R e

/-- the end of an expression where every word must have the type `t`, if there is one -/
def fit : Option Ty → S → Option S
  | none, s => some s
  | some t, ⟨.num ar, _, ns⟩ => if t = .n ∧ ar then none else some ⟨.ty [t], false, ns⟩
  | some t, ⟨.ty ts, nm, ns⟩ => if ts.all (· = t) then some ⟨.ty ts, nm, ns⟩ else none

mutual
/-- the type of an expression; `none`: rejected.  `x`: the type every word of it must have, if that is known from outside.
`ks`, `ws`: each def's kind (1: its first argument is a Nat) and result width -/
def ty (ks ws : List Nat) (en : List Ty) (x : Option Ty) : Nd → Option S
  | .const _ => fit x ⟨.num false, true, []⟩
  | .loc s w => fit x ⟨.ty ((en.drop s).take w), false, []⟩
  | .bin op a b => do
    let p ← ty ks ws en none a
    let q ← ty ks ws en none b
    if NumSpec.isShift op then
      if p.t = .ty [.u] ∧ (q.t = .ty [.u] ∨ q.t = .num false ∨ q.t = .num true) then fit x ⟨.ty [.u], false, p.ns ++ q.ns⟩ else none
    else match ← join (ev b) p q with
      | ⟨.num _, nm, ns⟩ => fit x ⟨.num true, nm, ns⟩
      | ⟨.ty [.u], nm, ns⟩ => fit x ⟨.ty [.u], nm, ns⟩
      | _ => none
  | .ite _ a b t e => do
    let c ← join (ev b) (← ty ks ws en none a) (← ty ks ws en none b)
    let _ ← close c.t
    let p ← ty ks ws en x t
    let q ← ty ks ws en x e
    let ns := c.ns ++ p.ns ++ q.ns
    if x.isSome then some ⟨p.t, false, ns⟩ else   -- both branches have been checked against `x`
    match p.t, q.t with
    | .num a, .num b => some ⟨.num (a || b), true, ns⟩
    | .num _, .ty [.u] => if ev e then none else some ⟨.ty [.u], false, ns⟩
    | .ty [.u], .num _ => some ⟨.ty [.u], false, ns⟩
    | .ty [.n], .num false | .num false, .ty [.n] => some ⟨.ty [.n], false, ns⟩
    | .ty ts, .ty us => if ts = us then some ⟨.ty ts, false, ns⟩ else none
    | _, _ => none
  | .letE s _ e b => do
    let p ← ty ks ws en none e
    let ts ← close p.t
    let q ← ty ks ws (bind en s ts) x b
    if x = none then none else some ⟨q.t, false, p.ns ++ nats s ts ++ q.ns⟩
  | .pair cs => (tys ks ws en x false cs).bind fun (ts, ns) => if ts.any (· = .n) then none else some ⟨.ty ts, false, ns⟩
  | .call i as => (tys ks ws en (some .u) (ks.getD i 0 == 1) as).bind fun (_, ns) => fit x ⟨.ty (List.replicate (ws.getD i 1) .u), false, ns⟩
  | .prim p as => (tys ks ws en (some .u) false as).bind fun (_, ns) => fit x ⟨.ty [if p = 1 then .n else .u], false, ns⟩
  | .loop z s => do
    let p ← ty ks ws en (some .u) z
    let q ← ty ks ws en (some .u) s
    some ⟨.ty [], false, p.ns ++ q.ns⟩
  | .cont e => (ty ks ws en (some .u) e).map fun s => ⟨.ty [], false, s.ns⟩
/-- fields or arguments, each of the type `x`; `f`: the first one is a loop's counter, a Nat -/
def tys (ks ws : List Nat) (en : List Ty) (x : Option Ty) (f : Bool) : List Nd → Option (List Ty × List Nat)
  | [] => some ([], [])
  | c :: cs => do
    let p ← ty ks ws en (if f then some .n else x) c
    let (ts, ns) ← tys ks ws en x false cs
    some ((← close p.t) ++ ts, p.ns ++ ns)
end

/-- a def's slots that hold a Nat; `none`: rejected.  A loop's slot 0 is its counter, a Nat -/
def natsD (ks ws : List Nat) (d : DefA) : Option (List Nat) :=
  let us := List.replicate d.npw Ty.u
  if NumSpec.nilOk R d.body then (ty ks ws (if d.kind = 1 then .n :: us.drop 1 else us) (some .u) d.body).map (·.ns) else none

/-- **the program's plain numbers mean what Lean's mean** -/
def numOkP (p : List DefA) : Bool := p.all fun d => (natsD (p.map (·.kind)) (p.map (·.nres)) d).isSome
end NumLoc

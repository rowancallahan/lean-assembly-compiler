/- Nano/Parser/NumLoc: THE NUMBER RULE (Testing/notes/NUM_RULE.md; code: Nano/Parser/NumLC.lean).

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

The rule describes Lean 4.35.0-rc3 as tested, not as proved.  AFTER A LEAN UPDATE rerun the tests against Lean (Testing/notes/LEAN_UPDATE.md).

`ty` goes through the def once, in source order, and collects the slots (variables) that hold a Nat; the parser gives every variable its own slot.
Shapes (how many words, word or buffer) are the parser's business.  With Nat in the language the same pass would give each operator its type. -/
import Nano.Parser.NumSpec
namespace NumLoc
open ParSpec

/-- what is known of an expression: only plain numbers (`ar`: with an operator), a Nat, no Nat (`um`: an operator tree that has a plain number in it).
Also what is known from outside: `num` nothing, `nat`, `u` -/
inductive T | num | ar | nat | u | um deriving DecidableEq, Repr

/-- an expression of type `t` where the surroundings ask for `x` -/
def fit : T → T → Option T
  | .num, t => some t
  | .nat, .num | .nat, .nat => some .nat
  | .nat, _ => none
  | _, .nat => none
  | _, _ => some .u

/-- the operands of one operator or comparison (`ev`: the right one holds a shift or a `let`) -/
def join (ev : Bool) : T → T → Option T
  | .num, .num => some .num
  | .num, .ar | .ar, .num | .ar, .ar => some .ar
  | .nat, .nat | .nat, .num | .num, .nat => some .nat
  | .nat, _ | _, .nat => none
  | .u, .u => some .u
  | .u, _ => some .um
  | _, _ => if ev then none else some .um

/-- the result of an operator on operands of the common type `t`: no arithmetic on Nats -/
def opT : T → Option T
  | .num => some .ar
  | .nat => none
  | t => some t

/-- the branches of an `if` with no type from outside (`ev`: the else-branch holds a shift or a `let`) -/
def branch (ev : Bool) (p q : T) : Option T :=
  (join (ev && (p == .num || p == .ar)) p q).map fun t => if t = .um then .u else t

mutual
/-- a shift or a `let` somewhere in the expression -/
def ev : Nd → Bool
  | .bin op a b => NumSpec.isShift op || ev a || ev b
  | .ite _ a b t e => ev a || ev b || ev t || ev e
  | .letE .. => true
  | .pair cs | .call _ cs | .prim _ cs => evs cs
  | .loop z s => ev z || ev s
  | .cont e => ev e
  | _ => false
def evs : List Nd → Bool
  | [] => false
  | c :: cs => ev c || evs cs
end

mutual
/-- the type of an expression where the surroundings ask for `x`, and the Nat slots after it (`N`: before it); `none`: rejected.
`ks`: each def's kind (1: its first argument is a Nat) -/
def ty (ks : List Nat) (N : List Nat) (x : T) : Nd → Option (T × List Nat)
  | .const _ => (fit x .num).map (·, N)
  | .loc s _ => (fit x (if s ∈ N then .nat else .u)).map (·, N)
  | .bin op a b => do
    let (p, N) ← ty ks N .num a
    let (q, N) ← ty ks N .num b
    let t ← if NumSpec.isShift op then (if (p = .u ∨ p = .um) ∧ q ≠ .nat then some .u else none) else (join (ev b) p q).bind opT
    (fit x t).map (·, N)
  | .ite _ a b t e => do
    let (p, N) ← ty ks N .num a
    let (q, N) ← ty ks N .num b
    if join (ev b) p q ∈ [none, some .ar] then none else
    let (p, N) ← ty ks N x t
    let (q, N) ← ty ks N x e
    if x = .num then (branch (ev e) p q).map (·, N) else some (q, N)
  | .letE s _ v b => do
    let (p, N) ← ty ks N .num v
    if x = .num ∨ p = .ar then none else ty ks (if p = .num ∨ p = .nat then N ++ [s] else N) x b
  | .pair cs => if x = .nat then none else (tys ks N x false cs).map (.u, ·)
  | .call i as => if x = .nat then none else (tys ks N .u (ks.getD i 0 == 1) as).map (.u, ·)
  | .prim p as => (fit x (if p = 1 then .nat else .u)).bind fun t => (tys ks N .u false as).map (t, ·)
  | .loop z s => if x = .nat then none else (ty ks N .u z).bind fun (_, N) => (ty ks N .u s).map (.u, ·.2)
  | .cont e => if x = .nat then none else (ty ks N .u e).map (.u, ·.2)
/-- fields or arguments, no Nat among them but the first one if `f` (a loop's counter) -/
def tys (ks : List Nat) (N : List Nat) (x : T) (f : Bool) : List Nd → Option (List Nat)
  | [] => some N
  | c :: cs => do
    let (p, N) ← ty ks N (if f then .nat else x) c
    if f ∨ p = .u ∨ p = .um then tys ks N x false cs else none
end

/-- a def's slots that hold a Nat; `none`: rejected.  A loop's slot 0 is its counter, a Nat -/
def natsD (ks : List Nat) (d : DefA) : Option (List Nat) :=
  if NumSpec.nilOk (2 ^ 24) d.body then (ty ks (if d.kind = 1 then [0] else []) .u d.body).map (·.2) else none

/-- **the program's plain numbers mean what Lean's mean** -/
def numOkP (p : List DefA) : Bool := p.all fun d => (natsD (p.map (·.kind)) d).isSome
end NumLoc

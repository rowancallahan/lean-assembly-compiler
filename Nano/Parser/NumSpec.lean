/- Nano/Parser/NumSpec: THE NUMBER RULE (Testing/notes/NUM_RULE.md; code: Nano/Parser/NumC.lean).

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

`ty` goes through the def once, in source order, and collects the slots (variables) that hold a Nat; the parser gives every variable its own
slots (proved: `ParSpec.refParse_slots`, Nano/Parser/SlotsP.lean), so one list per def is enough: no slot is ever a Nat here and a UInt64 there.
Shapes (how many words, word or buffer) are the parser's business.  With Nat in the language the same pass would give each operator its type. -/
import Nano.Parser.ParSpec
namespace NumSpec
open ParSpec

/-- `<<<`, `>>>` -/
def isShift (op : Nat) : Bool := op == 6 || op == 7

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
  | .bin op a b => isShift op || ev a || ev b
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
    let t ← if isShift op then (if (p = .u ∨ p = .um) ∧ q ≠ .nat then some .u else none) else (join (ev b) p q).bind opT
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

/-- the nodes of `e`, pre-order -/
def nodes : Nat → Nd → List Nd
  | 0, _ => []
  | f + 1, e => e :: (match e with
    | .bin _ a b => [a, b] | .ite _ a b t e => [a, b, t, e] | .letE _ _ v b => [v, b] | .pair cs => cs
    | .call _ as => as | .prim _ as => as | .loop z s => [z, s] | .cont e => [e] | _ => []).flatMap (nodes f)

/-- the result leaves of `e`: through `if` branches, let bodies and tuple fields -/
def rl : Nat → Nd → List Nd
  | f + 1, .ite _ _ _ t e => rl f t ++ rl f e
  | f + 1, .letE _ _ _ b => rl f b
  | f + 1, .pair cs => cs.flatMap (rl f)
  | _, e => [e]

/-- the empty list `[]` (also `bnew`: the same node) -/
def isNil : Nd → Bool
  | .prim p _ => p == 5
  | _ => false

/-- slot `s` is the buffer operand of a buffer prim (`bsize`, `bget`, `bset`, `bpush`) -/
def bufAt (s : Nat) : Nd → Bool
  | .prim p (.loc s' _ :: _) => (p == 6 || p == 7 || p == 8 || p == 9) && s' == s
  | _ => false

/-- a node that is no let whose value has `[]` as a result leaf.  `let b := bnew; …` is allowed when `b` is the buffer
operand of a buffer prim somewhere in the body: the parser's types (ParSpec `tyMatch`) then say that the value is
`bnew`, not `[]`, and `bnew` has its type at once -/
def nilN (f : Nat) : Nd → Bool
  | .letE s _ v b => !(rl f v).any isNil || (isNil v && (nodes f b).any (bufAt s))
  | _ => true

/-- NIL LETS.  `let t := (if c then [] else []); …`, `let (p, q) := ([], 1); …`, `match (if c then [] else []) with …`:
Lean gives `[]` the type `List ?α` and finds `?α` only if a later use of the variable fixes it; otherwise it rejects
the def (`don't know how to synthesize implicit argument α`).  nano rejects every let whose value has `[]` as a result
leaf (through `if` branches, let bodies, `match` arms, tuple fields), used later or not, except `let b := bnew`
with `b` used as a buffer (`nilN`).  (`DsSpec.noNilLet` is the
token form of the plain case `let t := []`.) -/
def nilOk (f : Nat) (e : Nd) : Bool := (nodes f e).all (nilN f)

/-- a def's slots that hold a Nat; `none`: rejected.  A loop's slot 0 is its counter, a Nat -/
def natsD (ks : List Nat) (d : DefA) : Option (List Nat) :=
  if nilOk (2 ^ 24) d.body then (ty ks (if d.kind = 1 then [0] else []) .u d.body).map (·.2) else none

def numOkD (ks : List Nat) (d : DefA) : Bool := (natsD ks d).isSome

/-- a plain number -/
def isC : Nd → Bool | .const _ => true | _ => false
/-- the body of `def @ (a : UInt64) : UInt64 := a` -/
def isId : Nd → Bool | .loc 0 1 => true | _ => false
/-- a plain number is directly an operand of an operator (no shift) or a branch: it waits for its type (`b + 1`) -/
def numN : Nd → Bool
  | .bin op a b => !isShift op && (isC a || isC b)
  | .ite _ _ _ t e => isC t || isC e
  | _ => false

/-- a block with such a number in the value of a let of its spine (`match b + 1 with …` is a let of `b + 1`) -/
def waits (f : Nat) : Nd → Bool
  | .letE _ _ v b => (nodes f v).any numN || waits f b
  | _ => false

/-- a node that is no `let y := @ (E); …` where `E` waits (`@`: the def 0, `openP`) -/
def openN (f : Nat) : Nd → Bool
  | .letE _ _ (.call i [e]) _ => !(i == 0 && waits f e)
  | _ => true

/-- OPEN LETS.  `let y : UInt64 := match b + 1 with …; if y < 5 then …` (AscSpec: `let y := @ (match …)`): Lean postpones the
match until the 1 has its type, meets the comparison while y's value is still open, and rejects the def (`typeclass
instance problem is stuck`).  nano rejects the let itself, whatever follows.  Way out: `let s : UInt64 := b + 1` first.
Only a program whose def 0 is `@` is looked at (or one that starts with the same identity function) -/
def openP (f : Nat) (p : List DefA) : Bool :=
  match p with
  | [] => true
  | d :: _ => !isId d.body || p.all fun d => (nodes f d.body).all (openN f)

/-- **the program's plain numbers mean what Lean's mean** -/
def numOkP (p : List DefA) : Bool := p.all (numOkD (p.map (·.kind))) && openP (2 ^ 24) p
end NumSpec

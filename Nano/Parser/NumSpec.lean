/- Nano/Parser/NumSpec: THE NUMBER RULE (Testing/notes/NUM_RULE.md; code: Nano/Parser/NumC.lean).

Lean gives a plain number a type late, from its surroundings, and `Nat` if nothing decides.  The parser (ParSpec) reads the types off: it must give each number the
type that Lean gives it.  This rule refuses the programs where Lean's order of decisions could give another one.  Nothing waits here:

  A plain number gets a type other than Nat only
  (a) where the type is known from outside: an argument, a def's result, a branch or the end of a `let` block there, a shift amount; or
  (b) in an operator tree or comparison with an operand whose type is known, if no operand to its right contains a shift, a `let` or a `match`.
  Everywhere else it is a Nat, and a `let` fixes the type of its variable at once: `let k := 3` makes `k` a Nat for good.
  That UInt64 and Nat never mix, that there is no arithmetic on Nats and no Nat in a tuple is the parser's business, not looked at here.

A type is known at once for: a variable, a call, a primitive, a shift or operator tree with such an operand, an `if` with such a branch.  It is
NOT known for a block (`let`, and so `match`, which is a `let` after desugaring): Lean may postpone it.  A block is accepted only in (a), also if it
holds nothing but numbers: `let k := (match 3 with | 63 => 3 | _ => 64); if k < 5 …` is an error in Lean.

The rule describes Lean 4.35.0-rc3 as tested, not as proved.  AFTER A LEAN UPDATE rerun the tests against Lean (Testing/notes/LEAN_UPDATE.md).

Shapes (how many words, word or buffer) are the parser's business too. -/
import Nano.Parser.ParSpec
namespace NumSpec
open ParSpec

/-- `<<<`, `>>>` -/
def isShift (op : Nat) : Bool := op == 6 || op == 7

/-- what is known of an expression: only plain numbers (`ar`: with an operator), a known type (`um`: an operator tree that has a plain number in it).
Also what is known from outside: `num` nothing, `u` something.  Which type it is, UInt64 or Nat, is the parser's business -/
inductive T | num | ar | u | um deriving DecidableEq, Repr

/-- an expression of type `t` where the surroundings ask for `x` -/
def fit : T → T → T
  | .num, t => t
  | _, _ => .u

/-- the operands of one operator or comparison (`ev`: the right one holds a shift or a `let`) -/
def join (ev : Bool) : T → T → Option T
  | .num, .num => some .num
  | .num, .ar | .ar, .num | .ar, .ar => some .ar
  | .u, .u => some .u
  | .u, _ => some .um
  | _, _ => if ev then none else some .um

/-- the result of an operator on operands of the common type `t` -/
def opT : T → T
  | .num => .ar
  | t => t

/-- the branches of an `if` with no type from outside (`ev`: the else-branch holds a shift or a `let`) -/
def branch (ev : Bool) (p q : T) : Option T :=
  (join (ev && (p == .num || p == .ar)) p q).map fun t => if t = .um then .u else t

mutual
/-- a shift or a `let` somewhere in the expression -/
def ev : Nd → Bool
  | .bin op a b => isShift op || ev a || ev b
  | .ite _ a b t e => ev a || ev b || ev t || ev e
  | .letE .. => true
  | .pair [.pair [.pair [.pair [.prim 7 _]]]] => true
  | .pair [.pair [.pair [a]]] => ev a
  | .pair cs | .call _ cs | .prim _ cs => evs cs
  | .loop z s => ev z || ev s
  | .cont e => ev e
  | _ => false
def evs : List Nd → Bool
  | [] => false
  | c :: cs => ev c || evs cs
end

/-- what the fields of a tuple are asked for: `x`; one field is a list's `rd`, `len`, `len'` (`ParSpec.bltNd`, its 255 has a type) or a conversion (`ParSpec.mark`), whose operand Lean reads without a type from outside -/
def one (x : T) : List Nd → T
  | [.const _] => .u
  | [_] => .num
  | _ => x

mutual
/-- the type of an expression where the surroundings ask for `x`; `none`: rejected -/
def ty (x : T) : Nd → Option T
  | .const _ => some (fit x .num)
  | .loc _ _ => some (fit x .u)
  | .bin op a b => do
    let p ← ty .num a
    let q ← ty .num b
    let t ← if isShift op then (if p = .u ∨ p = .um then some .u else none) else (join (ev b) p q).map opT
    some (fit x t)
  | .ite _ a b t e => do
    let p ← ty .num a
    let q ← ty .num b
    if join (ev b) p q ∈ [none, some .ar] then none else
    let p ← ty x t
    let q ← ty x e
    if x = .num then branch (ev e) p q else some q
  | .letE _ _ v b => do
    let p ← ty .num v
    if x = .num ∨ p = .ar then none else ty x b
  | .pair [.bin op a b] => if op < 9 then (if tys .num [.bin op a b] then some .u else none) else do   -- `/`, `%` on Nats (`ParSpec.natNd`)
    let p ← ty .num a
    let q ← ty .num b
    let t ← (join (ev b) p q).map opT
    some (fit x t)
  | .pair cs => if tys (one x cs) cs then some .u else none
  | .call _ as => if tys .u as then some .u else none
  | .prim q [a, b] => if q < 11 then (if tys .u [a, b] then some .u else none) else do   -- `+ - *` on Nats
    let p ← ty .num a
    let q ← ty .num b
    let t ← (join (ev b) p q).map opT
    some (fit x t)
  | .prim _ as => if tys .u as then some .u else none
  | .loop z s => (ty .u z).bind fun _ => (ty .u s).map fun _ => .u
  | .cont e => (ty .u e).map fun _ => .u
/-- fields or arguments: each has a type -/
def tys (x : T) : List Nd → Bool
  | [] => true
  | c :: cs => match ty x c with
    | some .u | some .um => tys x cs
    | _ => false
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

/-- the branches of `e`: through `if` only -/
def br : Nat → Nd → List Nd
  | f + 1, .ite _ _ _ t e => br f t ++ br f e
  | _, e => [e]

/-- a variable, a call or a primitive that is not `[]`: Lean knows its type at once -/
def known : Nd → Bool
  | .loc .. | .call .. => true
  | .prim p _ => p != 5
  | _ => false

/-- each branch of `v` is `[]` or `known` (so none is a block or a tuple), and one is `known`: `if c then f x else []`.  Lean takes the type of `[]` from that one -/
def nilIf (f : Nat) (v : Nd) : Bool := (br f v).all (fun l => isNil l || known l) && (br f v).any known

/-- a node that is no let whose value has `[]` as a result leaf.  `let b := bnew; …` is allowed when `b` is the buffer
operand of a buffer prim somewhere in the body: the parser's types (ParSpec `tyMatch`) then say that the value is
`bnew`, not `[]`, and `bnew` has its type at once.  `let g := if c then f x else []; …` is allowed by `nilIf` -/
def nilN (f : Nat) : Nd → Bool
  | .letE s _ v b => !(rl f v).any isNil || (isNil v && (nodes f b).any (bufAt s)) || nilIf f v
  | _ => true

/-- NIL LETS.  `let t := (if c then [] else []); …`, `let (p, q) := ([], 1); …`, `match (if c then [] else []) with …`:
Lean gives `[]` the type `List ?α` and finds `?α` only if a later use of the variable fixes it; otherwise it rejects
the def (`don't know how to synthesize implicit argument α`).  nano rejects every let whose value has `[]` as a result
leaf (through `if` branches, let bodies, `match` arms, tuple fields), used later or not, except `let b := bnew`
with `b` used as a buffer (`nilN`) and an `if` with a branch of a known type (`nilIf`).  (`DsSpec.noNilLet` is the
token form of the plain case `let t := []`.) -/
def nilOk (f : Nat) (e : Nd) : Bool := (nodes f e).all (nilN f)

def numOkD (d : DefA) : Bool := nilOk (2 ^ 24) d.body && (ty .u d.body).isSome

/-- a plain number -/
def isC : Nd → Bool | .const _ => true | _ => false
/-- a plain number is directly an operand of an operator (no shift) or a branch: it waits for its type (`b + 1`) -/
def numN : Nd → Bool
  | .bin op a b => !isShift op && (isC a || isC b)
  | .prim q [a, b] => decide (10 < q) && (isC a || isC b)
  | .ite _ _ _ t e => isC t || isC e
  | _ => false

/-- a block with such a number in the value of a let of its spine (`match b + 1 with …` is a let of `b + 1`) -/
def waits (f : Nat) : Nd → Bool
  | .letE _ _ v b => (nodes f v).any numN || waits f b
  | _ => false

/-- def `i` is an identity function on one word that nano wrote (`ParSpec.kindOf`) -/
def isAt (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => d.kind == 2 && d.nres == 1
/-- a node that is no `let y := @ (E); …` where `E` waits -/
def openN (f : Nat) (p : List DefA) : Nd → Bool
  | .letE _ _ (.call i [e]) _ => !(isAt p i && waits f e)
  | _ => true

/-- OPEN LETS.  `let y : UInt64 := match b + 1 with …; if y < 5 then …` (AscSpec: `let y := @ (match …)`): Lean postpones the
match until the 1 has its type, meets the comparison while y's value is still open, and rejects the def (`typeclass
instance problem is stuck`).  nano rejects the let itself, whatever follows.  Way out: `let s : UInt64 := b + 1` first.
`@` is known by its kind, which the parser gives it for its name: a user's own identity function is an ordinary call, whose argument type Lean knows at once -/
def openP (f : Nat) (p : List DefA) : Bool := p.all fun d => (nodes f d.body).all (openN f p)

/-- **the program's plain numbers mean what Lean's mean** -/
def numOkP (p : List DefA) : Bool := p.all numOkD && openP (2 ^ 24) p
end NumSpec

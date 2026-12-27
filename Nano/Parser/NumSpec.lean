/- Nano/Parser/NumSpec: the NUMERAL TYPING check of a parsed program (owner-approved Nat step 1; notes in
Testing/notes/archive: EXPR.md §7 "Step 1 spec", SYNTAX_EXP.md "Nat step 1").  TRUSTED: `numOkP` is a conjunct of `pOf`.
Checked on Lean 4.34.1; of these rules only DEFAULT EVENTS was re-checked on 4.35.0-rc3 (the source lines cited are 4.34.1's).  Lean gives a numeral an open
type `?α` (`OfNat ?α n`) and defaults it to Nat last (`instOfNatNat`, Init/Prelude.lean:1280).  `+ - * &&& |||` are
`binop%` and `== <` are `binrel%` (Init/Notation.lean:302-309, 390, 394): one type for the whole operator tree or
comparison (Lean/Elab/Extra.lean).  `<<< >>>` are plain applications (Notation.lean:289-290).  nano computes every
numeral as a UInt64 word, so a program is accepted only when Lean gives each numeral the same meaning:
* CLASSES.  A literal-only expression (numerals, slots bound to one, operators/ifs/lets over them) is a GROUP; groups
  sharing a let slot are one class.  A class is UInt64 if a member meets a UInt64 position (an operator or comparison
  with a typed operand, a UInt64 parameter, prim argument, result or tuple field), Nat if it meets a fuel argument, and
  Nat by default.  Rejected: a class with both demands; a Nat class doing arithmetic (bignum Nat is not implemented);
  a literal-only shift operand.  Accepted Nat classes only compare and select literals below 2^64 (the lexer rejects
  larger numerals), where the word values agree with Lean's Nat.
* ELABORATION ORDER (shape rules, SYNTAX_EXP.md "B"): Lean postpones `match`, which after desugaring is
  a let; so no let on the result spine (if branches, let bodies) of an operator, comparison or shift operand
  (LEAN_DIFF M15, M16; the shift amount too: no type is expected there, VAR_SHIFT.md); no literal operand left of an operand holding a shift (`reach`) in an operator tree or
  comparison (M12); where no type is
  expected (a let value or tuple field, an operand), no `if` with a literal branch and a branch that waits, nor
  with a literal then-branch and a default event (below) in the else-branch (`mixIte`);
  and no shift whose left operand waits, i.e. has no type yet: a let, a slot bound to a waiting value, or an operator
  tree or `if` whose operands all wait or are literals, some waiting (`lateOk`); nor a let value or tuple field that
  waits and has a literal operand (`wl`: as a desugared `match` discriminant, LEAN_DIFF M17).
* DEFAULT EVENTS (checked on Lean 4.35.0-rc3, Testing/notes/STRICT_GAPS.md).  Two places of Lean's elaborator run the
  default instances on EVERY numeral whose type is still open, not only their own: a shift whose result type is not
  yet known (`elabAppArgs`, the result is an `outParam`: Lean/Elab/App.lean, `synthesizeSyntheticMVarsUsingDefault`) and
  a `match` after its arms are elaborated (`elabMatchAux`, Lean/Elab/Match.lean; a tuple `let` is a `match`, and after
  desugaring a `match` is a let).  A numeral that is still open then becomes a Nat for good.  So (a) `reach` also holds
  for a let: no literal operand left of an operand holding a shift or a let, and no literal then-branch before an
  else-branch holding one where no type is expected (`mixIte`); and (b) a def with a let-bound numeral that is a
  UInt64 (a group with a slot and UInt64 evidence; a numeral that stays a Nat is not hurt by an event) has no event that can reach a waiting let (`evt`).  Scoped, in elaboration order: a let WAITS
  (on the tail walk from the end of its value on, elsewhere from its own node on) if the value has no type at once (`typedV`: a prim, a call, a parameter, or an
  operator on one of these as left operand); `d` holds the waiting lets (none, one one-word let, more).  Off the tail
  walk (the body; a let's body; an else-branch; the two arms of a loop: there Lean has nothing left to elaborate
  after it) a `hit` is: a let while a let waits (it may be a `match`; as an argument Lean elaborates a `match` with
  defaulting); a tuple let or match-like let whose own value has no type at once; a shift, while a let waits, whose
  amount has no type at once (a typed amount needs no default instance) and is not the one waiting let itself
  (`let k := 65; a <<< k`: the shift types `k`).  A `match` with a literal
  pattern whose discriminant has no type yet makes the discriminant a Nat at once (`match 31 with | 5 => a | p => p`,
  `let v := 3; match v with | 2 => a | _ => v`: Lean rejects); after desugaring that is a let whose body starts with
  `if literal == slot` (`mLike`: the literal stands left in a desugared `match`, right in most hand-written tests; also the or-pattern and two-scrutinee forms, and a later arm of the chain), so (b)
  also counts such a let on the tail walk as an event unless its value is typed at once.  Comparisons shield what is
  outside them (`binrel%` runs under `withSynthesizeLight`), so the conditions on the tail walk are not searched.
  Conservative: `typedV` is a shape test, so a let of a typed local (`let c := a; …`) counts as waiting. -/
import Nano.Parser.ParSpec
namespace NumSpec
open ParSpec

def isShift (op : Nat) : Bool := op == 6 || op == 7

/-- `env` with the words `ws` stored from slot `s` on -/
def setW (env : List Bool) (s : Nat) (ws : List Bool) : List Bool :=
  (List.range (max env.length (s + ws.length))).map fun i =>
    if s ≤ i ∧ i < s + ws.length then ws.getD (i - s) false else env.getD i false

/-- per word of the value: literal-only?  (`env`: per slot; `ws`: each def's result width) -/
def lw : Nat → List Nat → List Bool → Nd → List Bool
  | 0, _, _, _ => []
  | _ + 1, _, _, .const _ => [true]
  | _ + 1, _, env, .loc s w => (List.range w).map fun i => env.getD (s + i) false
  | f + 1, ws, env, .bin op a b => [!isShift op && (lw f ws env a).getD 0 false && (lw f ws env b).getD 0 false]
  | f + 1, ws, env, .ite _ _ _ t e => List.zipWith (· && ·) (lw f ws env t) (lw f ws env e)
  | f + 1, ws, env, .letE s _ v b => lw f ws (setW env s (lw f ws env v)) b
  | f + 1, ws, env, .pair cs => cs.attach.flatMap fun ⟨c, _⟩ => lw f ws env c
  | _ + 1, ws, _, .call id _ => List.replicate (ws.getD id 1) false
  | _ + 1, _, _, _ => [false]

def isL (f : Nat) (ws : List Nat) (env : List Bool) (e : Nd) : Bool := lw f ws env e == [true]

/-- a let on the result spine (if branches, let bodies): possibly a desugared `match` -/
def spineLet : Nat → Nd → Bool
  | 0, _ => true
  | _ + 1, .letE .. => true
  | f + 1, .ite _ _ _ t e => spineLet f t || spineLet f e
  | _ + 1, _ => false

/-- a shift, or what Lean elaborates after one: an operator tree with such a leaf, an `if` with such a then-branch, a
let with such a body -/
def post : Nat → Nd → Bool
  | f + 1, .bin op a b => isShift op || post f a || post f b
  | f + 1, .ite _ _ _ t _ => post f t
  | f + 1, .letE _ _ _ b => post f b
  | _, _ => false

/-- `e` holds a shift node or a let (anywhere below, `if` conditions included): a default event (header), so a
literal operand left of `e` in an operator tree or comparison is defaulted to Nat first (also through `if` branches and
call / prim arguments, LEAN_DIFF M12; conditions are over-approximated) -/
def reach : Nat → Nd → Bool
  | 0, _ => false
  | f + 1, e => (match e with | .bin op _ _ => isShift op | .letE .. => true | _ => false) || (match e with
    | .bin _ a b => [a, b] | .ite _ a b t e => [a, b, t, e] | .letE _ _ v b => [v, b] | .pair cs => cs
    | .call _ as => as | .prim _ as => as | .loop z s => [z, s] | .cont e => [e] | _ => []).any (reach f)

/-- an `if` Lean cannot type where no type is expected: one branch literal-only, the other waits (a let on its
result spine; for the else-branch also `post`), or the then-branch literal-only and a default event anywhere in the
else-branch (`reach`: the numeral is still open when Lean elaborates the else-branch) -/
def mixIte (f : Nat) (ws : List Nat) (env : List Bool) : Nd → Bool
  | .ite _ _ _ t e => (isL f ws env t && (spineLet f e || post f e || reach f e)) || (isL f ws env e && spineLet f t)
  | _ => false

/-- the operands of the operator tree at `e` (non-shift operators are inner nodes) -/
def leaves : Nat → Nd → List Nd
  | f + 1, .bin op a b => if isShift op then [.bin op a b] else leaves f a ++ leaves f b
  | _, e => [e]

/-- the operands `x`, `y` of an `==` test slot `s` against a literal, as the arms of a desugared `match` do
(Nano/Lexer/DsSpec.lean): `3 == s`; an or-pattern `(if 3 == s then s else 7) == s`; two scrutinees
`(if 3 == s then (if 7 == s' then 1 else 0) else 0) == 1` (`pat2`: the inner test).  A hand-written `s == 3` is not
one of these; a hand-written `3 == s` is taken for one -/
def pat2 (s : Nat) : Nd → Bool
  | .ite _ (.const _) (.loc s' _) _ _ => s' == s
  | _ => false
def pat (s : Nat) : Nd → Nd → Bool
  | .const _, .loc s' _ => s' == s
  | .ite _ (.const _) (.loc s' _) t _, _ => s' == s || pat2 s t
  | _, _ => false
/-- an `if` chain (the arms of a `match`) tests slot `s` against a literal -/
def tst (s : Nat) : Nat → Nd → Bool
  | f + 1, .ite c x y _ e => (c == 1 && pat s x y) || tst s f e
  | _, _ => false
/-- the body of a let of slot `s` is like a desugared `match` with a literal pattern for `s`: an `if` chain testing
`s` against a literal, possibly after one more let (the second scrutinee).  Lean makes a scrutinee with no type yet
a Nat if some arm has a literal pattern for it (`let v := 3; match a, v with | 1, _ => a | _, 2 => b | _, _ => v`:
rejected) -/
def mLike (s f : Nat) : Nd → Bool
  | .letE _ _ _ b => tst s f b
  | e => tst s f e
/-- an operand Lean has a type for at once (`np`: the parameter slots are those below `np`; a let's slot is not): a
prim, a call, a parameter -/
def typedL (np : Nat) : Nd → Bool
  | .prim .. => true
  | .call .. => true
  | .loc s _ => s < np
  | _ => false
/-- a let value Lean has a type for at once: `typedL`, or an operator on a `typedL` left operand -/
def typedV (np : Nat) : Nd → Bool
  | .bin _ a _ => typedL np a
  | e => typedL np e

/-- the lets in scope whose value may still wait for a type: `0` none, `s + 2` only the one-word let of slot `s`,
`1` more than one (or a tuple) -/
def act (d s w : Nat) : Nat := if d == 0 && w == 1 then s + 2 else 1

/-- a default event at node `e` (off the tail walk) that can reach a numeral.  A let: when a let waits (`d`; the let
may be a desugared `match`, and as an argument Lean elaborates a `match` with defaulting:
`let k := 3; let y := h (match a with | 1 => 5 | p => p); y + k` is rejected), or when it is a tuple let or
match-like (`mLike`) and its own value has no type at once (`let t := (let (p, q) := (1, 2); p); c + t`: rejected).
A shift, when a let waits: if its amount has no type at once, other than the one waiting let itself
(`let k := 65; a <<< k`: the shift types `k`) -/
def hit (np d : Nat) : Nd → Bool
  | .letE s w v b => d != 0 || ((w != 1 || mLike s (2 ^ 24) b) && !typedV np v)
  | .bin op _ b => isShift op && d != 0 && !typedV np b && !(match b with | .loc s _ => d == s + 2 | _ => false)
  | _ => false

/-- the nodes `es` in pre-order (Lean's elaboration order) hold a `hit`; `d` is carried along.  A let passed here
whose value is not `typedV` waits from its own node on (`act`; earlier than Lean needs, so its value is searched with
it waiting); a tuple makes every earlier field wait (`1`) -/
def sc (np : Nat) : Nat → Nat → List Nd → Bool
  | _, _, [] => false
  | 0, _, _ => true
  | f + 1, d, e :: r =>
    hit np d e ||
    match e with
    | .letE s w v b => sc np f (if typedV np v then d else act d s w) (v :: b :: r)
    | .pair cs => sc np f 1 (cs ++ r)
    | .bin _ a b => sc np f d (a :: b :: r)
    | .ite _ a b t e => sc np f d (a :: b :: t :: e :: r)
    | .call _ as => sc np f d (as ++ r)
    | .prim _ as => sc np f d (as ++ r)
    | .loop z s => sc np f d (z :: s :: r)
    | .cont e => sc np f d (e :: r)
    | _ => sc np f d r

/-- the tail walk from `e` meets a default event that can reach a waiting let (`d`: those in scope): a `hit` below a
let's value or a then-branch, or below the expression the walk ends in (a let on the walk itself is none: Lean has
nothing left to elaborate after its body; it waits from the end of its value on), or a match-like let (`mLike`) -/
def tl (np : Nat) : Nat → Nat → Nd → Bool
  | f + 1, d, .letE s w v b => sc np f d [v] || (mLike s f b && !typedV np v) ||
      tl np f (if typedV np v then d else act d s w) b
  | f + 1, d, .ite _ _ _ t e => sc np f d [t] || tl np f d e
  | f, d, e => sc np f d [e]

/-- a def body has a default event: the tail walk of the body, or of each arm of a loop -/
def evt (np f : Nat) : Nd → Bool
  | .loop z s => tl np f 0 z || tl np f 0 s
  | e => tl np f 0 e

/-- the order and spine rules for the operands `ls` of one operator tree or comparison -/
def shapeOk (f : Nat) (ws : List Nat) (env : List Bool) (ls : List Nd) : Bool :=
  !ls.any (spineLet f) && !ls.any (mixIte f ws env) &&
  !(List.range ls.length).any fun j =>
    reach f (ls.getD j (.const 0)) &&
    (ls.take j).any (isL f ws env)

/-- a group: the literal-bound slots of a literal-only expression, its demand (0 none, 1 UInt64, 2 Nat), and whether
it does arithmetic -/
structure G where
  vs : List Nat
  d : Nat
  ar : Bool

/-- groups, and whether the shape rules hold -/
abbrev R := List G × Bool
def R.app (a b : R) : R := (a.1 ++ b.1, a.2 && b.2)
def R.ok : R := ([], true)

mutual
/-- a literal-only expression: its slots and arithmetic flag (nested comparisons and lets add their own groups) -/
def litG : Nat → List Nat → List Nat → List Bool → Nd → (List Nat × Bool) × R
  | 0, _, _, _, _ => (([], false), ([], false))
  | _ + 1, _, _, _, .loc s _ => (([s], false), R.ok)
  | f + 1, ks, ws, env, .bin _ a b =>
    let (ia, ra) := litG f ks ws env a
    let (ib, rb) := litG f ks ws env b
    ((ia.1 ++ ib.1, true), ra.app rb)
  | f + 1, ks, ws, env, .ite _ a b t e =>
    let (it, rt) := litG f ks ws env t
    let (ie, re) := litG f ks ws env e
    ((it.1 ++ ie.1, it.2 || ie.2), (cmpG f ks ws env a b).app (rt.app re))
  | f + 1, ks, ws, env, .letE s w v b =>
    let (ib, rb) := litG f ks ws (setW env s (lw f ws env v)) b
    (ib, (letG f ks ws env s w v).app rb)
  | _ + 1, _, _, _, _ => (([], false), R.ok)
/-- an expression at demand `d` (`lc`: no type is expected here) -/
def col : Nat → List Nat → List Nat → List Bool → Nat → Nd → R
  | 0, _, _, _, _, _ => ([], false)
  | f + 1, ks, ws, env, d, e =>
    if isL f ws env e then
      let (i, r) := litG f ks ws env e
      (⟨i.1, d, i.2⟩ :: r.1, r.2)
    else match e with
    | .bin op a b =>
      if isShift op then
        R.app ([], !isL f ws env a && !spineLet f a && !mixIte f ws env a && !mixIte f ws env b && !spineLet f b)
          ((col f ks ws env 1 a).app (col f ks ws env 1 b))
      else
        let ls := leaves f e
        R.app ([], shapeOk f ws env ls) (ls.attach.foldr (fun ⟨l, _⟩ r => (col f ks ws env 1 l).app r) R.ok)
    | .ite c a b t el =>
      R.app ([], !(d == 0 && mixIte f ws env (.ite c a b t el)))
        ((cmpG f ks ws env a b).app ((col f ks ws env 1 t).app (col f ks ws env 1 el)))
    | .letE s w v b => (letG f ks ws env s w v).app (col f ks ws (setW env s (lw f ws env v)) d b)
    | .pair cs => cs.attach.foldr (fun ⟨c, _⟩ r => (col f ks ws env 1 c).app r) R.ok
    | .call id as => as.zipIdx.attach.foldr (fun ⟨(a, i), _⟩ r =>
        (col f ks ws env (if ks.getD id 0 == 1 && i == 0 then 2 else 1) a).app r) R.ok
    | .prim _ as => as.attach.foldr (fun ⟨a, _⟩ r => (col f ks ws env 1 a).app r) R.ok
    | .loop z s => (col f ks ws env 1 z).app (col f ks ws env 1 s)
    | .cont c => col f ks ws env 1 c
    | _ => R.ok
/-- a comparison: two literal-only operands are one group; else each literal operand is UInt64 -/
def cmpG : Nat → List Nat → List Nat → List Bool → Nd → Nd → R
  | 0, _, _, _, _, _ => ([], false)
  | f + 1, ks, ws, env, a, b =>
    let sh : R := ([], shapeOk f ws env (leaves f a ++ leaves f b))
    if isL f ws env a && isL f ws env b then
      let (ia, ra) := litG f ks ws env a
      let (ib, rb) := litG f ks ws env b
      sh.app ((⟨ia.1 ++ ib.1, 0, ia.2 || ib.2⟩ :: (ra.app rb).1, (ra.app rb).2))
    else sh.app ((col f ks ws env 1 a).app (col f ks ws env 1 b))
/-- `let s := v`: a literal-only value joins the slot's class; a tuple's literal-only fields join their slots' -/
def letG : Nat → List Nat → List Nat → List Bool → Nat → Nat → Nd → R
  | 0, _, _, _, _, _, _ => ([], false)
  | f + 1, ks, ws, env, s, _, v =>
    match v with
    | .pair cs =>
      cs.zipIdx.attach.foldr (fun ⟨(c, i), _⟩ r =>
        (if isL f ws env c then
          let (ic, rc) := litG f ks ws env c
          (⟨(s + i) :: ic.1, 0, ic.2⟩ :: rc.1, rc.2)
        else col f ks ws env 0 c).app r) R.ok
    | _ =>
      if isL f ws env v then
        let (iv, rv) := litG f ks ws env v
        (⟨s :: iv.1, 0, iv.2⟩ :: rv.1, rv.2)
      else col f ks ws env 0 v
end

/-- the slots whose class has demand `d`: a group with demand `d` or with such a slot marks all its slots
(repeated `n` times: enough for `n` slots) -/
def marked (d : Nat) (gs : List G) : Nat → List Nat → List Nat
  | 0, m => m
  | n + 1, m => marked d gs n (m ++ (gs.filter fun g => g.d == d || g.vs.any m.contains).flatMap (·.vs))

/-- the nodes of `e`, pre-order -/
def nodes : Nat → Nd → List Nd
  | 0, _ => []
  | f + 1, e => e :: (match e with
    | .bin _ a b => [a, b] | .ite _ a b t e => [a, b, t, e] | .letE _ _ v b => [v, b] | .pair cs => cs
    | .call _ as => as | .prim _ as => as | .loop z s => [z, s] | .cont e => [e] | _ => []).flatMap (nodes f)

/-- the leaves of the operand tree at `e`: through non-shift operators and `if` branches -/
def opl : Nat → Nd → List Nd
  | f + 1, .bin op a b => if isShift op then [.bin op a b] else opl f a ++ opl f b
  | f + 1, .ite _ _ _ t e => opl f t ++ opl f e
  | _, e => [e]
/-- a leaf Lean has no type for yet (`lv`: the late slots): a let (possibly a desugared `match`), a late slot -/
def leafW (lv : List Bool) : Nd → Bool
  | .letE .. => true
  | .loc s _ => lv.getD s false
  | _ => false
/-- a literal-only leaf (`le`: the literal-only slots) -/
def leafL (le : List Bool) : Nd → Bool
  | .const _ => true
  | .loc s w => w == 1 && le.getD s false
  | _ => false
/-- `e` waits: every leaf waits or is literal-only, and some leaf waits -/
def wt (f : Nat) (le lv : List Bool) (e : Nd) : Bool :=
  (opl f e).all (fun l => leafW lv l || leafL le l) && (opl f e).any (leafW lv)
/-- `e` is literal-only -/
def litE (f : Nat) (le : List Bool) (e : Nd) : Bool := (opl f e).all (leafL le)
/-- bind the `w` slots from `s` to `v`: late if `v` waits, literal-only if `v` is -/
def bind1 (f : Nat) (le lv : List Bool) (s w : Nat) (v : Nd) : List Bool × List Bool :=
  (setW le s (List.replicate w (litE f le v)), setW lv s (List.replicate w (wt f le lv v)))
/-- bind slot `s + j` to tuple field `j`, field by field -/
def bindF (f : Nat) : List Bool × List Bool → Nat → List Nd → List Bool × List Bool
  | st, _, [] => st
  | (le, lv), s, c :: cs => bindF f (bind1 f le lv s 1 c) (s + 1) cs
/-- `e` waits and has a literal-only leaf: as a `match` discriminant (a let, after desugaring) Lean defaults the literal
to Nat before the waiting leaf is typed, e.g. `let v := match b with …; match (a, 10 - v) with …` -/
def wl (f : Nat) (le lv : List Bool) (e : Nd) : Bool := wt f le lv e && (opl f e).any (leafL le)
/-- no tuple field is `wl`, field by field as `bindF` binds them -/
def wlF (f : Nat) : List Bool × List Bool → Nat → List Nd → Bool
  | _, _, [] => true
  | (le, lv), s, c :: cs => !wl f le lv c && wlF f (bind1 f le lv s 1 c) (s + 1) cs
/-- one node, in pre-order: a let binds its slots (its value, or a tuple value's fields, not `wl`); a shift's left
operand must not wait -/
def lateStep (f : Nat) : List Bool × List Bool × Bool → Nd → List Bool × List Bool × Bool
  | (le, lv, ok), .letE s _ (.pair cs) _ => let (le', lv') := bindF f (le, lv) s cs; (le', lv', ok && wlF f (le, lv) s cs)
  | (le, lv, ok), .letE s w v _ => let (le', lv') := bind1 f le lv s w v; (le', lv', ok && !wl f le lv v)
  | (le, lv, ok), .bin op a _ => (le, lv, ok && !(isShift op && wt f le lv a))
  | st, _ => st

/-- a comparison of a waiting operand with a literal: every leaf of `a` and `b` waits or is literal-only, some leaf
waits and some is literal-only -/
def lateC (f : Nat) (le lv : List Bool) : Nd → Bool
  | .ite _ a b _ _ =>
    (wt f le lv a || litE f le a) && (wt f le lv b || litE f le b) && (wt f le lv a || wt f le lv b) &&
    (litE f le a || litE f le b || wl f le lv a || wl f le lv b)
  | _ => false
/-- the number of nodes of `e` -/
def sz (f : Nat) (e : Nd) : Nat := (nodes f e).length
/-- `e` is built from `if`, literals and variables only (the test of a desugared `match` arm); with `s`: the
variables are slot `s` only -/
def tOnly (f : Nat) (s : Option Nat) (e : Nd) : Bool :=
  (nodes f e).all fun
    | .ite .. => true
    | .const _ => true
    | .loc s' _ => s.all (· == s')
    | _ => false
/-- WHERE a `lateC` comparison is rejected (`arm`).  Lean postpones a `match` or a `let` block that stands as a let
value or an operand; inside an arm of a `match` (and in the value and body of a tuple `let`, which is a `match`) a
comparison of the postponed value with a literal then makes it a Nat, and the def is rejected:
`match a with | 0 => 1 | n => let v := (match n with | 1 => a | _ => n); if v < 5 then 7 else a`.  The same lines
directly under `def … :=`, in an `if` branch or in a fuel clause are accepted.  After desugaring a `match` is
`let μ := E; if 3 == μ then A else if 4 == μ then B else C`, the tree of hand-written code, so the arms are found
from the tree.  The state for the nodes in pre-order: `sk` nodes to pass (the operands of a test), then `ar` nodes
inside an arm, then one node in mode `ch` (0: none; 2: the body of a one-word `let`; 3: the else-branch of a test),
`s`: the slot of that `let`.
- mode 2 or 3, an `if x == y` whose operands are tests (`tOnly`; in mode 3: of slot `s` only): its then-branch is an
  arm, its else-branch is in mode 3;
- mode 3, anything else: an arm (the node and all below it);
- a one-word `let` (mode 0 or 2): its value is an arm (it may be a discriminant), its body is in mode 2;
- a tuple `let`: its value and body are arms.
Wider than Lean: every then-branch after `let u := …; if u == 5 then … else …` counts as an arm, and so does every
let value. -/
def armStep (f : Nat) : Nat × Nat × Nat × Nat → Nd → Bool × (Nat × Nat × Nat × Nat)
  | (sk + 1, ar, ch, s), _ => (false, (sk, ar, ch, s))
  | (0, ar + 1, ch, s), _ => (true, (0, ar, ch, s))
  | (0, 0, ch, s), e =>
    match e with
    | .ite c x y t _ =>
      if ch != 0 && c == 1 && tOnly f (if ch == 3 then some s else none) x && tOnly f (if ch == 3 then some s else none) y
      then (false, (sz f x + sz f y, sz f t, 3, s))
      else if ch == 3 then (true, (0, sz f e - 1, 0, s)) else (false, (0, 0, 0, s))
    | .letE s' w v _ =>
      if ch == 3 then (true, (0, sz f e - 1, 0, s))
      else if w == 1 then (false, (0, sz f v, 2, s')) else (false, (0, sz f e - 1, 0, s))
    | _ => if ch == 3 then (true, (0, sz f e - 1, 0, s)) else (false, (0, 0, 0, s))
/-- `lateStep`, and in an arm (`armStep`) no `lateC` comparison -/
def lateStepM (f : Nat) : (List Bool × List Bool × Bool) × (Nat × Nat × Nat × Nat) → Nd →
    (List Bool × List Bool × Bool) × (Nat × Nat × Nat × Nat)
  | (st, m), e =>
    let r := lateStep f st e
    ((r.1, r.2.1, r.2.2 && !((armStep f m e).1 && lateC f st.1 st.2.1 e)), (armStep f m e).2)
/-- no shift's left operand waits; no let value (or tuple field) waits with a literal-only leaf; no comparison of a
waiting operand with a literal inside a `match` arm -/
def lateOk (f : Nat) (e : Nd) : Bool := ((nodes f e).foldl (lateStepM f) (([], [], true), (0, 0, 0, 0))).1.2.2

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

/-- a def's slot groups and shape verdict (`ks`, `ws`: each def's kind and result width) -/
def colD (ks ws : List Nat) (df : DefA) : List G × Bool := col (2 ^ 24) ks ws [] 1 df.body
/-- the slots of a def's groups forced to numeral class `d` (1: UInt64, 2: Nat) -/
def markD (d : Nat) (gs : List G) (df : DefA) : List Nat := marked d gs (df.nslots + 1) []

/-- **one def's numerals mean what Lean's mean** (`ks`, `ws`: each def's kind and result width) -/
def numOkD (ks ws : List Nat) (df : DefA) : Bool :=
  let (gs, shape) := colD ks ws df
  let u := markD 1 gs df
  let n := markD 2 gs df
  shape && lateOk (2 ^ 24) df.body &&
    (gs.all (fun g => g.vs.isEmpty || !(g.d == 1 || g.vs.any u.contains)) || !evt df.npw (2 ^ 24) df.body) &&
    nilOk (2 ^ 24) df.body && gs.all fun g =>
    let isU := g.d == 1 || g.vs.any u.contains
    let isN := g.d == 2 || g.vs.any n.contains
    !(isU && isN) && !(g.ar && !isU)

/-- **the program's numerals mean what Lean's mean** -/
def numOkP (p : List DefA) : Bool := p.all (numOkD (p.map (·.kind)) (p.map (·.nres)))

/-- slot `s` of a def has numeral class Nat: it is in a group, and no UInt64 evidence reaches it -/
def slotNat (ks ws : List Nat) (df : DefA) (s : Nat) : Bool :=
  let gs := (colD ks ws df).1
  gs.any (·.vs.contains s) && !(markD 1 gs df).contains s
/-- `slotNat` for slot `s` of def `i` of program `p` -/
def slotNatP (p : List DefA) (i s : Nat) : Bool :=
  match p[i]? with
  | some df => slotNat (p.map (·.kind)) (p.map (·.nres)) df s
  | none => false

end NumSpec

/- Nano/Parser/ParSpec: the REFERENCE GRAMMAR of the parser stage (Par1), independent of Par1's code.
`refParse ts = some p` (= `ParsesProgram ts p`): the Lex2 token words `ts` (format of Lex2Spec) parse to the resolved first-order program `p`
(`List DefA`: defs with npw / nslots / kind / nres and a resolved `Nd` body).  `serialize p` is the IR v2.1 word stream (Testing/notes/archive/NANO_V2_IR.md).
Written as a plain recursive descent over decoded tokens (fuel = a bound that is never reached), one clause per grammar rule:
* tokens: Lex2's tag set (Int64 4 and `≤` 21 are never produced; 22 / 24 / 25, once `≠ && ||`, are now `^^^` `/` `%`, ops 8 / 9 / 10 with Lean's
  precedences 58 / 70 / 70); idents `14 (1,b)* 0`, numbers `5` + 8 LE bytes;
* types: UInt64 / Buf / Nat = one word, `A × B` right-nested; the FIRST `List UInt8` parameter (alone in its binder group) is the implicit INPUT (width 0),
  every other `List UInt8` (later parameters, tuple components, results) is a one-word byte buffer;
* WIDTH CAP: a def's slot count (nslots) and result width are < 2^20, else rejected (see `pDef`);
* defs: `def f (a b : T) (c : U) : R := e` (kind 0, constants included: Par1 and Gen never emit kind 2) and the fuel loop
  `def f : Nat → T1 → … → Tk → R | 0, x1,…,xk => Z | n + 1, y1,…,yk => S` (kind 1; fuel = slot 0, states after; body `LOOP Z S`); callee before caller;
* expressions: `|||`55 `&&&`60 `+ -`65 `*`70 `<<< >>>`75 (left assoc; a shift amount is an operand like any other, VAR_SHIFT), `if A (==|<) B then T else E`, `let x := v; b`,
  `let (a, b) := v; b` (a at the slot, b after `width a`), tuple literals (right-nested PAIR), application by juxtaposition (atoms), prims, `[]` = BNEW;
* scoping / slots: a `let` takes the next free slot AFTER its value is parsed (never reused), `nslots` = params + all let words; the innermost binding wins
  (resolved by binding, not spelling);
* calls: arguments match the callee's parameter shapes; the input argument is dropped (width 0); self-calls only in a loop's step arm, exactly
  `f n e1..ek` with `n` the fuel binder as RESOLVED. In TAIL position (inherited into `if` branches, the `let` body, parentheses; cleared for
  conditions, operands, call arguments, `let` values, tuple fields) it becomes `CONTINUE e` (flat PAIR of the non-input states, bare when one; a loop
  whose only state is the input is rejected: CONTINUE needs a payload); elsewhere (G5) it is `CALL k (LOCAL 0 1, e1'..)`, k = this def's id (fuel =
  slot 0, which holds the predecessor), of the loop's result shape;
* the program is a non-empty def list ending in `m (x : List UInt8) : List UInt8`.
* an argument for the input parameter is the input's name, in parentheses or not: no `if` or `let` has the input as its value (its words would be lost, the
  argument is dropped).
Anything else is rejected (`none`). -/
import Nano.Lexer.Lex2Spec
namespace ParSpec

/-! ## tokens -/
inductive Tok | k (t : Nat) | num (v : Nat) | id (n : List Nat)
  deriving DecidableEq, Repr

def okTag (t : Nat) : Bool :=
  (t = 1 || t = 2 || t = 3 || t = 4 || (6 ≤ t && t ≤ 13) || (15 ≤ t && t ≤ 20) || t = 22 || t = 23 || t = 24 || t = 25 || (26 ≤ t && t ≤ 47) || t = 60)
/-- the parser also takes 21, a `def` whose first list is written `Bytes` (`BytSpec`), and the conversions 129, 130, 131 (`mark`); no word of a source text gives them -/
def okTagM (t : Nat) : Bool := okTag t || t == 21 || t == 96 || (129 ≤ t && t ≤ 150) || t == 97 || t == 98

def idn : List Nat → Option (List Nat × List Nat)
  | 0 :: r => some ([], r)
  | 1 :: b :: r => (idn r).map fun (n, r') => (b :: n, r')
  | _ => none

def bytesVal (bs : List Nat) : Nat := bs.foldr (fun b a => b + 256 * a) 0

/-- accumulating (reversed) so that long token streams run in constant stack -/
def detokA : Nat → List Nat → List Tok → Option (List Tok)
  | _, [], acc => some acc.reverse
  | 0, _, _ => none
  | f + 1, t :: r, acc =>
    if t = 5 then
      (if 8 ≤ r.length then detokA f (r.drop 8) (Tok.num (bytesVal (r.take 8)) :: acc) else none)
    else if t = 14 then (idn r).bind fun (n, r') => detokA f r' (Tok.id n :: acc)
    else if okTagM t then detokA f r (Tok.k t :: acc) else none

def detok (f : Nat) (l : List Nat) : Option (List Tok) := detokA f l []

def tokens (ts : List UInt64) : Option (List Tok) := detok (ts.length + 1) (ts.map UInt64.toNat)

/-! ## shapes, types, resolved nodes -/
/-- the elements of an array: a type, `ba` those of a `ByteArray`, and of `#[..]` before its type is known: `no` none, `lt`, `bg`, `hg` numbers below 256, below 2^32, larger -/
inductive El | uw | w32 | b8 | ba | no | lt | bg | hg deriving DecidableEq, Repr
def El.real : El → Bool | .uw | .w32 | .b8 | .ba => true | _ => false
/-- numbers `j` can be elements of an array of `k` -/
def El.fit : El → El → Bool
  | k, j => k == j || (match k, j with
    | .uw, .no | .uw, .lt | .uw, .bg | .uw, .hg | .w32, .no | .w32, .lt | .w32, .bg | .b8, .no | .b8, .lt | .lt, .no | .bg, .no | .bg, .lt | .hg, .no | .hg, .lt | .hg, .bg => true
    | _, _ => false)
/-- leaves: `uw` UInt64, `bf` Buf, `ls` List UInt8 (as a value), `nt` Nat (fuel only: numerals and `len'`), `b8` UInt8 (the word that holds it, below 256); `big`: no type that
a text can write, but a plain number from 256 on, which is no `UInt8`; `w32` UInt32, below 2^32; `huge`: a number from 2^32 on
(`OpSpec` relies on both: 2^64 - 1 beside a `UInt8` or `UInt32` must be refused, or `UInt64.add b b` for a `UInt8` `b` is accepted; test: type_place.py); `arr` an array; `ix`: a `Nat` that is known to be below 2^64 (`w.toNat`, `a.size`) -/
inductive Sh | ix | arr (k : El) | uw | bf | ls | nt | b8 | big | w32 | huge | p (a b : Sh) deriving DecidableEq, Repr
def Sh.width : Sh → Nat | .p a b => a.width + b.width | _ => 1

/-- binding / parameter kinds -/
inductive Ps | inp | fuel | sh (s : Sh) deriving DecidableEq, Repr
def Ps.width : Ps → Nat | .inp => 0 | .fuel => 1 | .sh s => s.width

/-- type of an expression: a shape, a numeral (UInt64 or Nat), the input, or `bot` (a CONTINUE: never returns) -/
inductive Ty | s (s : Sh) | lit | inp | bot deriving DecidableEq, Repr
def Ty.join : Ty → Ty → Option Ty
  | .inp, _ | _, .inp => none
  | .bot, t => some t
  | t, .bot => some t
  | .lit, .s .uw => some (.s .uw)
  | .s .uw, .lit => some (.s .uw)
  | .lit, .s .nt => some (.s .nt)
  | .s .nt, .lit => some (.s .nt)
  | .lit, .s .b8 | .s .b8, .lit => some (.s .b8)
  | .s .big, .s .uw | .s .uw, .s .big => some (.s .uw)
  | .s .big, .s .nt | .s .nt, .s .big => some (.s .nt)
  | .lit, .s .big | .s .big, .lit => some (.s .big)
  | .lit, .s .w32 | .s .w32, .lit | .s .big, .s .w32 | .s .w32, .s .big => some (.s .w32)
  | .s .huge, .s .uw | .s .uw, .s .huge => some (.s .uw)
  | .s .huge, .s .nt | .s .nt, .s .huge => some (.s .nt)
  | .lit, .s .huge | .s .huge, .lit | .s .big, .s .huge | .s .huge, .s .big => some (.s .huge)
  | .s (.arr j), .s (.arr k) => if j.fit k then some (.s (.arr j)) else if k.fit j then some (.s (.arr k)) else none
  | .lit, .s .ix | .s .ix, .lit | .s .big, .s .ix | .s .ix, .s .big | .s .huge, .s .ix | .s .ix, .s .huge => some (.s .ix)
  | a, b => if a = b then some a else none
/-- a value of shape `t` can stand where `s` is asked for: the same, or `#[..]` for a type of array, in a tuple too -/
def Sh.fit : Sh → Sh → Bool
  | .arr k, .arr j => k.fit j
  | .p a b, .p c d => a.fit c && b.fit d
  | s, t => s == t
/-- no `#[..]` without a type in it -/
def Sh.real : Sh → Bool | .arr k => k.real | .p a b => a.real && b.real | _ => true
/-- a plain number -/
def numTy (v : Nat) : Ty := if v < 256 then .lit else if v < 2 ^ 32 then .s .big else .s .huge
/-- a UInt64 operand -/
def isU : Ty → Bool | .s .uw => true | .lit => true | .s .big => true | .s .huge => true | _ => false
/-- an operand of a comparison: a UInt64 or a Nat -/
def isNum : Ty → Bool | .s .nt => true | .s .b8 => true | .s .w32 => true | .s .ix => true | t => isU t
/-- the shape of a tuple field of this type (a plain number: only where the tuple's type is known, `NumSpec`) -/
def tyShape : Ty → Option Sh
  | .s .big | .s .huge => some .uw
  | .s s => some s
  | .lit => some .uw
  | _ => none

/-- the shape a `let` gives its variable: a plain number is a Nat, for good (Lean decides at the `let`) -/
def tyLet : Ty → Option Sh | .lit => some .nt | .s .big | .s .huge => some .nt | t => (tyShape t).filter Sh.real

inductive Nd
  | const (v : UInt64) | loc (slot w : Nat) | bin (op : Nat) (a b : Nd) | ite (cmp : Nat) (a b t e : Nd)
  | letE (slot w : Nat) (v b : Nd) | pair (cs : List Nd) | call (id : Nat) (args : List Nd) | prim (p : Nat) (args : List Nd)
  | loop (z s : Nd) | cont (e : Nd)
  deriving Repr

structure DefI where
  name : List Nat
  params : List Ps
  res : Sh
  resLst : Bool
  npw : Nat
  /-- a loop's counter is always the first of `params` (slot 0); this is its place among the parameters in the source -/
  cj : Nat := 0

/-- internal order (the counter first) to source order (the counter at place `j`) -/
def mv.{u} {α : Type u} (j : Nat) : List α → List α | [] => [] | x :: xs => xs.take j ++ x :: xs.drop j
/-- source order to internal order -/
def fr.{u} {α : Type u} (j : Nat) (l : List α) : List α :=
  let j := min j (l.length - 1)
  match l[j]? with | some x => x :: l.eraseIdx j | none => l

structure Cx where
  defs : List DefI
  env : List (List Nat × Nat × Ps)
  self : Option (List Nat × List Ps)
  /-- the result shape of the loop being defined (G5: a non-tail self-call has this type) -/
  sres : Sh := .uw
  /-- the place of the counter among the loop's parameters -/
  sj : Nat := 0

/-- an operator on two bytes: a shift amount counts mod 8, and `+ - * <<<` are cut to 8 bits -/
def byteOp (op : Nat) (a b : Nd) : Nd :=
  let r := Nd.bin op a (if op = 6 ∨ op = 7 then .bin 4 b (.const 7) else b)
  if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r (.const 255) else r
/-- the same for `UInt32`: mod 32, 32 bits -/
def wordOp (op : Nat) (a b : Nd) : Nd :=
  let r := Nd.bin op a (if op = 6 ∨ op = 7 then .bin 4 b (.const 31) else b)
  if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 6 then .bin 4 r (.const 4294967295) else r
/-- an operator between two Nats, by the operator's code; `none`: Lean's has no form here (shifts and bits).  `+ - *` are the prims 11 12 13 (10 frees a list,
`Own`): `+` and `*` stop when the result is 2^64 or more, `-` gives 0 below 0.  `/` and `%` are the ones of UInt64.  The pair with one field, which no source
text gives, says that the operands are Nats: `ExprSpec` writes Lean's operator on Nat -/
def natNd (op : Nat) (a b : Nd) : Option Nd :=
  if op = 1 then some (.prim 11 [a, b]) else if op = 2 then some (.prim 12 [a, b]) else if op = 3 then some (.prim 13 [a, b])
  else if op = 9 ∨ op = 10 then some (.pair [.bin op a b]) else none

/-- the type and the node of an operator on `ta` and `tb` -/
def binTy (op : Nat) (a : Nd) (ta : Ty) (b : Nd) (tb : Ty) : Option (Nd × Ty) :=
  if isU ta ∧ isU tb then some (.bin op a b, .s .uw)
  else if ta.join tb = some (.s .b8) then some (byteOp op a b, .s .b8)
  else if ta.join tb = some (.s .w32) then some (wordOp op a b, .s .w32)
  else if isNum tb ∧ ta.join tb = some (.s .nt) then (natNd op a b).map fun e => (e, .s .nt) else none
/-- the conversions, words that no text can write: 129 (`%b w`), a word known to be below 256, 130 `(w).toUInt8`, 131 `(b).toUInt64`.  The tuple of one hides the type
outside from what is in it, as Lean does (`NumSpec.ty`); three deep, or around an operator, it is no `bltNd` -/
def hide (a : Nd) : Nd := .pair [.pair [.pair [a]]]
def mark (c : Nat) (a : Nd) (t : Ty) : Option (Nd × Ty) :=
  if t = .s .ix ∧ c = 133 then some (hide a, .s .uw) else if t = .s .ix ∧ c = 132 then some (.pair [.bin 4 a (.const 4294967295)], .s .w32) else if t = .s .ix ∧ c = 130 then some (.pair [.bin 4 a (.const 255)], .s .b8)
  else if c = 129 ∧ t = .s .uw then some (hide a, .s .b8) else if c = 130 ∧ (t = .s .uw ∨ t = .s .w32) then some (.pair [.bin 4 a (.const 255)], .s .b8)
  else if (c = 131 ∧ t = .s .b8) ∨ (c = 133 ∧ (t = .s .b8 ∨ t = .s .w32)) then some (hide a, .s .uw)
  else if c = 132 ∧ t = .s .uw then some (.pair [.bin 4 a (.const 4294967295)], .s .w32) else if c = 132 ∧ t = .s .b8 then some (hide a, .s .w32) else none

/-- the type of an element; the kind of array that a value of this type is an element of -/
def elTy : El → Ty | .uw => .s .uw | .w32 => .s .w32 | .b8 | .ba => .s .b8 | _ => .bot
def elOf : Ty → Option El | .s .uw => some .uw | .s .w32 => some .w32 | .s .b8 => some .b8 | .lit => some .lt | .s .big => some .bg | .s .huge => some .hg | _ => none
/-- an index: a `Nat` -/
def isIx : Ty → Bool | .s .ix | .lit | .s .big | .s .huge => true | _ => false
/-- a value of type `t` can be stored in an array of `k` -/
def stores (k : El) (t : Ty) : Bool := k.real && ((elOf t).any fun j => (if k = .ba then El.b8 else k).fit j)
/-- a name or `w.toNat` of a name -/
def plainIx : Nd → Bool | .loc _ _ => true | .pair [.pair [.pair [.loc _ _]]] => true | _ => false
def simpIx : Nd → Bool | .const _ => true | n => plainIx n
/-- how many operands an array mark has -/
def arrN (t : Nat) : Nat := if t = 141 ∨ t = 146 then 0 else if t = 136 ∨ t = 140 ∨ t = 150 then 3 else if t ∈ [135, 137, 142, 143, 147] then 2 else 1
/-- **an array mark on its operands**.  `a[i]!` (135) is hidden by a tuple of four (`NumSpec.ev`): Lean finds its type late; with an index that is a name, or `i.toNat`, of three.
`rp`: the def behind `Array.replicate` -/
def arrOp (t : Nat) (rp : Option Nat) : List (Nd × Ty) → Option (Nd × Ty)
  | [] => if t = 141 then some (.prim 5 [], .s (.arr .no)) else if t = 146 then some (.prim 5 [], .s (.arr .ba)) else none
  | [(a, .s (.arr k))] =>
    if t = 138 then some (hide (.prim 6 [a]), .s .ix) else if t = 144 ∧ (k = .b8 ∨ k = .ba) then some (a, .s .bf) else if t = 149 ∧ k = .ba then some (a, .s (.arr .b8)) else none
  | [(a, ta)] => if t = 139 ∧ (ta = .s .uw ∨ ta = .s .w32 ∨ ta = .s .b8) then some (hide a, .s .ix) else if t = 145 ∧ ta = .s .bf then some (a, .s (.arr .ba)) else if t = 148 ∧ ta = .s .bf then some (a, .s (.arr .b8)) else none
  | [(a, .s (.arr k)), (i, ti)] =>
    if t = 135 ∧ k.real ∧ isIx ti then some (if plainIx i then hide (.prim 7 [a, i]) else hide (.pair [.prim 7 [a, i]]), elTy k)
    else if t = 147 ∧ k = .ba ∧ isIx ti then some (hide (.prim 7 [a, i]), .s .b8)
    else if t = 137 ∧ stores k ti then some (.prim 9 [a, i], .s (.arr k))
    else if t = 142 ∨ (t = 137 ∧ k.real = false) then (elOf ti).bind fun j => if k.fit j then some (.prim 9 [a, hide i], .s (.arr k)) else if j.fit k then some (.prim 9 [a, hide i], .s (.arr j)) else none
    else none
  | [(n, tn), (v, tv)] => if t = 143 ∧ isIx tn then (elOf tv).bind fun j => rp.map fun d => (.call d [n, hide v], .s (.arr j)) else none
  | [(a, .s (.arr k)), (i, ti), (v, tv)] =>
    if (t = 136 ∨ (t = 150 ∧ k ≠ .ba)) ∧ isIx ti ∧ stores k tv then some (.prim 8 [a, i, v], .s (.arr k))
    else if (t = 136 ∨ t = 150) ∧ k.real = false ∧ isIx ti then (elOf tv).bind fun j => if k.fit j then some (.prim 8 [a, i, hide v], .s (.arr k)) else if j.fit k then some (.prim 8 [a, i, hide v], .s (.arr j)) else none
    else if t = 140 ∧ k.real ∧ k ≠ .ba ∧ isIx ti ∧ stores k tv then
      match v, a with
      | .const 0, _ => some (hide (.prim 7 [a, i]), elTy k)
      | _, .loc _ _ => if simpIx i then some (.pair [.pair [.pair [.ite 2 i (.prim 6 [a]) (.prim 7 [a, i]) v]]], elTy k) else none
      | _, _ => none
    else none
  | _ => none

abbrev Res := Option (Nd × Ty × List Tok × Nat)

def opInfo : Nat → Option (Nat × Nat)
  | 27 => some (5, 55) | 26 => some (4, 60) | 10 => some (1, 65) | 11 => some (2, 65) | 12 => some (3, 70)
  | 28 => some (6, 75) | 29 => some (7, 75) | 22 => some (8, 58) | 24 => some (9, 70) | 25 => some (10, 70) | _ => none

/-- prim signatures for tags 39..47: (prim id, parameter kinds incl. the input, result shape) -/
def primSig : Nat → Option (Nat × List Ps × Sh)
  | 39 => some (1, [.inp], .nt) | 40 => some (2, [.inp, .sh .uw], .uw) | 41 => some (3, [.inp], .uw)
  | 42 => some (4, [.sh .ls, .sh .uw], .ls) | 43 => some (5, [], .bf) | 44 => some (6, [.sh .bf], .uw)
  | 45 => some (7, [.sh .bf, .sh .uw], .uw) | 46 => some (8, [.sh .bf, .sh .uw, .sh .uw], .bf) | 47 => some (9, [.sh .bf, .sh .uw], .bf)
  | _ => none

/-- `rd` 40, `len` 41, `len'` 39 of a list that the program built (`List UInt8`, not the input): its parameter kinds.  `rd o i` is `bget o i &&& 255` (a word of a
built list may be above 255: `put` keeps the whole word), `len o` and `len' o` are `bsize o`.  A pair with one field, which no source text gives, says that it is
not a `bget` or `bsize` of the source: `ExprSpec` writes `rd`, `len` or `len'` again -/
def bltSig (t : Nat) : List Ps := if t = 40 then [.sh .ls, .sh .uw] else [.sh .ls]
def bltNd (pid : Nat) (as : List Nd) : Nd :=
  if pid = 2 then .bin 4 (.prim 7 as) (.pair [.const 255]) else if pid = 3 then .pair [.prim 6 as] else .pair [.pair [.prim 6 as]]

def tyMatch : Ps → Ty → Bool
  | .sh .uw, .s .big => true
  | .sh .nt, .s .big => true
  | .sh .uw, .s .huge | .sh .nt, .s .huge | .fuel, .s .huge => true
  | .sh .w32, .s .big | .sh .w32, .lit | .sh .huge, .lit | .sh .huge, .s .big => true
  | .fuel, .s .big => true
  | .inp, .inp => true
  | .fuel, .s .ix | .sh .nt, .s .ix => true
  | .sh s, .s t => s.fit t
  | .sh .uw, .lit => true
  | .sh .nt, .lit => true
  | .sh .b8, .lit => true
  | .sh .big, .lit => true
  | .fuel, .s .nt => true
  | .fuel, .lit => true
  | _, _ => false

/-- keep the non-input arguments, in order -/
def dropInp (ps : List Ps) (as : List Nd) : List Nd :=
  (List.zip ps as).filterMap fun (p, a) => match p with | .inp => none | _ => some a

/-- the counter's argument in a call: anything if the counter is the first parameter (`j` = 0), else a number, a variable or `len' x`.  (With a block after
another argument the node's first child would not be the first argument in the text, which is the order of `sideLets` / `sideNils` in ExprSpec.lean.) -/
def cntOk (j : Nat) (as : List (Nd × Ty)) : Bool :=
  j == 0 || match as with
    | (.const _, _) :: _ => true
    | (.pair [.pair [.prim 6 [.loc _ _]]], _) :: _ => true
    | (.prim 1 _, _) :: _ => true
    | (.loc _ _, _) :: _ => true
    | _ => false

def mkPairFlat : List Nd → Nd | [c] => c | cs => .pair cs

def findEnv (env : List (List Nat × Nat × Ps)) (n : List Nat) : Option (Nat × Ps) :=
  (env.find? fun e => e.1 == n).map fun e => e.2

def findDef (defs : List DefI) (n : List Nat) : Option (Nat × DefI) :=
  (defs.zipIdx.find? fun e => e.1.name == n).map fun e => (e.2, e.1)

mutual
/-- a full expression: `if`, `let`, or a binary expression; `tl` = tail position -/
def pExpr : Nat → Cx → Bool → List Tok → Nat → Res
  | 0, _, _, _, _ => none
  | f + 1, cx, tl, .k 2 :: .id x :: .k 9 :: r, nx =>
    (pExpr f cx false r nx).bind fun (v, tv, r1, nx1) =>
      match tyLet tv, r1 with
      | some s, .k 13 :: r2 =>
        (pExpr f { cx with env := (x, nx1, .sh s) :: cx.env } tl r2 (nx1 + s.width)).bind fun (b, tb, r3, nx3) =>
          if tb = .inp then none else some (.letE nx1 s.width v b, tb, r3, nx3)
      | _, _ => none
  | f + 1, cx, tl, .k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r, nx =>
    (pExpr f cx false r nx).bind fun (v, tv, r1, nx1) =>
      match tyShape tv, r1 with
      | some (.p l rr), .k 13 :: r2 =>
        (pExpr f { cx with env := (y, nx1 + l.width, .sh rr) :: (x, nx1, .sh l) :: cx.env } tl r2 (nx1 + l.width + rr.width)).bind
          fun (b, tb, r3, nx3) => if tb = .inp then none else some (.letE nx1 (l.width + rr.width) v b, tb, r3, nx3)
      | _, _ => none
  | f + 1, cx, tl, .k 32 :: r, nx =>
    (pBin f cx false 0 r nx).bind fun (a, ta, r1, nx1) =>
      match isNum ta, r1 with
      | true, .k c :: r2 =>
        if c = 23 ∨ c = 20 ∨ c = 60 then
          (pBin f cx false 0 r2 nx1).bind fun (b, tb, r3, nx2) =>
            match isNum tb && (ta.join tb).isSome, r3 with
            | true, .k 33 :: r4 =>
              (pExpr f cx tl r4 nx2).bind fun (t, tt, r5, nx3) =>
                match r5 with
                | .k 34 :: r6 =>
                  (pExpr f cx tl r6 nx3).bind fun (e, te, r7, nx4) =>
                    (tt.join te).map fun ty => (.ite (if c = 23 then 1 else if c = 20 then 2 else 4) a b t e, ty, r7, nx4)
                | _ => none
            | _, _ => none
        else none
      | _, _ => none
  | f + 1, cx, tl, ts, nx => pBin f cx tl 0 ts nx

/-- precedence climbing; the first operand inherits the tail flag only when no operator follows it -/
def pBin : Nat → Cx → Bool → Nat → List Tok → Nat → Res
  | 0, _, _, _, _, _ => none
  | f + 1, cx, tl, minp, ts, nx =>
    (pApp f cx tl ts nx).bind fun (a, ta, r, nx1) =>
      match tl, r with
      | true, .k t :: _ =>
        -- an operator follows: the first operand is NOT in tail position (so no self-call inside it, however nested)
        if (opInfo t).isSome then (pApp f cx false ts nx).bind fun (a', ta', r', nx') => pLoop f cx minp a' ta' r' nx'
        else pLoop f cx minp a ta r nx1
      | _, _ => pLoop f cx minp a ta r nx1

def pLoop : Nat → Cx → Nat → Nd → Ty → List Tok → Nat → Res
  | 0, _, _, _, _, _, _ => none
  | f + 1, cx, minp, a, ta, ts, nx =>
    match ts with
    | .k t :: r =>
      match opInfo t with
      | some (op, p) =>
        if p < minp then some (a, ta, ts, nx) else
        if isNum ta then
          (pBin f cx false (p + 1) r nx).bind fun (b, tb, r', nx') =>
            (binTy op a ta b tb).bind fun (n, t) => pLoop f cx minp n t r' nx'
        else none
      | none => some (a, ta, ts, nx)
    | _ => some (a, ta, ts, nx)

/-- an application head (prim / call / self-call) or an atom -/
def pApp : Nat → Cx → Bool → List Tok → Nat → Res
  | 0, _, _, _, _ => none
  | f + 1, cx, tl, .k t :: r, nx =>
    if 128 < t ∧ t < 134 then (pAtom f cx false r nx).bind fun (a, ta, r1, nx1) => (mark t a ta).map fun (n, t') => (n, t', r1, nx1) else
    if 134 < t ∧ t < 151 then
      let rp := cx.defs.findIdx? fun d => d.name == [37, 91, 81]
      let fin (as : List (Nd × Ty)) (r : List Tok) (nx : Nat) : Res := (arrOp t rp as).map fun (n, t') => (n, t', r, nx)
      if arrN t = 0 then fin [] r nx else (pAtom f cx false r nx).bind fun (a, ta, r, nx) => if arrN t = 1 then fin [(a, ta)] r nx else
      (pAtom f cx false r nx).bind fun (b, tb, r, nx) => if arrN t = 2 then fin [(a, ta), (b, tb)] r nx else
      (pAtom f cx false r nx).bind fun (c, tc, r, nx) => fin [(a, ta), (b, tb), (c, tc)] r nx
    else if t = 134 then ((pArgs f cx [.sh .ls, .sh .uw] r nx).or ((pArgs f cx [.sh .ls, .sh .w32] r nx).or (pArgs f cx [.sh .ls, .sh .ix] r nx))).map fun (as, r1, nx1) => (.prim 4 (as.map (·.1)), .s .ls, r1, nx1) else
    match primSig t with
    | some (pid, ps, rs) =>
      match pArgs f cx ps r nx with
      | some (as, r1, nx1) => some (.prim pid (dropInp ps (as.map (·.1))), .s rs, r1, nx1)
      | none =>
        if 38 < t ∧ t < 42 then (pArgs f cx (bltSig t) r nx).map fun (as, r1, nx1) => (bltNd pid (as.map (·.1)), .s rs, r1, nx1)
        else none
    | none => pAtom f cx tl (.k t :: r) nx
  | f + 1, cx, tl, .id n :: r, nx =>
    match findEnv cx.env n with
    | some _ => pAtom f cx tl (.id n :: r) nx
    | none =>
      match cx.self with
      | some (sn, sps) =>
        if sn == n then
          if tl then
            (pArgs f cx (sps.take cx.sj) r nx).bind fun (as0, r0, nx0) =>
            match r0 with
            | .id fn :: r1 =>
              match findEnv cx.env fn with
              | some (_, .fuel) =>
                (pArgs f cx (sps.drop cx.sj) r1 nx0).bind fun (as, r2, nx2) =>
                  match dropInp sps ((as0 ++ as).map (·.1)) with
                  | [] => none
                  | cs => some (.cont (mkPairFlat cs), .bot, r2, nx2)
              | _ => none
            | _ => none
          else
            -- G5: a non-tail self-call = a CALL of this def (id = the number of earlier defs), fuel = slot 0
            (pArgs f cx (sps.take cx.sj) r nx).bind fun (as0, r0, nx0) =>
            match r0 with
            | .id fn :: r1 =>
              match findEnv cx.env fn with
              | some (_, .fuel) =>
                (pArgs f cx (sps.drop cx.sj) r1 nx0).map fun (as, r2, nx2) =>
                  (.call cx.defs.length (.loc 0 1 :: dropInp sps ((as0 ++ as).map (·.1))), .s cx.sres, r2, nx2)
              | _ => none
            | _ => none
        else pCallDef f cx n r nx
      | none => pCallDef f cx n r nx
  | f + 1, cx, tl, ts, nx => pAtom f cx tl ts nx

def pCallDef : Nat → Cx → List Nat → List Tok → Nat → Res
  | 0, _, _, _, _ => none
  | f + 1, cx, n, r, nx =>
    match findDef cx.defs n with
    | some (id, d) =>
      (pArgs f cx (mv d.cj d.params) r nx).bind fun (as, r1, nx1) =>
        if cntOk d.cj (fr d.cj as) = false then none else
        some (.call id (dropInp d.params (fr d.cj (as.map (·.1)))), .s d.res, r1, nx1)
    | none => none

/-- exactly one atom per parameter -/
def pArgs : Nat → Cx → List Ps → List Tok → Nat → Option (List (Nd × Ty) × List Tok × Nat)
  | 0, _, _, _, _ => none
  | _ + 1, _, [], ts, nx => some ([], ts, nx)
  | f + 1, cx, p :: ps, ts, nx =>
    (pAtom f cx false ts nx).bind fun (a, ta, r1, nx1) =>
      if tyMatch p ta then (pArgs f cx ps r1 nx1).map fun (as, r2, nx2) => ((a, ta) :: as, r2, nx2) else none

/-- atoms: numeral, variable, constant, `[]`, `bnew`, parenthesised expression / tuple -/
def pAtom : Nat → Cx → Bool → List Tok → Nat → Res
  | 0, _, _, _, _ => none
  | _ + 1, _, _, .num v :: r, nx => some (.const (UInt64.ofNat v), numTy v, r, nx)
  | _ + 1, _, _, .k 30 :: .k 31 :: r, nx => some (.prim 5 [], .s .ls, r, nx)
  | _ + 1, _, _, .k 43 :: r, nx => some (.prim 5 [], .s .bf, r, nx)
  | _ + 1, cx, _, .id n :: r, nx =>
    match findEnv cx.env n with
    | some (slot, .sh s) => some (.loc slot s.width, .s s, r, nx)
    | some (slot, .inp) => some (.loc slot 0, .inp, r, nx)
    | some (slot, .fuel) => some (.loc slot 1, .s .nt, r, nx)
    | none =>
      match findDef cx.defs n with
      | some (id, d) => if d.params.isEmpty then some (.call id [], .s d.res, r, nx) else none
      | none => none
  | f + 1, cx, tl, .k 6 :: r, nx =>
    (pExpr f cx tl r nx).bind fun (e, t, r1, nx1) =>
      match r1 with
      | .k 7 :: r2 => some (e, t, r2, nx1)
      | .k 15 :: _ =>
        (pExpr f cx false r nx).bind fun (e1, t1, r1', nx1') =>
          match tyShape t1 with
          | some s1 => (pTup f cx r1' nx1').map fun (tl', st, r3, nx3) => (.pair [e1, tl'], .s (.p s1 st), r3, nx3)
          | _ => none
      | _ => none
  | _ + 1, _, _, _, _ => none

/-- `, e2 , … , en )` → the right-nested remainder -/
def pTup : Nat → Cx → List Tok → Nat → Option (Nd × Sh × List Tok × Nat)
  | 0, _, _, _ => none
  | f + 1, cx, .k 15 :: r, nx =>
    (pExpr f cx false r nx).bind fun (e, t, r1, nx1) =>
      match tyShape t, r1 with
      | some s, .k 7 :: r2 => some (e, s, r2, nx1)
      | some s, .k 15 :: _ => (pTup f cx r1 nx1).map fun (rest, sr, r3, nx3) => (.pair [e, rest], .p s sr, r3, nx3)
      | _, _ => none
  | _ + 1, _, _, _ => none
end

/-! ## types -/
inductive TyR | sh (s : Sh) | lst
def trRes : TyR → Sh | .sh s => s | .lst => .ls

mutual
def pTyAtom : Nat → List Tok → Option (TyR × List Tok)
  | 0, _ => none
  | _ + 1, .k 3 :: r => some (.sh .uw, r)
  | _ + 1, .k 36 :: r => some (.sh .bf, r)
  | _ + 1, .k 38 :: r => some (.sh .b8, r)
  | _ + 1, .k 96 :: r => some (.sh .w32, r)
  | _ + 1, .k 98 :: r => some (.sh (.arr .ba), r)
  | _ + 1, .k 97 :: .k 3 :: r => some (.sh (.arr .uw), r)
  | _ + 1, .k 97 :: .k 96 :: r => some (.sh (.arr .w32), r)
  | _ + 1, .k 97 :: .k 38 :: r => some (.sh (.arr .b8), r)
  | _ + 1, .k 35 :: r => some (.sh .nt, r)
  | _ + 1, .k 37 :: .k 38 :: r => some (.lst, r)
  | f + 1, .k 6 :: r => (pTy f r).bind fun (t, r1) => match r1 with | .k 7 :: r2 => some (t, r2) | _ => none
  | _ + 1, _ => none
def pTy : Nat → List Tok → Option (TyR × List Tok)
  | 0, _ => none
  | f + 1, ts => (pTyAtom f ts).bind fun (a, r) =>
    match r with
    | .k 16 :: r1 => (pTy f r1).bind fun (b, r2) =>
        some (.sh (.p (trRes a) (trRes b)), r2)
    | _ => some (a, r)
end

/-! ## defs -/
/-- the kind of a def that is no loop (a loop: 1): 2 if its name begins with `@` or `&`: the identity functions that nano writes for `let y : T := E`
(AscSpec, TypSpec); no name of a user begins so.  Only the number rule asks (`NumSpec.openN`): Lean sees no call there -/
def kindOf (name : List Nat) : Nat := if name.headD 0 = 64 ∨ name.headD 0 = 38 then 2 else 0
theorem kindOf_le (n : List Nat) : kindOf n ≤ 2 := by unfold kindOf; split <;> decide
theorem kindOf_ne (n : List Nat) : kindOf n ≠ 1 := by unfold kindOf; split <;> decide

structure DefA where
  id : Nat
  npw : Nat
  nslots : Nat
  kind : Nat
  nres : Nat
  body : Nd

/-- binder groups `(a b : T)` -/
def pBinders : Nat → Bool → List Tok → Option (List (List (List Nat) × TyR) × List Tok)
  | 0, _, _ => none
  | f + 1, _, .k 6 :: r =>
    let rec ids : List Tok → Option (List (List Nat) × List Tok)
      | .id a :: r => (ids r).map fun (l, r') => (a :: l, r')
      | r => some ([], r)
    (ids r).bind fun (ns, r1) =>
      match ns, r1 with
      | _ :: _, .k 8 :: r2 =>
        (pTy f r2).bind fun (t, r3) =>
          match r3, t with
          | .k 7 :: r4, .sh _ => (pBinders f false r4).map fun (g, r5) => ((ns, t) :: g, r5)
          | .k 7 :: r4, .lst => (pBinders f false r4).map fun (g, r5) => ((ns, t) :: g, r5)
          | _, _ => none
      | _, _ => none
  | _ + 1, _, ts => some ([], ts)

/-- `T → T → … → R` arrow chain -/
def pArrows : Nat → List Tok → Option (List TyR × List Tok)
  | 0, _ => none
  | f + 1, ts => (pTy f ts).bind fun (t, r) =>
    match r with
    | .k 17 :: r1 => (pArrows f r1).map fun (l, r2) => (t :: l, r2)
    | _ => some ([t], r)

/-- parameter kind of a typed group: the first `List UInt8` alone in its group is the input, any other one a word -/
def pickPs (used : Bool) (single : Bool) : TyR → Ps × Bool
  | .sh s => (.sh s, used)
  | .lst => if !used && single then (.inp, true) else (.sh .ls, used)

/-- the parameters of a binder list: (name, slot, Ps) and the parameter kinds -/
def bindSlots (start : Nat) (used : Bool) : List (List (List Nat) × TyR) → (List (List Nat × Nat × Ps) × List Ps × Nat)
  | [] => ([], [], start)
  | (ns, t) :: g =>
    let (p, used') := pickPs used (ns.length == 1) t
    let rec go (s : Nat) : List (List Nat) → (List (List Nat × Nat × Ps) × List Ps × Nat)
      | [] => ([], [], s)
      | n :: l =>
        let (e, ps, s') := go (s + p.width) l
        ((n, s, p) :: e, p :: ps, s')
    let (e, ps, s') := go start ns
    let (e2, ps2, s2) := bindSlots s' used' g
    (e ++ e2, ps ++ ps2, s2)

/-- loop states: one type per state -/
def stateKinds : Bool → List TyR → List Ps
  | _, [] => []
  | used, t :: ts => let (p, u) := pickPs used true t; p :: stateKinds u ts

def armPat (n : Nat) : List Tok → Option (List (List Nat) × List Tok)
  | .k 19 :: r => some ([], r)
  | .k 15 :: .id a :: r => (armPat n r).map fun (l, r') => (a :: l, r')
  | _ => none
/-- the `j` names before the counter's pattern, each with its `,` -/
def armPre : Nat → List Tok → Option (List (List Nat) × List Tok)
  | 0, r => some ([], r)
  | j + 1, .id a :: .k 15 :: r => (armPre j r).map fun (l, r') => (a :: l, r')
  | _, _ => none
/-- the counter's place in a clause: the number of names before its first pattern that is no name -/
def cntAt : List Tok → Nat | .id _ :: .k 15 :: r => cntAt r + 1 | _ => 0
/-- `: T → … → R |`: a loop -/
def isLoop (fuel : Nat) (ts : List Tok) : Bool :=
  match ts with
  | .k 8 :: r => match pArrows fuel r with | some (_, .k 18 :: _) => true | _ => false
  | _ => false
def isNt : TyR → Bool | .sh .nt => true | _ => false

def mkEnv (start : Nat) : List Ps → List (List Nat) → Option (List (List Nat × Nat × Ps))
  | [], [] => some []
  | p :: ps, n :: ns => (mkEnv (start + p.width) ps ns).map fun e => (n, start, p) :: e
  | _, _ => none

def tyOk (res : Sh) (t : Ty) : Bool := match t with  | .s .big => res == .uw || res == .nt || res == .big || res == .w32 || res == .huge | .s .huge => res == .uw || res == .nt || res == .huge | .s s => res.fit s | .lit => res == .uw || res == .nt || res == .b8 || res == .big || res == .w32 || res == .huge | _ => false

/-- the two tokens that start a def pass the check of the first token -/
theorem defTok_ok (u : Bool) : (((if u then 21 else 1 : Nat) != 1) && !u) = false := by cases u <;> rfl
theorem defTok_eq (u : Bool) : ((if u then 21 else 1 : Nat) == 21) = u := by cases u <;> rfl
theorem defTok_ne (u : Bool) : ¬ ((if u then 21 else 1 : Nat) ≠ 1 ∧ (if u then 21 else 1 : Nat) ≠ 21) := by cases u <;> decide

/-- one def; returns the def info, its output and the rest.  WIDTH CAP (soundness fix, 2026-11-19): a def with
`nslots ≥ 2^20` or a result width `≥ 2^20` is rejected (doubling lets `let a(i+1) := (a i, a i)` otherwise reach
widths ≥ 2^64, which `serialize` would write mod 2^64).  Par1 enforces it at every slot allocation / pair shape. -/
def pDef (fuel : Nat) (defs : List DefI) : List Tok → Option (DefI × DefA × List Tok)
  | .k d :: .id name :: ts =>
    -- 21: a `def` whose first `List UInt8` is not the input but a list that the program built (`BytSpec`)
    let u := d == 21
    if (d != 1 && !u) || (findDef defs name).isSome then none else
    match isLoop fuel ts, ts with
    | true, .k 8 :: r =>
      -- fuel loop
      (pArrows fuel r).bind fun (tys, r1) =>
        match tys.reverse with
        | resT :: revSt =>
          let j := match r1 with | .k 18 :: r => cntAt r | _ => 0
          if !(revSt.reverse[j]?).any isNt then none else
          let sts := revSt.reverse.eraseIdx j
          let ps : List Ps := stateKinds u sts
          let res := trRes resT
          let npw := 1 + (ps.map Ps.width).foldl (· + ·) 0
          match r1 with
          | .k 18 :: r1 =>
            (armPre j r1).bind fun (z0, r1) =>
            match r1 with
            | .num 0 :: r2 =>
            (armPat 0 r2).bind fun (z1, r3) =>
              let zn := z0 ++ z1
              if zn.eraseDups.length != zn.length then none else
              (mkEnv 1 ps zn).bind fun envZ =>
                let cx0 : Cx := { defs := defs, env := envZ.reverse, self := none }
                (pExpr fuel cx0 false r3 npw).bind fun (z, tz, r4, nx1) =>
                  if !tyOk res tz then none else
                  match r4 with
                  | .k 18 :: r4 =>
                    (armPre j r4).bind fun (s0, r4) =>
                    match r4 with
                    | .id nb :: .k 10 :: .num 1 :: r5 =>
                    (armPat 0 r5).bind fun (s1, r6) =>
                      let sn := s0 ++ s1
                      if (nb :: sn).eraseDups.length != sn.length + 1 then none else
                      (mkEnv 1 ps sn).bind fun envS =>
                        let cx1 : Cx := { defs := defs, env := (nb, 0, .fuel) :: envS.reverse, self := some (name, ps), sres := res, sj := j }
                        (pExpr fuel cx1 true r6 nx1).bind fun (s, ts', r7, nx2) =>
                          match ts'.join (.s res) with
                          | some (.s x) =>
                            if x ≠ res then none else
                            if 2 ^ 20 ≤ nx2 ∨ 2 ^ 20 ≤ res.width then none else
                            some ({ name, params := .fuel :: ps, res, resLst := false, npw, cj := j },
                                  { id := defs.length, npw, nslots := nx2, kind := 1, nres := res.width, body := .loop z s }, r7)
                          | _ => none
                    | _ => none
                  | _ => none
            | _ => none
          | _ => none
        | [] => none
    | _, _ =>
      -- plain def / constant
      (pBinders fuel true ts).bind fun (groups, r1) =>
        match r1 with
        | .k 8 :: r2 =>
          (pTy fuel r2).bind fun (resT, r3) =>
            match r3 with
            | .k 9 :: r4 =>
              let (env, ps, npw) := bindSlots 0 u groups
              let cx0 : Cx := { defs := defs, env := env.reverse, self := none }
              (pExpr fuel cx0 false r4 npw).bind fun (b, tb, r5, nx) =>
                let res := trRes resT
                if !tyOk res tb then none else
                if 2 ^ 20 ≤ nx ∨ 2 ^ 20 ≤ res.width then none else
                some ({ name, params := ps, res, resLst := (match resT with | .lst => true | _ => false), npw },
                      { id := defs.length, npw, nslots := nx, kind := kindOf name, nres := res.width, body := b }, r5)
            | _ => none
        | _ => none
  | _ => none

def pDefs (fuel : Nat) : Nat → List DefI → List Tok → Option (List DefI × List DefA)
  | 0, _, _ => none
  | _ + 1, defs, [] => some (defs, [])
  | f + 1, defs, ts =>
    (pDef fuel defs ts).bind fun (di, da, r) =>
      (pDefs fuel f (defs ++ [di]) r).map fun (ds, as) => (ds, da :: as)

def isMain (d : DefI) : Bool := d.name == [109] && d.params == [.inp] && d.resLst

def refParse (ts : List UInt64) : Option (List DefA) :=
  (tokens ts).bind fun toks =>
    let fuel := 8 * toks.length + 8
    (pDefs fuel (toks.length + 1) [] toks).bind fun (ds, as) =>
      match ds.getLast? with
      | some d => if isMain d then some as else none
      | none => none

def ParsesProgram (ts : List UInt64) (p : List DefA) : Prop := refParse ts = some p

/-! ## serialization: IR v2.1 -/
mutual
def Nd.ser : Nd → List UInt64
  | .const v => [1, v]
  | .loc s w => [2, s.toUInt64, w.toUInt64]
  | .bin op a b => 3 :: op.toUInt64 :: (a.ser ++ b.ser)
  | .ite c a b t e => 4 :: c.toUInt64 :: (a.ser ++ b.ser ++ t.ser ++ e.ser)
  | .letE s w v b => 5 :: s.toUInt64 :: w.toUInt64 :: (v.ser ++ b.ser)
  | .pair cs => 6 :: cs.length.toUInt64 :: serL cs
  | .call i as => 8 :: i.toUInt64 :: as.length.toUInt64 :: serL as
  | .prim p as => 9 :: p.toUInt64 :: serL as
  | .loop z s => 10 :: (z.ser ++ s.ser)
  | .cont e => 11 :: e.ser
def serL : List Nd → List UInt64
  | [] => []
  | n :: r => n.ser ++ serL r
end

def DefA.ser (d : DefA) : List UInt64 :=
  [20, d.id.toUInt64, d.npw.toUInt64, d.nslots.toUInt64, d.kind.toUInt64, d.nres.toUInt64] ++ d.body.ser ++ [21]

def serialize (p : List DefA) : List UInt64 := 2 :: p.flatMap DefA.ser

/-! ## examples: source text → Lex2 spec → refParse → serialize -/
def lexAcc : Nat → List UInt8 → List UInt64 → Option (List UInt64)
  | _, [], acc => some acc.reverse
  | 0, _, _ => none
  | f + 1, l, acc => (LexSpec.step l).bind fun (e, r) => lexAcc f r (e.reverse ++ acc)

def lexAll (f : Nat) (l : List UInt8) : Option (List UInt64) := lexAcc f l []

def parseStr (s : String) : Option (List UInt64) :=
  (lexAll (s.length + 1) s.toUTF8.toList).bind fun ts => (refParse ts).map serialize

/-! ### accepted programs (expected words hand-decoded against Testing/notes/archive/NANO_V2_IR.md) -/
-- 1. two defs: BIN, CONST, prims (RD keeps only its index; PUT/BNEW), a CALL with a prim argument; main = `DEF 0 0 nslots 0 1`
def ex1 : String := "def a (p q : UInt64) : UInt64 := p + q * 3
def m (x : List UInt8) : List UInt8 := put [] (a (rd x 0) 2)"
#guard parseStr ex1 = some [2,
  20, 0, 2, 2, 0, 1,  3, 1, 2, 0, 1,  3, 3, 2, 1, 1,  1, 3,  21,
  20, 1, 0, 0, 0, 1,  9, 4, 9, 5,  8, 0, 2,  9, 2, 1, 0,  1, 2,  21]
-- 2. let slots (c at 2, the pair (d, e) at 3..4: nslots 5), pair-let, `<`, tuple literals, a pair-valued call
def ex2 : String := "def f (a b : UInt64) : UInt64 × UInt64 := let c := a + b; let (d, e) := (c, a); if d < e then (d, e) else (e, d)
def m (x : List UInt8) : List UInt8 := let (u, v) := f 1 2; put (put [] u) v"
#guard parseStr ex2 = some [2,
  20, 0, 2, 5, 0, 2,  5, 2, 1,  3, 1, 2, 0, 1, 2, 1, 1,  5, 3, 2,  6, 2, 2, 2, 1, 2, 0, 1,
    4, 2,  2, 3, 1, 2, 4, 1,  6, 2, 2, 3, 1, 2, 4, 1,  6, 2, 2, 4, 1, 2, 3, 1,  21,
  20, 1, 0, 2, 0, 1,  5, 0, 2,  8, 0, 2, 1, 1, 1, 2,  9, 4, 9, 4, 9, 5, 2, 0, 1, 2, 1, 1,  21]
-- 3. a fuel loop: fuel = slot 0, state p = slot 1 (the input has width 0), `LOOP zero step`, the tail call is `CONTINUE (p + 1)`
def ex3 : String := "def g : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if p < len x then g n x (p + 1) else p
def m (x : List UInt8) : List UInt8 := put [] (g (len' x) x 0)"
#guard parseStr ex3 = some [2,
  20, 0, 2, 2, 1, 1,  10,  2, 1, 1,  4, 2, 2, 1, 1, 9, 3,  11, 3, 1, 2, 1, 1, 1, 1,  2, 1, 1,  21,
  20, 1, 0, 0, 0, 1,  9, 4, 9, 5,  8, 0, 2, 9, 1, 1, 0,  21]
-- 4. a constant def, shadowing (innermost binding wins, resolved by binding), `let` inside parentheses, an if in a tail `let` body
def ex4 : String := "def k : UInt64 := 7
def m (x : List UInt8) : List UInt8 := let a := k; let a := (let a := a + 1; a * a); put [] a"
#guard (parseStr ex4).isSome

-- 5. G5: a non-tail self-call is `CALL 0 (LOCAL 0 1) (LOCAL 1 1)` (def 0 calls itself with the fuel slot and p) under `BIN +`
def ex5 : String := "def g : Nat → UInt64 → UInt64
  | 0, p => p
  | n + 1, p => g n p + 1
def m (x : List UInt8) : List UInt8 := put [] (g 5 7)"
#guard parseStr ex5 = some [2,
  20, 0, 2, 2, 1, 1,  10,  2, 1, 1,  3, 1, 8, 0, 2, 2, 0, 1, 2, 1, 1, 1, 1,  21,
  20, 1, 0, 0, 0, 1,  9, 4, 9, 5,  8, 0, 2, 1, 5, 1, 7,  21]

/-! ### rejected programs -/
-- the five Par1 gaps found by the differential fuzz (now fixed in Par1): input as data / as the body, rd on a non-input list,
-- `List <not UInt8>`, a loop whose only state is the input, duplicate pattern binders
#guard parseStr "def m (x : List UInt8) : List UInt8 := put x 1" = none
#guard parseStr "def m (x : List UInt8) : List UInt8 := x" = none
#guard parseStr "def m (x : List UInt8) : List UInt8 := let y := x; []" = none
#guard parseStr "def g (z : List UInt8) (a : List UInt8) : UInt64 := rd a 0\ndef m (x : List UInt8) : List UInt8 := []" ≠ none
#guard parseStr "def g (z : List def) : UInt64 := 1\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def f : Nat → List UInt8 → UInt64 × UInt64\n  | 0, z => (1, 2)\n  | n + 1, z => f n z\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def f : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, a => a\n  | n + 1, a, b => a\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, n => n\ndef m (x : List UInt8) : List UInt8 := []" = none
-- input / non-input List arguments swapped (call and CONTINUE); the matching programs are accepted
#guard (parseStr "def f (z : List UInt8) (a : List UInt8) : UInt64 := 1\ndef m (x : List UInt8) : List UInt8 := put [] (f x [])").isSome
#guard parseStr "def f (z : List UInt8) (a : List UInt8) : UInt64 := 1\ndef m (x : List UInt8) : List UInt8 := put [] (f [] x)" = none
#guard parseStr "def f (z : List UInt8) (a : List UInt8) : UInt64 := 1\ndef m (x : List UInt8) : List UInt8 := put [] (f x x)" = none
#guard (parseStr "def f : Nat → List UInt8 → List UInt8 → UInt64\n  | 0, z, a => 1\n  | n + 1, z, a => f n z []\ndef m (x : List UInt8) : List UInt8 := put [] (f 3 x [])").isSome
#guard parseStr "def f : Nat → List UInt8 → List UInt8 → UInt64\n  | 0, z, a => 1\n  | n + 1, z, a => f n [] z\ndef m (x : List UInt8) : List UInt8 := put [] (f 3 x [])" = none
#guard parseStr "def f : Nat → List UInt8 → List UInt8 → UInt64\n  | 0, z, a => 1\n  | n + 1, z, a => f n z z\ndef m (x : List UInt8) : List UInt8 := put [] (f 3 x [])" = none
def mainTail : String := "\ndef m (x : List UInt8) : List UInt8 := []"
-- G5: a non-tail self-call (`f n s + 1`, also parenthesised, inside a parenthesised `if` operand, in a `let` value) is a CALL of the def itself
#guard (parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => g n p + 1" ++ mainTail)).isSome
#guard (parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => (g n p) + 1" ++ mainTail)).isSome
#guard (parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => (if p < 3 then g n p else p) + 1" ++ mainTail)).isSome
#guard (parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => let q := g n p; q" ++ mainTail)).isSome
-- G5 rejects: fuel argument not the fuel binder (a numeral, a parenthesised binder), a self-call in the zero arm, wrong arity
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => g 3 p + 1" ++ mainTail) = none
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => g (n) p + 1" ++ mainTail) = none
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => g 0 p\n  | n + 1, p => p" ++ mainTail) = none
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => g n + 1" ++ mainTail) = none
-- tail self-call is fine (control)
#guard (parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => if p < 3 then g n (p + 1) else p" ++ mainTail)).isSome
-- fuel as data; self-call with the wrong arity; fuel binder shadowed by a let
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => p + n" ++ mainTail) = none
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => g n p p" ++ mainTail) = none
#guard parseStr ("def g : Nat → UInt64 → UInt64\n  | 0, p => p\n  | n + 1, p => let n := 5; g n p" ++ mainTail) = none
-- unbound name, use before definition, recursion in a plain def, input used as data
#guard parseStr "def m (x : List UInt8) : List UInt8 := put [] y" = none
#guard parseStr "def a (p : UInt64) : UInt64 := b p\ndef b (p : UInt64) : UInt64 := p\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def a (p : UInt64) : UInt64 := a p\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def m (x : List UInt8) : List UInt8 := let y := x; bnew" = none
-- VAR_SHIFT: a shift amount is an operand like any other (a variable, a parenthesised term; binds tighter than `*`)
#guard (parseStr "def a (p q : UInt64) : UInt64 := p <<< q\ndef m (x : List UInt8) : List UInt8 := []").isSome
#guard (parseStr "def a (p q : UInt64) : UInt64 := p >>> (q + 1) <<< q * 3\ndef m (x : List UInt8) : List UInt8 := []").isSome
#guard parseStr "def a (p q : UInt64) : UInt64 := p <<< q * 3\ndef m (x : List UInt8) : List UInt8 := []" =
  parseStr "def a (p q : UInt64) : UInt64 := (p <<< q) * 3\ndef m (x : List UInt8) : List UInt8 := []"
#guard parseStr "def a (p : UInt64) (b : Buf) : UInt64 := p <<< b\ndef m (x : List UInt8) : List UInt8 := []" = none
-- width mismatches: call arity / argument shape, tuple let on a word, if branches of different shape
#guard parseStr "def a (p q : UInt64) : UInt64 := p\ndef m (x : List UInt8) : List UInt8 := put [] (a 1)" = none
#guard parseStr "def a (p : UInt64 × UInt64) : UInt64 := let (u, v) := p; u\ndef m (x : List UInt8) : List UInt8 := put [] (a 1)" = none
#guard parseStr "def a (p : UInt64) : UInt64 := let (u, v) := p; u\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def a (p : UInt64) : UInt64 × UInt64 := if p < 1 then (p, p) else p\ndef m (x : List UInt8) : List UInt8 := []" = none
-- tokens outside the restricted set, missing/misshapen main, duplicate def names, trailing junk
#guard parseStr "def a (p : UInt64) : UInt64 := if p ≤ 1 then p else 2\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def a (p : UInt64) : UInt64 := p" = none
#guard parseStr "def m (x : List UInt8) : UInt64 := 1" = none
#guard parseStr "def a (p : UInt64) : UInt64 := p\ndef a (p : UInt64) : UInt64 := p\ndef m (x : List UInt8) : List UInt8 := []" = none
#guard parseStr "def m (x : List UInt8) : List UInt8 := [] )" = none

end ParSpec

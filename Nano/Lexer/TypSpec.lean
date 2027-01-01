/- Nano/Lexer/TypSpec: the TYPES stage of the desugaring (`TypSpec.tyDs`; trusted; Testing/notes/STRUCT_NATIVE.md), the last
one.  It knows the type of every name and removes user structures: the parser reads nested pairs.

  `structure P where x : UInt64  y : UInt64`   removed; `P` as a type is `( UInt64 × UInt64 )`
  a variable `p : P`, where it is bound        followed by `let ( p.x , p.y ) := p ;`: its fields become variables
  `p.x`                                        unchanged: one name for the parser; `p.1` is `p.x`
  `p`                                          `( p.x , p.y )`
  `P.mk a b`, `⟨ a , b ⟩`, `{ x := a , y := b }`   `( a , b )`
  `{ p with y := b }`                          `( p.x , b )`

THE TABLE.  A type is a code: 1 every type without a structure (the parser checks those), 2 `Buf` and 3 `List UInt8` where a field has
this type, 4 `Nat` where a field has it, `k + 5` structure or enum `k`; 0: not known.  1 to 4 agree with each other here (`norm`): the parser and the field's `@`
(below) tell them apart.
`ss` has a row per structure, `ds` the codes of each def's parameters and result, `env` the code of each local name.
TYPING IS NOMINAL: where one of two types that must agree is a structure the codes must be equal, so two structures with the
same fields stay different and a structure is never a pair or a word.  `⟨ ⟩`, `{ }` and `{ p with }` need a known expected type:
`let q : P := { p with x := 1 }`.  Without the `: P` Lean accepts it, but finds the type of `q` so late that in a later
`match 64 + q.y with` the 64 is a Nat.
WHAT IT MAY ASSUME: `match`, `fun`, the conditions, pipes and `_` are gone (the stages before), so an expression is one of
the parser's forms or a new one.  It need not check the grammar: a text it reads differently from the parser has no parse.
PLAIN FIELDS.  A field gives its value the type `UInt64`, a pair does not.  So inside a `let` value every value of a `UInt64` field
is written as an argument of the identity def `@` (`UID`, `AscSpec.IDN`): `( @ ( 7 + ( a <<< 3 ) ) )` (`wrap`); of a `Buf` field, of `@b`; of a
`List UInt8` field, as `( @l ( 0 , … ) )`, and EVERYWHERE that of a `Nat` field as `( & ( … ) )` (`NID`; so the 3 of `⟨a, 3⟩` is a Nat at once), because a parameter `List UInt8` alone would be the program's input.  The parameter of `@` has type
`UInt64`, so Lean elaborates the WHOLE value at the type it has in the program: also what it rejects there, as this one (around the 7
alone it would hide Lean's rule for shifts), and the parser refuses a value of another type, as a `Buf`.  Outside of a `let` value a
parameter's or a result's type does this.  A `let` in such a value, which `match` also is, is refused unless it is in a call's
argument: Lean postpones it, and `if p.x < 5` would find an open type.
Stricter than Lean: no structure with a `List UInt8` as its only field (the parser reads `( List UInt8 )` as the program's input or output: `m` could
have the structure's type); fields in the order of the declaration; no structure inside a tuple type; projections only of names. -/
import Nano.Lexer.AscSpec
import Nano.Lexer.Lex2Spec
import Nano.Lexer.NameSpec
import Nano.Lexer.DotSpec
namespace TypSpec
open DsSpec

abbrev W := List UInt64

/-! ## words: `( { … } )` is how the lexer writes `{ … }`, `( ⟨ … ⟩ )` how it writes `⟨ … ⟩` -/
def LB : UInt64 := 100   -- `{`
def RB : UInt64 := 101   -- `}`
def LA : UInt64 := 102   -- `⟨`
def RA : UInt64 := 103   -- `⟩`
def LW : UInt64 := 104   -- `{ p with`, before the `p`
def STR : UInt64 := 105  -- `structure`
def WHE : UInt64 := 106  -- `where`
def IND : UInt64 := 107  -- `inductive`
def ARM : UInt64 := 109  -- the first arm of a match on an enum: its constructors, then `then` (`DsSpec.armE`)
def ARN : UInt64 := 110  -- a later arm
def OPW : UInt64 := 121  -- `Option`, before a type (`DotSpec.opt`)
def TST : UInt64 := 114  -- the condition before it is a `Bool` (`DsSpec.cgo`): the test `== true`
def PRP : UInt64 := 115  -- the value that follows is a proposition in Lean: only where a `Bool` is expected (`ValSpec`)

/-- the scrutinee's name `$` (`DsSpec.MU`) -/
def MUW : W := [14, 1, 36, 0]

/-- the first token when it is a name -/
def name (ts : W) : Option (W × W) := (splitTok ts).bind fun (a, r) => if a.head? = some 14 then some (a, r) else none

/-- the pieces of a name between its dots, each as a name (`p.x` is `p`, `x`); from the words after the `14` -/
def pieces : W → List W
  | 1 :: b :: r => if b = 46 then [14, 0] :: pieces r else
      match pieces r with
      | p :: ps => (14 :: 1 :: b :: p.drop 1) :: ps
      | [] => []
  | _ => [[14, 0]]

/-! ## templates: words in which `H` stands for a variable's name (without its closing 0) -/
def H : UInt64 := 256
/-- the template with the name `n` (`14 (1 b)* 0`) in its holes -/
def sub (n : W) (t : W) : W := t.flatMap fun w => if w = H then n.dropLast else [w]
/-- the name `H.x` -/
def dot (x : W) : W := [H, 1, 46] ++ x.drop 1
/-- `H.$`, `H.$$`, …: the part of a structure not yet split -/
def rest (j : Nat) : W := [H, 1, 46] ++ (List.replicate (j + 1) [1, 36]).flatten ++ [0]

structure Fld where
  name : W
  ty : Nat
  /-- the field's value, from the variables of its structure -/
  val : W

structure S where
  name : W
  flds : List Fld
  /-- the constructors of an enum (it has no fields); a structure has none here -/
  ctrs : List W := []
  /-- how many fields each constructor has (`SUMS`; an enum: none) -/
  ars : List Nat := []
  /-- it has `==` -/
  eq : Bool := false
  /-- it is an `Option` -/
  opt : Bool := false
  /-- the type as nested pairs, the value rebuilt from the field variables, and the `let`s that split a variable -/
  type : W
  val : W
  split : W

def sep (k : UInt64) : List W → W
  | [] => []
  | [a] => a
  | a :: r => a ++ [k] ++ sep k r

/-- the plain types are one type for this stage -/
def norm (c : Nat) : Nat := if c = 2 ∨ c = 3 ∨ c = 4 ∨ 1000000 ≤ c then 1 else c
/-- the array types: the codes from 1000000 on -/
def arrT : List (W × W) := AscSpec.arrI
/-- the `let`s that split `cur` into the fields: the first, then the rest -/
def splits : Nat → W → List Fld → W
  | _, _, [] => []
  | _, cur, [a] => [2] ++ dot a.name ++ [9] ++ cur ++ [13]
  | _, cur, [a, b] => [2, 6] ++ dot a.name ++ [15] ++ dot b.name ++ [7, 9] ++ cur ++ [13]
  | j, cur, a :: r => [2, 6] ++ dot a.name ++ [15] ++ rest j ++ [7, 9] ++ cur ++ [13] ++ splits (j + 1) (rest j) r

def row (ss : List S) (c : Nat) : Option S := if c < 5 then none else ss[c - 5]?

/-- the value of constructor `i` of an enum -/
def ctrW (i : Nat) : W := [6] ++ AscSpec.IDN ++ [6, 5] ++ LexSpec.le8 i ++ [7, 7]
/-- the type words, the value of variable `n` and the splitting of variable `n`, for a type code -/
def tyW (ss : List S) (c : Nat) : W := match row ss c with | some s => s.type | none => if 1000000 ≤ c then ((arrT[c - 1000000]?).map (·.1)).getD [] else if c = 2 then [36] else if c = 3 then [37, 38] else if c = 4 then [35] else [3]
def valW (ss : List S) (c : Nat) (n : W) : W := match row ss c with | some s => sub n s.val | none => n
/-- a value of type `c` whose numbers are all 0, from the type's words: `( @ ( 0 ) )` for `UInt64`, `( & ( 0 ) )` for `Nat`, `,` for `×`.  EACH 0 HAS ITS DECLARED TYPE: without a type at the `let` the parser takes a field's
type from this value.  `Buf` and `List UInt8` have no such value: nothing stands there, and the parser refuses the program -/
def zeroW (ss : List S) (c : Nat) : W := if (tyW ss c).any (fun w => w == 97 || w == 98) then [] else (tyW ss c).flatMap fun w =>
  if w = 3 then ctrW 0 else if w = 35 then [6] ++ AscSpec.IDK ++ [6, 5] ++ LexSpec.le8 0 ++ [7, 7] else if w = 16 then [15] else if w = 6 then [6] else if w = 7 then [7] else []
def splitW (ss : List S) (c : Nat) (n : W) : W := match row ss c with | some s => sub n s.split | none => []

/-- a structure from its fields (name, type code) -/
def mkS (ss : List S) (n : W) (fs : List (W × Nat)) : S :=
  let fl := fs.map fun (x, c) => { name := x, ty := c, val := valW ss c (dot x) : Fld }
  { name := n, flds := fl, type := [6] ++ sep 16 (fs.map fun f => tyW ss f.2) ++ [7],
    val := [6] ++ sep 15 (fl.map (·.val)) ++ [7],
    split := splits 0 [H, 0] fl ++ (fs.map fun (x, c) => splitW ss c (dot x)).flatten }


/-! ## enums: a type without fields that is a word for the parser; constructor `i` has the value `( @ ( i ) )` -/
def mkE (n : W) (cs : List W) (q : Bool) : S :=
  { eq := q, name := n, flds := [], ctrs := cs, type := [3], val := [H, 0], split := [] }

/-! ## SUMS: a type whose constructors have fields (Testing/notes/OPTION_DESIGN.md)
`inductive Shape | circle (r : UInt64) | rect (w h : UInt64)` is a structure whose first field is the constructor's number and has the name of the type, and
whose other fields are those of all constructors: `( UInt64 × UInt64 × UInt64 × UInt64 )`.  `Shape.rect a b` is `( @(1) , @(0) , a , b )`:
THE FIELDS OF THE OTHER CONSTRUCTORS ARE 0.  No program can read them: only an arm of a `match` names a field, one of its own constructor. -/
/-- `cs`: the constructors, each with its fields (name, type code) -/
def mkM (ss : List S) (n : W) (cs : List (W × List (W × Nat))) : S :=
  { mkS ss n ((n, 1) :: cs.flatMap (·.2)) with ctrs := cs.map (·.1), ars := cs.map (·.2.length) }
/-- `Option T` for the type `c`, from the row of `Option UInt64` -/
def mkO (ss : List S) (c : Nat) : S := { mkM ss DotSpec.ON [(DotSpec.NONEW, []), (DotSpec.SOMEW, [(DotSpec.fldN DotSpec.SOMEW 1, c)])] with opt := true }
/-- a type with constructors: an enum or a sum -/
def isM (ss : List S) (c : Nat) : Bool := match row ss c with | some s => !s.ctrs.isEmpty | none => false
/-- a tuple type with an enum or a structure in it: a hidden structure `%p`, `%pp`, .. (`SmlSpec`) -/
def isT (ss : List S) (c : Nat) : Bool := match row ss c with | some s => [14, 1, 37, 1, 112].isPrefixOf s.name | none => false
/-- a `,` stands before the `)` that ends this parenthesis -/
def comma : Nat → Nat → W → Bool
  | 0, _, _ => false
  | f + 1, d, ts => match splitTok ts with
    | some (a, r) => if a = [6] then comma f (d + 1) r else if a = [7] then d != 0 && comma f (d - 1) r else (a == [15] && d == 0) || comma f d r
    | none => false
/-- a sum -/
def isSum (ss : List S) (c : Nat) : Bool := match row ss c with | some s => !s.ctrs.isEmpty && !s.flds.isEmpty | none => false
/-- an `Option` -/
def isO (ss : List S) (c : Nat) : Bool := match row ss c with | some s => s.opt | none => false
/-- the number of fields of constructor `i` -/
def arity (ss : List S) (c i : Nat) : Nat := match row ss c with | some s => s.ars.getD i 0 | none => 0
/-- the types of the fields before those of constructor `i` (`t = 0`), of its own (1), after them (2) -/
def part (ss : List S) (c i t : Nat) : List Nat := match row ss c with
  | some s =>
    let l := s.flds.tail.map (·.ty)
    let a := (s.ars.take i).sum
    if t = 0 then l.take a else if t = 1 then (l.drop a).take (s.ars.getD i 0) else l.drop (a + s.ars.getD i 0)
  | none => []
/-- the words of a value of constructor `i` before and after its fields -/
def conA (ss : List S) (c i : Nat) : W :=
  if isSum ss c then [6] ++ ctrW i ++ (part ss c i 0).flatMap (fun t => [15] ++ zeroW ss t) ++ (if arity ss c i = 0 then [] else [15]) else ctrW i
def conZ (ss : List S) (c i : Nat) : W := if isSum ss c then (part ss c i 2).flatMap (fun t => [15] ++ zeroW ss t) ++ [7] else []
/-- the type `Bool`: the enum `%` (`DotSpec.BOOL`) -/
def isB (ss : List S) (c : Nat) : Bool := match row ss c with | some s => !s.ctrs.isEmpty && s.name == [14, 1, 37, 0] | none => false
/-- an enum with `==` -/
def isQ (ss : List S) (c : Nat) : Bool := match row ss c with | some s => !s.ctrs.isEmpty && s.eq | none => false
def isE (ss : List S) (c : Nat) : Bool := match row ss c with | some s => !s.ctrs.isEmpty && s.flds.isEmpty | none => false

/-! ## names -/
/-- the type of this name (the last one: only `DotSpec.ON`, which no text can write as a type, is the name of more than one) -/
def codeOf (ss : List S) (n : W) : Option Nat := (ss.reverse.findIdx? fun s => s.name == n).map fun i => ss.length + 4 - i
/-- a name a def, a parameter, a `let` or a field may bind: no dot, not a structure's name -/
def okVar (ss : List S) (n : W) : Bool := (codeOf ss n).isNone && (pieces n.tail).length == 1

/-- field `x` of type `c`: its index and row (the number of a sum's constructor is no field) -/
def fld (ss : List S) (c : Nat) (x : W) : Option (Nat × Fld) :=
  (row ss c).bind fun s => let l := if s.ctrs = [] then s.flds else s.flds.tail
    (l.findIdx? fun f => f.name == x).bind fun i => (l[i]?).map fun f => (i, f)

/-- the constructor `a` (`C.red`, or `.red` where the type `e` is expected): its type and its number -/
def ctr? (ss : List S) (env : List (W × Nat)) (e : Nat) (a : W) : Option (Nat × Nat) :=
  match pieces a.tail with
  | [n, x] => (if n = [14, 0] then some e else if n = DotSpec.ON then (if isO ss e then some e else none) else if (env.lookup n).isSome then none else codeOf ss n).bind fun c =>
    (row ss c).bind fun s => (s.ctrs.findIdx? fun y => y == x).map fun i => (c, i)
  | _ => none

/-- the constructors `C.red | .green … then` of an arm of a match on type `c`: their numbers in front of the ones `seen` before,
none of them twice, each with one word 8 per field; and the rest -/
def arm (ss : List S) (env : List (W × Nat)) (c : Nat) : Nat → List Nat → W → Option (List Nat × W)
  | 0, _, _ => none
  | f + 1, seen, ts => (name ts).bind fun (a, r) => (ctr? ss env c a).bind fun (c', i) =>
    if c' ≠ c ∨ seen.contains i = true ∨ (r.takeWhile (· == 8)).length ≠ arity ss c i then none else
    match r.dropWhile (· == 8) with
    | 33 :: r1 => some (i :: seen, r1)
    | 18 :: r1 => arm ss env c f (i :: seen) r1
    | _ => none
/-- the numbers of an arm in the order of the text (`arm` puts the last one first) -/
def new (seen l : List Nat) : List Nat := (l.take (l.length - seen.length)).reverse
/-- every constructor had its arm -/
def full (ss : List S) (c : Nat) (l : List Nat) : Bool := match row ss c with | some s => (List.range s.ctrs.length).all l.contains | none => false

/-- `( if 1 == $ then $ else 2 )`: the scrutinee `$` is one of these numbers -/
def orW (m : W) : List Nat → W
  | [] => []
  | [i] => 5 :: LexSpec.le8 i
  | i :: r => [32, 5] ++ LexSpec.le8 i ++ [23] ++ m ++ [33] ++ m ++ [34] ++ orW m r
/-- the number of the scrutinee's constructor: `$`, or the first field of `$` -/
def tagW (ss : List S) (c : Nat) : W := match row ss c with | some s => if isSum ss c then sub MUW (dot s.name) else MUW | none => MUW
/-- the test of an arm -/
def armW (m : W) (l : List Nat) : W := [32] ++ (if l.length = 1 then orW m l else [6] ++ orW m l ++ [7]) ++ [23] ++ m ++ [33]

/-- the number of a piece that is one digit from 1 to 9 (`p.1`; no name starts with a digit), else 0 -/
def digit (x : W) : Nat := match x with | [14, 1, d, 0] => if 49 ≤ d ∧ d ≤ 57 then d.toNat - 48 else 0 | _ => 0
/-- the same for a digit and a `$` (`DotSpec.pat`): the last field -/
def lastd (x : W) : Nat := match x with | [14, 1, d, 1, 36, 0] => if 49 ≤ d ∧ d ≤ 57 then d.toNat - 48 else 0 | _ => 0
/-- the field of `.x`, of `.1` or of `.2$` (with a digit its name has fewer than 128 characters: the text written stays small) -/
def proj (ss : List S) (c : Nat) (x : W) : Option Fld :=
  if digit x + lastd x = 0 then (fld ss c x).map (·.2)
  else ((row ss c).bind fun s => if s.ctrs ≠ [] then none else if digit x = 0 ∧ lastd x ≠ s.flds.length then none else s.flds[digit x + lastd x - 1]?).filter fun f => f.name.length ≤ 255

/-- the type of `p.x.y` from the type `c` of `p`, and the words of `.x.y`, a field by its name also after `.1` -/
def path (ss : List S) : Nat → List W → Option (Nat × W)
  | c, [] => some (c, [0])
  | c, x :: r => (proj ss c x).bind fun f => (path ss f.ty r).map fun (c', w) => (c', [1, 46] ++ (f.name.drop 1).dropLast ++ w)

/-- the type of a name that starts with a local, and the name with its fields by name -/
def local? (ss : List S) (env : List (W × Nat)) (n : W) : Option (Nat × W) :=
  match pieces n.tail with
  | b :: r => (env.lookup b).bind fun c => (path ss c r).map fun (c', w) => (c', b.dropLast ++ w)
  | [] => none

/-- `mk`, and the names of what Lean itself defines for every structure (`rec` `recOn` `casesOn` `ctorIdx` `noConfusion`
`noConfusionType` `_sizeOf_1` `_sizeOf_inst`) or for every enum (`ctorElim` `ctorElimType`; `ofNat` `ofNat_ctorIdx` with `deriving DecidableEq`): no field and no constructor -/
def MK : W := [14, 1, 109, 1, 107, 0]
def badFld : List W := [MK,
  [14, 1, 114, 1, 101, 1, 99, 0],
  [14, 1, 114, 1, 101, 1, 99, 1, 79, 1, 110, 0],
  [14, 1, 99, 1, 97, 1, 115, 1, 101, 1, 115, 1, 79, 1, 110, 0],
  [14, 1, 99, 1, 116, 1, 111, 1, 114, 1, 73, 1, 100, 1, 120, 0],
  [14, 1, 110, 1, 111, 1, 67, 1, 111, 1, 110, 1, 102, 1, 117, 1, 115, 1, 105, 1, 111, 1, 110, 0],
  [14, 1, 110, 1, 111, 1, 67, 1, 111, 1, 110, 1, 102, 1, 117, 1, 115, 1, 105, 1, 111, 1, 110, 1, 84, 1, 121, 1, 112, 1, 101, 0],
  [14, 1, 95, 1, 115, 1, 105, 1, 122, 1, 101, 1, 79, 1, 102, 1, 95, 1, 49, 0],
  [14, 1, 95, 1, 115, 1, 105, 1, 122, 1, 101, 1, 79, 1, 102, 1, 95, 1, 105, 1, 110, 1, 115, 1, 116, 0],
  [14, 1, 99, 1, 116, 1, 111, 1, 114, 1, 69, 1, 108, 1, 105, 1, 109, 0],
  [14, 1, 99, 1, 116, 1, 111, 1, 114, 1, 69, 1, 108, 1, 105, 1, 109, 1, 84, 1, 121, 1, 112, 1, 101, 0],
  [14, 1, 111, 1, 102, 1, 78, 1, 97, 1, 116, 0],
  [14, 1, 111, 1, 102, 1, 78, 1, 97, 1, 116, 1, 95, 1, 99, 1, 116, 1, 111, 1, 114, 1, 73, 1, 100, 1, 120, 0]]

/-- a type's name, or `Option T`: the row after that of `T` (`top`) -/
def named (ss : List S) (ts : W) : Option (Nat × W) := match ts with
  | 121 :: 3 :: r => if isO ss 5 then some (5, r) else none
  | 121 :: r => (name r).bind fun (T, r1) => (codeOf ss T).bind fun c => if isO ss (c + 1) then some (c + 1, r1) else none
  | _ => (name ts).bind fun (T, r) => (codeOf ss T).map (·, r)

/-! ## expressions -/
/-- the parts of an expression that are open, innermost first.  Every one saves the expected type `e` of the expression
around it, the number `n` of locals there, and its `l` -/
inductive K
  | body                              -- of a def or a clause
  | letv (x : W) (m : Nat) | letp (x y : W)   -- the value of a `let`; `m`: 1 inside a call of its type's identity, `@ ( … )`, 2 a scrutinee that starts with no name, or with none after its first `(`s
  | arm (c : Nat) (seen : List Nat) (t : Nat)  -- an arm of a match on enum `c`; these constructors had their arm; `t`: the type of the arms before (0: none)
  | cond | thn | els (t : Nat)        -- `els t`: the `then` branch has type `t`
  | par
  | args (ps : List Nat) (res : Nat) (mk : Nat)   -- arguments of these types are still to come; `mk`: 0 of a call, 1 of `P.mk`, `i + 2` of constructor `i`
  | tup (c0 c i m : Nat)              -- part `i` of a pair of type `c` in `( , )` of type `c0`; `m`: so many more pairs end with its `)` (`isT`)
  | anon (c i : Nat) | recd (c i : Nat)            -- field `i` of `⟨ ⟩`, of `{ }`
  | wth (c i : Nat) (p : W)                        -- field `i` of `{ p with }`

structure Fr where
  k : K
  e : Nat
  n : Nat
  l : Nat

structure D where
  name : W
  ps : List Nat
  res : Nat

structure St where
  env : List (W × Nat)
  stk : List Fr
  /-- the expected type (0: none), and the type of the operand just read (0: an operand must come) -/
  e : Nat
  c : Nat
  /-- 1: inside a `let` value, and not in an argument of a call there; 2: the same, and inside `( @ ( … ) )` -/
  l : Nat

def push (s : St) (k : K) (e : Nat) (l : Nat) : St :=
  { s with stk := ⟨k, s.e, s.env.length, s.l⟩ :: s.stk, e := e, c := 0, l := l }
/-- leave the innermost part -/
def back (s : St) (f : Fr) (stk : List Fr) : St :=
  { env := s.env.drop (s.env.length - f.n), stk := stk, e := f.e, c := 0, l := f.l }

/-- the state after a `let` value.  If no type is expected of the `let` itself (it ends the value of another `let`), only a
type without a structure may follow: Lean postpones such a value, and a structure's type would not be known in time -/
def after (s : St) (env : List (W × Nat)) : St := { s with env := env ++ s.env, e := if s.e = 0 then 1 else s.e }

/-- the expected type of the operand that comes next -/
def want (s : St) : Nat := match s.stk with | ⟨.args (p :: _) _ _, _, _, _⟩ :: _ => p | _ => s.e
def inArgs (s : St) : Bool := match s.stk with | ⟨.args _ _ _, _, _, _⟩ :: _ => true | _ => false
/-- the words after the first `(`s -/
def opens : W → W := List.dropWhile (· == 6)
/-- the operand that comes next is an argument of `P.mk` or of a constructor -/
def inFld (s : St) : Bool := match s.stk with | ⟨.args _ _ mk, _, _, _⟩ :: _ => mk ≠ 0 | _ => false

/-- **an operand of type `t` is complete**: it must have the expected type; an argument moves on to the next one, and the
last one completes the call.  The words that follow it -/
def done (ss : List S) (s : St) (t : Nat) : Option (W × St) :=
  if want s ≠ 0 ∧ norm (want s) ≠ norm t then none else
  match s.stk with
  | ⟨.args (_ :: ps) res mk, e, n, l⟩ :: r =>
    if ps ≠ [] then some (if mk ≠ 0 then [15] else [], { s with stk := ⟨.args ps res mk, e, n, l⟩ :: r, c := 0 })
    else if e ≠ 0 ∧ norm e ≠ norm res then none
    else some (if mk = 0 then [] else if mk = 1 then [7] else conZ ss res (mk - 2), { back s ⟨.args [] res mk, e, n, l⟩ r with c := res })
  | _ => some ([], { s with c := t })

/-- the operand is complete, and so are the `else` branches that end with it -/
def close : List Fr → St → Option St
  | ⟨.els t, e, n, l⟩ :: r, s => if norm s.c = norm t then close r { back s ⟨.els t, e, n, l⟩ r with c := t } else none
  | _, s => some s

/-- the binary operators -/
def isOp (k : UInt64) : Bool := (10 ≤ k && k ≤ 12) || k == 22 || k == 24 || k == 25 || (26 ≤ k && k ≤ 29)
/-- how many arguments a primitive has -/
def prim (k : UInt64) : Option Nat :=
  if k = 43 ∨ k = 141 ∨ k = 146 then some 0 else if k ∈ [138, 139, 144, 145, 148, 149] then some 1 else if k = 136 ∨ k = 140 ∨ k = 150 then some 3 else if k ∈ [135, 137, 142, 143, 147] then some 2 else if k = 39 ∨ k = 41 ∨ k = 44 ∨ k = 129 ∨ k = 130 ∨ k = 131 ∨ k = 132 ∨ k = 133 then some 1 else if k = 46 then some 3
  else if (40 ≤ k ∧ k ≤ 47) ∨ k = 134 then some 2 else none

/-- the identity defs on `UInt64`, `Nat`, `Buf` and `List UInt8` (no Lean names) -/
def UID : W := AscSpec.IDN
def NID : W := AscSpec.IDK
def BID : W := [14, 1, 64, 1, 98, 0]
def LID : W := [14, 1, 64, 1, 108, 0]
/-- `def @b ( a : Buf ) : Buf := a` -/
def BDEF : W := [1] ++ BID ++ [6, 14, 1, 97, 0, 8, 36, 7, 8, 36, 9, 14, 1, 97, 0]
/-- `def @l ( a : UInt64 × List UInt8 ) : List UInt8 := let ( b , c ) := a ; c` -/
def LDEF : W := [1] ++ LID ++ [6, 14, 1, 97, 0, 8, 3, 16, 37, 38, 7, 8, 37, 38, 9, 2, 6, 14, 1, 98, 0, 15, 14, 1, 99, 0, 7, 9, 14, 1, 97, 0, 13, 14, 1, 99, 0]

/-- in an arm of a match on an enum, with nothing around it but branches of `if`: a match here would take the next arm -/
def inArm : List Fr → Bool
  | ⟨.thn, _, _, _⟩ :: r => inArm r
  | ⟨.els _, _, _, _⟩ :: r => inArm r
  | ⟨.arm _ _ _, _, _, _⟩ :: _ => true
  | _ => false

/-- is the value of a field of type `c`, in a part with `l`, written as `( @ ( … ) )`?  (`l` is 2 inside of it.)  A `let` (a `match` is one) in such a value is
refused, except in an argument of a call: Lean postpones it, and a later `p.x < 5` finds the type of `p.x` open -/
def wrap (ss : List S) (l : Nat) (c : Nat) : Bool := c == 4 || (l == 1 && (norm c == 1 || isE ss c))
/-- the words before a value of a field of type `c` -/
def opn (c : Nat) (b : Bool) : W :=
  if b then (if 1000000 ≤ c then [6] ++ ((arrT[c - 1000000]?).map (·.2)).getD [] ++ [6] else if c = 2 then [6] ++ BID ++ [6] else if c = 3 then [6] ++ LID ++ [6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 15] else if c = 4 then [6] ++ NID ++ [6] else [6] ++ UID ++ [6]) else []
def shut (b : Bool) : W := if b then [7, 7] else []

/-- the identity on the type `c`, `@:T`, for `Option T` `@: T`; its def is written where the type is declared (`top`) -/
def tid (ss : List S) (c : Nat) : W :=
  let n (c : Nat) := match row ss c with | some s => s.name.drop 1 | none => [0]
  [14, 1, 64, 1, 58] ++ (if isO ss c then [1, 32] ++ (if c = 5 then [0] else n (c - 1)) else n c)
/-- `T := let …` (also after `(`s), `T` the type `c` -/
def blkAt (ss : List S) (c : Nat) (r : W) : Bool := match named ss r with
  | some (c', 9 :: r1) => c' == c && (opens r1).head? == some 2
  | _ => false
/-- `let x : T := let …` occurs for the type `c`: a block, which the number rule accepts only where its type is known, as in an argument -/
def blk (ss : List S) (c : Nat) : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => (a == [8] && blkAt ss c r) || blk ss c f r
    | none => false
/-- `def @:T ( a : … ) : … := a`, if `ts` needs it -/
def tdef (ss : List S) (c : Nat) (ts : W) : W :=
  if blk ss c (ts.length + 1) ts then [1] ++ tid ss c ++ [6, 14, 1, 97, 0, 8] ++ tyW ss c ++ [7, 8] ++ tyW ss c ++ [9, 14, 1, 97, 0] else []

/-- the values of the fields from `i` up to `j` of variable `p`, a `,` after each -/
def keep (s : S) (p : W) (i j : Nat) : W := ((s.flds.drop i).take (j - i)).flatMap fun f => sub p f.val ++ [15]
/-- the values of the fields from `i` on, a `,` before each -/
def tail (s : S) (p : W) (i : Nat) : W := (s.flds.drop i).flatMap fun f => [15] ++ sub p f.val

/-- `x :=` where field `x` of type `c` must come -/
def fldEq (ss : List S) (c : Nat) (r : W) : Option (Nat × Fld × W) :=
  (name r).bind fun (x, r1) => match r1 with
    | 9 :: r2 => (fld ss c x).map fun (i, f) => (i, f, r2)
    | _ => none

/-- one step where an operand must come (`s.c = 0`): the words written, the new state, the rest -/
def opnd (ss : List S) (ds : List D) (s : St) (ts : W) : Option (W × St × W) :=
  (splitTok ts).bind fun (a, r) =>
  /- the operand `w` of type `t`; an argument of `P.mk` is a field's value (an enum's needs no `@`: its type is known) -/
  let fin (w : W) (t : Nat) (r : W) : Option (W × St × W) :=
    let b := inFld s && (want s == 4 || s.l == 1) && norm t == 1; (done ss s t).map fun (w', s2) => (opn (want s) b ++ w ++ shut b ++ w', s2, r)
  if a = [2] then
    if inArgs s ∨ 1 < s.l then none else
    match r with
    | 6 :: r1 => (name r1).bind fun (x, r2) => match r2 with
      | 15 :: r3 => (name r3).bind fun (y, r4) => match r4 with
        | 7 :: 9 :: r5 => if !okVar ss x || !okVar ss y then none else
            some ([2, 6] ++ x ++ [15] ++ y ++ [7, 9], push s (.letp x y) 0 1, r5)
        | _ => none
      | _ => none
    | _ => (name r).bind fun (x, r1) => if !okVar ss x then none else
      match r1 with
      | 9 :: r2 => some ([2] ++ x ++ [9], push s (.letv x (if x = MUW ∧ (opens r2).head? ≠ some 14 then 2 else 0)) 0 1, r2)
      | 8 :: r2 => (named ss r2).bind fun (c, r3) => match r3 with
        | 9 :: r4 => if isE ss c then some ([2] ++ x ++ [9] ++ UID ++ [6], push s (.letv x 1) c 0, r4)
          else if (opens r4).head? = some 2 then some ([2] ++ x ++ [9] ++ tid ss c ++ [6], push s (.letv x 1) c 0, r4)
          else some ([2] ++ x ++ [9], push s (.letv x 0) c 1, r4)
        | _ => none
      | _ => none
  else if a = [ARM] then
    if inArgs s ∨ inArm s.stk = true then none else
    match s.env with
    | (_, c) :: _ => if !isM ss c then none else
      (arm ss s.env c (r.length + 1) [] r).map fun (l, r1) =>
        if full ss c l then ([], s, r1) else (armW (tagW ss c) (new [] l), push s (.arm c l 0) s.e s.l, r1)
    | [] => none
  else if a = [PRP] then (if isB ss (want s) = true then some ([], s, r) else none)
  else if a = [32] then (if inArgs s then none else some ([32], push s .cond 0 0, r))
  else if a = [6] then
    match r with
    | k :: r1 =>
      if (k = LA ∨ k = LB ∨ k = LW) ∧ isM ss (want s) = true then none
      else if k = LA then (row ss (want s)).bind fun t => (t.flds.head?).map fun f =>
        let b := wrap ss s.l f.ty; ([6] ++ opn f.ty b, push s (.anon (want s) 0) f.ty (if b then 2 else s.l), r1)
      else if k = LB then (fldEq ss (want s) r1).bind fun (i, f, r2) =>
        let b := wrap ss s.l f.ty; if i ≠ 0 then none else some ([6] ++ opn f.ty b, push s (.recd (want s) 0) f.ty (if b then 2 else s.l), r2)
      else if k = LW then (name r1).bind fun (p, r2) => (local? ss s.env p).bind fun (c, _) =>
        if want s ≠ c then none else
        (row ss c).bind fun t => (fldEq ss c r2).map fun (i, f, r3) =>
          let b := wrap ss s.l f.ty; ([6] ++ keep t p 0 i ++ opn f.ty b, push s (.wth c i p) f.ty (if b then 2 else s.l), r3)
      else if isT ss (want s) = true ∧ comma (r.length + 1) 0 r = true then (row ss (want s)).bind fun t => (t.flds.head?).map fun f =>
        let b := wrap ss s.l f.ty; ([6] ++ opn f.ty b, push s (.tup (want s) (want s) 0 0) f.ty (if b then 2 else s.l), r)
      else let b := inFld s && wrap ss s.l (want s); some (opn (want s) b ++ [6], push s .par (want s) (if b then 2 else s.l), r)
    | [] => none
  else if a.head? = some 5 then fin a 1 r
  else if a = [30] then (match r with | 31 :: r1 => fin [30, 31] 1 r1 | _ => none)
  else if a.head? = some 14 then
    match local? ss s.env a with
    | some (c, n) => fin (valW ss c n) c r
    | none =>
      match ctr? ss s.env (want s) a with
      | some (c, i) => (if arity ss c i = 0 then (done ss s c).map fun (w', s2) => (conA ss c i ++ conZ ss c i ++ w', s2, r)
          else if inArgs s then none else some (conA ss c i, push s (.args (part ss c i 1) c (i + 2)) 0 s.l, r))
      | none =>
      match pieces a.tail with
      | [n] =>
        if (s.env.lookup n).isSome then none else
        (ds.find? fun d => d.name == n).bind fun d =>
          if d.ps = [] then fin a d.res r
          else if inArgs s then none else some (a, push s (.args d.ps d.res 0) 0 0, r)
      | [n, m] =>
        if (s.env.lookup n).isSome ∨ m ≠ MK ∨ inArgs s = true then none else
        (codeOf ss n).bind fun c => if isM ss c then none else (row ss c).map fun t => ([6], push s (.args (t.flds.map (·.ty)) c 1) 0 s.l, r)
      | _ => none
  else match a with
    | [k] => (prim k).bind fun n =>
        if n = 0 then fin a 1 r else if inArgs s then none else some (a, push s (.args (List.replicate n 1) 1 0) 0 0, r)
    | _ => none

/-- one step after an operand of type `s.c ≠ 0`, at the word `k` -/
def oper (ss : List S) (s0 : St) (k : UInt64) (r : W) : Option (W × St × W) :=
  if isOp k then (if s0.c = 1 ∧ s0.e < 2 then some ([k], { s0 with e := 1, c := 0 }, r) else none) else
  (close s0.stk s0).bind fun s =>
  match s.stk with
  | [] => none
  | f :: st =>
    let s1 := back s f st
    /- the end of a value inside `( @ ( … ) )` -/
    let e := shut (decide (f.l < 2) && decide (1 < s.l))
    /- the end `w` of a `( … )` whose value has type `t` -/
    let fin (w : W) (t : Nat) (r : W) : Option (W × St × W) := (done ss s1 t).map fun (w', s2) => (w ++ w', s2, r)
    match f.k with
    | .letv x m => if k = 13 ∧ ¬ (m = 2 ∧ isM ss s.c = true) then
        some ((if m = 1 then [7] else []) ++ [13] ++ splitW ss s.c x, after s1 [(x, s.c)], r) else none
    | .arm c seen t =>
      if k ≠ ARN ∨ (t ≠ 0 ∧ norm t ≠ norm s.c) then none else
      if r.head? = some 34 then some ([34], push s1 (.els s.c) s1.e s1.l, r.tail) else
      (arm ss s1.env c (r.length + 1) seen r).map fun (l, r1) =>
        if full ss c l then ([34], push s1 (.els s.c) s1.e s1.l, r1)
        else ([34] ++ armW (tagW ss c) (new seen l), push s1 (.arm c l s.c) s1.e s1.l, r1)
    | .letp x y => if k ≠ 13 then none else if norm s.c = 1 then some ([13], after s1 [(y, 1), (x, 1)], r) else
        if isT ss s.c = false then none else (row ss s.c).bind fun t => match t.flds with
          | [f, g] => some ([13] ++ splitW ss f.ty x ++ splitW ss g.ty y, after s1 [(y, g.ty), (x, f.ty)], r)
          | _ => none
    | .cond =>
      if k = TST then (if isB ss s.c then some ([23, 5, 1, 0, 0, 0, 0, 0, 0, 0], { s with e := s.c, env := s1.env }, r) else none)
      else if k = 23 ∨ k = 20 ∨ k = 60 then (if s.c = 1 ∨ s.c = 4 ∨ (k = 23 ∧ isQ ss s.c = true) then some ([k], { s with c := 0, e := s.c, env := s1.env }, r) else none)
      else if k = 33 then some ([33], push s1 .thn s1.e s1.l, r) else none
    | .thn => if k = 34 then some ([34], push s1 (.els s.c) s1.e s1.l, r) else none
    | .par =>
      if k = 7 then fin ([7] ++ e) s.c r
      else if k = 15 ∧ norm s.c = 1 ∧ s.e < 2 then some ([15], { s with e := 1, c := 0, env := s1.env }, r) else none
    | .tup c0 c i m => (row ss c).bind fun t => match t.flds[i + 1]? with
      | some g => if k ≠ 15 then none else
          if isT ss g.ty = true ∧ comma (r.length + 1) 0 r = true then (row ss g.ty).bind fun t2 => (t2.flds.head?).map fun g2 =>
            let b := wrap ss s1.l g2.ty; (e ++ [15, 6] ++ opn g2.ty b, push s1 (.tup c0 g.ty 0 (m + 1)) g2.ty (if b then 2 else s1.l), r)
          else let b := wrap ss s1.l g.ty; some (e ++ [15] ++ opn g.ty b, push s1 (.tup c0 c (i + 1) m) g.ty (if b then 2 else s1.l), r)
      | none => if k = 7 then fin (e ++ List.replicate (m + 1) 7) c0 r else none
    | .anon c i => (row ss c).bind fun t => match t.flds[i + 1]? with
      | some g => let b := wrap ss s1.l g.ty; if k = 15 then some (e ++ [15] ++ opn g.ty b, push s1 (.anon c (i + 1)) g.ty (if b then 2 else s1.l), r) else none
      | none => (match r with | 7 :: r1 => if k = RA then fin (e ++ [7]) c r1 else none | _ => none)
    | .recd c i => (row ss c).bind fun t => match t.flds[i + 1]? with
      | some g => if k = 15 then (fldEq ss c r).bind fun (j, _, r1) =>
          let b := wrap ss s1.l g.ty; if j = i + 1 then some (e ++ [15] ++ opn g.ty b, push s1 (.recd c j) g.ty (if b then 2 else s1.l), r1) else none else none
      | none => (match r with | 7 :: r1 => if k = RB then fin (e ++ [7]) c r1 else none | _ => none)
    | .wth c i p => (row ss c).bind fun t =>
      if k = 15 then (fldEq ss c r).bind fun (j, g, r1) =>
        let b := wrap ss s1.l g.ty; if i < j then some (e ++ [15] ++ keep t p (i + 1) j ++ opn g.ty b, push s1 (.wth c j p) g.ty (if b then 2 else s1.l), r1) else none
      else if k = RB then
        match r with
        | 7 :: r1 => fin (e ++ tail t p (i + 1) ++ [7]) c r1
        | _ => none
      else none
    | _ => none

/-- the word after which a body ends: a clause's `|`, `def`, `structure`, `inductive` -/
def ends (ts : W) : Bool := match ts with | [] => true | k :: _ => k == 18 || k == 1 || k == STR || k == IND

/-- **an expression** up to the end of its body: the words written and the rest -/
def expr (ss : List S) (ds : List D) : Nat → St → W → Option (W × W)
  | 0, _, _ => none
  | f + 1, s, ts =>
    if s.c = 0 then (opnd ss ds s ts).bind fun (w, s', r) => (expr ss ds f s' r).map fun (o, r') => (w ++ o, r')
    else if ends ts then
      (close s.stk s).bind fun s' => match s'.stk with | [⟨.body, _, _, _⟩] => some ([], ts) | _ => none
    else match ts with
      | k :: r => (oper ss s k r).bind fun (w, s', r1) => (expr ss ds f s' r1).map fun (o, r') => (w ++ o, r')
      | [] => none

/-! ## declarations -/
/-- a type without a structure: its words up to a word that is not a type's, or a `)` that it did not open (`d`) -/
def plainTy : Nat → W → W × W
  | _, [] => ([], [])
  | d, k :: r =>
    if k = 7 ∧ d = 0 then ([], k :: r)
    else if k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 16 ∨ (35 ≤ k ∧ k ≤ 38) ∨ k = 96 ∨ k = 97 ∨ k = 98 then
      let (w, r') := plainTy (if k = 6 then d + 1 else if k = 7 then d - 1 else d) r
      (k :: w, r')
    else ([], k :: r)

/-- a type: a structure's name, or a type without one: its code, its words, the rest -/
def ty (ss : List S) (ts : W) : Option (Nat × W × W) :=
  if ts.head? = some 14 ∨ ts.head? = some OPW then (named ss ts).map fun (c, r) => (c, tyW ss c, r)
  else let (w, r) := plainTy 0 ts; if w = [] then none else some (1, w, r)

/-- names up to a word that is none -/
def names : Nat → W → List W × W
  | 0, ts => ([], ts)
  | f + 1, ts => match name ts with
    | some (n, r) => let (l, r') := names f r; (n :: l, r')
    | none => ([], ts)

/-- `( a b : T ) ( c : U ) …`: the names with their codes, the words, the rest -/
def binders (ss : List S) : Nat → W → Option (List (W × Nat) × W × W)
  | 0, _ => none
  | f + 1, 6 :: ts =>
    let (ns, r) := names (f + 1) ts
    match r with
    | 8 :: r1 => (ty ss r1).bind fun (c, w, r2) => match r2 with
      | 7 :: r3 => (binders ss f r3).map fun (bs, w', r4) => (ns.map (·, c) ++ bs, [6] ++ ns.flatten ++ [8] ++ w ++ [7] ++ w', r4)
      | _ => none
    | _ => none
  | _ + 1, ts => some ([], [], ts)

/-- `T → U → … → R`: the codes, the words, the rest -/
def arrows (ss : List S) : Nat → W → Option (List Nat × W × W)
  | 0, _ => none
  | f + 1, ts => (ty ss ts).bind fun (c, w, r) => match r with
    | 17 :: r1 => (arrows ss f r1).map fun (cs, w', r2) => (c :: cs, w ++ [17] ++ w', r2)
    | _ => some ([c], w, r)

/-- `, a , b =>`: the names, the words, the rest -/
def pats : Nat → W → Option (List W × W × W)
  | 0, _ => none
  | f + 1, 15 :: ts => (name ts).bind fun (n, r) => (pats f r).map fun (l, w, r') => (n :: l, [15] ++ n ++ w, r')
  | _ + 1, 19 :: ts => some ([], [19], ts)
  | _ + 1, _ => none

/-- a body whose names are `bs` and whose type is `res`: the structures among the names are split first -/
def body (ss : List S) (ds : List D) (bs : List (W × Nat)) (res : Nat) (ts : W) : Option (W × W) :=
  if bs.all fun b => okVar ss b.1 then
    (expr ss ds (2 * ts.length + 2) { env := bs.reverse, stk := [⟨.body, 0, 0, 0⟩], e := res, c := 0, l := 0 } ts).map
      fun (w, r) => ((bs.map fun b => splitW ss b.2 b.1).flatten ++ w, r)
  else none

/-- `a , b ,`: the names before the counter's pattern, their words, the rest -/
def pre : Nat → W → List W × W × W
  | 0, ts => ([], [], ts)
  | f + 1, ts => match name ts with
    | some (n, 15 :: r) => let (l, w, r') := pre f r; (n :: l, n ++ [15] ++ w, r')
    | _ => ([], [], ts)

/-- a clause of a fuel loop: `| a , 0 , b => e`, or `| a , n + 1 , b => e` (`step`); `cs`: all parameters, the counter too -/
def clause (ss : List S) (ds : List D) (step : Bool) (cs : List Nat) (res : Nat) (ts : W) : Option (W × W) :=
  match ts with
  | 18 :: r0 => let (n0, w0, r) := pre (r0.length + 1) r0; (splitTok r).bind fun (a, r1) =>
    (if step then (if a.head? = some 14 ∧ r1.take 10 = [10, 5, 1, 0, 0, 0, 0, 0, 0, 0] then some (a ++ r1.take 10, [(a, 1)], r1.drop 10) else none)
     else if a = [5, 0, 0, 0, 0, 0, 0, 0, 0] then some (a, [], r1) else none).bind fun (w, nb, r2) =>
    (pats (r2.length + 1) r2).bind fun (ns, w', r3) =>
      if n0.length + 1 + ns.length ≠ cs.length then none else
      (body ss ds ((n0 ++ ns).zip (cs.eraseIdx n0.length) ++ nb) res r3).map fun (o, r4) => ([18] ++ w0 ++ w ++ w' ++ o, r4)
  | _ => none

/-- the type of a field: `UInt64`, `Nat`, `Buf`, `List UInt8` (also written `Bytes`) or an earlier structure or enum -/
def fldTy (ss : List S) : W → Option (Nat × W)
  | 3 :: r => some (1, r)
  | 35 :: r => some (4, r)
  | 36 :: r => some (2, r)
  | 37 :: 38 :: r => some (3, r)
  | 4 :: r => some (3, r)
  | 98 :: r => some (1000003, r)
  | 97 :: 3 :: r => some (1000000, r)
  | 97 :: 96 :: r => some (1000001, r)
  | 97 :: 38 :: r => some (1000002, r)
  | ts => named ss ts

/-- the fields `x : T` of a declaration.  A field may not have the name of an earlier
structure: it is a local in the types of the fields after it, so there Lean would not read the name as the structure -/
def decls (ss : List S) : Nat → W → Option (List (W × Nat) × W)
  | 0, _ => none
  | f + 1, ts => match name ts with
    | some (x, 8 :: r) => (fldTy ss r).bind fun (c, r1) =>
      (decls ss f r1).bind fun (l, r2) =>
        if x ∈ badFld ∨ okVar ss x = false ∨ (l.any fun q => q.1 == x) = true then none else some ((x, c) :: l, r2)
    | _ => some ([], ts)

/-- the names `a c@k b c@k+1 …` of a group: the fields' names; none of the user's names is a type's (Lean: it hides the type in the fields after it) -/
def two (ss : List S) : Nat → W → Option (List W × W)
  | 0, _ => none
  | f + 1, ts => match name ts with
    | some (a, r) => (name r).bind fun (x, r1) => if okVar ss a && (pieces x.tail).length == 1 then (two ss f r1).map fun (l, r2) => (x :: l, r2) else none
    | none => some ([], ts)
/-- the groups `( a c@1 b c@2 : T ) …` of a constructor: its fields with their types, no `Buf`, no list and no `Nat` -/
def cflds (ss : List S) : Nat → W → Option (List (W × Nat) × W)
  | 0, _ => none
  | f + 1, 6 :: ts => (two ss (f + 1) ts).bind fun (xs, r) => match r with
    | 8 :: r1 => (fldTy ss r1).bind fun (c, r2) => match r2 with
      | 7 :: r3 => if c = 2 ∨ c = 3 ∨ c = 4 then none else (cflds ss f r3).map fun (l, r4) => (xs.map (·, c) ++ l, r4)
      | _ => none
    | _ => none
  | _ + 1, ts => some ([], ts)
/-- the constructors of a declaration with their fields -/
def ctrF (ss : List S) : Nat → W → Option (List (W × List (W × Nat)) × W)
  | 0, _ => none
  | f + 1, ts => match name ts with
    | some (c, r) => (cflds ss (f + 1) r).bind fun (l, r1) => (ctrF ss f r1).map fun (cs, r2) => ((c, l) :: cs, r2)
    | none => some ([], ts)

/-- the constructors of an enum: different names without a dot -/
def ctrsOk : List W → Bool
  | [] => true
  | x :: r => !badFld.contains x && (pieces x.tail).length == 1 && !r.contains x && ctrsOk r

/-- `: T →` after a def's name: a loop -/
def isLp (ss : List S) : W → Bool
  | 8 :: r => (ty ss r).any fun (_, _, r1) => r1.head? == some 17
  | _ => false

/-- a new type; if the program uses `Option` (the first type is `Option UInt64`), the type `Option` of it comes next -/
def addT (ss : List S) (s : S) : List S :=
  let s1 := ss ++ [s]
  if isO ss 5 then s1 ++ [mkO s1 (ss.length + 5)] else s1
/-- the identities on the new type `s` and on its `Option`, if the rest `r` needs them -/
def defT (ss : List S) (s : S) (r : W) : W :=
  let k := ss.length + 5
  (if isE (ss ++ [s]) k then [] else tdef (ss ++ [s]) k r) ++ (if isO ss 5 then tdef (addT ss s) (k + 1) r else [])

/-- **the declarations** -/
def top : Nat → List S → List D → W → Option W
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => some []
  | f + 1, ss, ds, k :: ts => (name ts).bind fun (n, r) =>
    if !okVar ss n || (ds.any fun d => d.name == n) then none else
    if k = STR then
      if NameSpec.rootNames.contains (NameSpec.nm n.tail) then none else
      match r with
      | w :: r1 => if w ≠ WHE then none else (decls ss (r1.length + 1) r1).bind fun (fs, r2) =>
          if fs = [] ∨ fs.map (·.2) = [3] then none else let s := mkS ss n fs; (top f (addT ss s) ds r2).map (defT ss s r2 ++ ·)
      | [] => none
    else if k = IND then
      if NameSpec.rootNames.contains (NameSpec.nm n.tail) then none else
      match r with
      | w :: r1 => (ctrF ss (r1.length + 1) r1).bind fun (cs, r2) =>
        if (w ≠ WHE ∧ w ≠ 116 ∧ w ≠ 118) ∨ cs = [] ∨ 62 < cs.length ∨ ctrsOk (cs.map (·.1)) = false then none else
        let s := if cs.all (·.2.isEmpty) then mkE n (cs.map (·.1)) (w != WHE) else mkM ss n cs
        (top f (addT ss s) ds r2).map (defT ss s r2 ++ ·)
      | [] => none
    else if k = 1 then
      if isLp ss r then
        (arrows ss (r.tail.length + 1) r.tail).bind fun (cs, w, r2) =>
        (clause ss ds false cs.dropLast (cs.getLast?.getD 0) r2).bind fun (z, r3) =>
        let ds' := ds ++ [⟨n, cs.dropLast, cs.getLast?.getD 0⟩]
        (clause ss ds' true cs.dropLast (cs.getLast?.getD 0) r3).bind fun (s, r4) =>
        (top f ss ds' r4).map fun o => [1] ++ n ++ [8] ++ w ++ z ++ s ++ o
      else (binders ss (r.length + 1) r).bind fun (bs, w, r1) => match r1 with
        | 8 :: r2 => (ty ss r2).bind fun (c, w', r3) => match r3 with
          | 9 :: r4 => (body ss ds bs c r4).bind fun (o, r5) =>
            (top f ss (ds ++ [⟨n, bs.map (·.2), c⟩]) r5).map fun o' => [1] ++ n ++ w ++ [8] ++ w' ++ [9] ++ o ++ o'
          | _ => none
        | _ => none
    else none

/-- nothing for this stage: no word of it and no dot in a name -/
def noTy : Nat → W → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => !(decide (99 < a.headD 0) || (a.head? == some 14 && (pieces a.tail).length != 1)) && noTy f r

/-- the name `n` occurs -/
def occurs (n : W) : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => a == n || occurs n f r | none => false

/-- **the types stage**: a text without structures is unchanged; the def of `@` is put first if this stage is the first to use
`@` (`AscSpec.dsA` has put it there if the text has a `let x : UInt64 :=`); fewer than 2^24 words out -/
def tyDs (ts : W) : Option W :=
  if noTy (ts.length + 1) ts then some ts else
  /- a program with `Option` starts with the declaration of `Option UInt64` -/
  let s0 := if DotSpec.OPT.isPrefixOf ts then [mkO [] 1] else []
  let r := if DotSpec.OPT.isPrefixOf ts then ts.drop DotSpec.OPT.length else ts
  ((top (r.length + 1) s0 [] r).map ((if s0 = [] then [] else tdef s0 5 r) ++ ·)).bind fun o =>
    let has (n : W) (d : W) : W := if occurs n (o.length + 1) o then d else []
    let o' := (if occurs UID (ts.length + 1) ts then [] else has UID AscSpec.IDDEF) ++ (if occurs NID (ts.length + 1) ts then [] else has NID AscSpec.IDDEFK) ++ has BID BDEF ++ has LID LDEF ++ (arrT.flatMap fun (t, i) => if occurs i (ts.length + 1) ts then [] else has i (AscSpec.arrDef t i)) ++ o
    if o'.length < 2 ^ 24 then some o' else none

end TypSpec

/- Nano/Lexer/OpSpec: the SPECIFICATION of the prefix operators `~~~a` and `-a` (part of the desugaring stage `C.t10`,
code `C.t97`; used by `DsSpec.ds`), independent of its code.  Lean (Init/Notation.lean, 4.35.0-rc3):

    prefix:75 "-" => Neg.neg            prefix:100 "~~~" => Complement.complement

both `unop%`: the operand and the operator belong to the operator tree around them (Lean/Elab/Extra.lean), so a numeral
in `-5 + a` has the type of `a`.  `ops ts = some ts'`: the token words `ts` (lexer tokens 54 = `~~~`, 11 = `-`) become
`ts'` without prefix operators, one binary operator each (`uop`), M = 2^64 - 1:

    `~~~ E`  is  `( E ^^^ M )`  (`compl_eq`)          `- E`  is  `( E * M )`  (`neg_eq`)

M is a numeral in the same operator tree, on the right.  So the rewrite gives no operand a type it does not have in Lean: a
tree of numerals stays one (`-5` alone: Lean's `Int`; nano: arithmetic on untyped numerals, rejected by NumSpec).
* E is what Lean reads there: for `~~~` a function and its arguments (precedence 100: `~~~a <<< 3` is `(~~~a) <<< 3`),
  for `-` also shifts (precedence 75: `-a <<< 3` is `-(a <<< 3)`); either may start with more prefix operators.
* A `-` is a prefix operator where no operand stands before it.  As in Lean none stands after a shift (`a <<< -b`) or
  after `~~~` (`~~~-a`); Lean's `f ~~~a` is no application.
Narrower than Lean on purpose (rejected, never read differently): the operand may not start with `if`, `let`, `match`
(`-if c then a else b`). -/
import Nano.Lexer.PipeSpec
namespace OpSpec
open DsSpec (splitTok)

theorem compl_eq (x : UInt64) : ~~~x = x ^^^ 18446744073709551615 := by
  apply UInt64.toBitVec_inj.1
  rw [UInt64.toBitVec_not, UInt64.toBitVec_xor,
    show (18446744073709551615 : UInt64).toBitVec = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes]
theorem neg_eq (x : UInt64) : -x = x * 18446744073709551615 := by
  rw [show (18446744073709551615 : UInt64) = -1 by decide, UInt64.mul_neg, UInt64.mul_one]

/-- one row per prefix operator, by its cell: the binary operator of its rewrite (1: `-`, `*`; 2: `~~~`, `^^^`) -/
def uop (c : Nat) : UInt64 := if c = 1 then 12 else 22

/-- `op M )`: the end of a prefix operator's rewrite -/
def close (c : Nat) : List UInt64 := [uop c, 5, 255, 255, 255, 255, 255, 255, 255, 255, 7]

/-- what a token is here (`q`: the state before it): 1 the prefix operator `-`, 2 `~~~`, 3 a shift, 4 `~~~` after an
operand, 0 any other -/
def kind (a : List UInt64) (q : Nat) : Nat :=
  if a = [54] then (if q = 1 then 4 else 2)
  else if a = [11] then (if q = 0 ∨ q = 4 then 1 else 0)
  else if a = [28] ∨ a = [29] then 3 else 0

/-- the prefix operators on top of the stack end here (`s`: before a shift, which stays in the operand of a `-`): their
ends and the stack below them -/
def pop (s : Bool) : List Nat → List UInt64 × List Nat
  | c :: r => if c = 0 ∨ (c = 1 ∧ s = true) then ([], c :: r) else (close c ++ (pop s r).1, (pop s r).2)
  | [] => ([], [])

/-- the rewrite.  `cs`: the stack, innermost first: 0 the text or an open parenthesis, 1 a `-`, 2 a `~~~` whose operand is
being read.  `q`: 0 an operand may start here, 1 the last token ends an operand; an operand must start here: 2 after a
shift, 3 after `~~~`, 4 after a prefix `-` -/
def go : Nat → List UInt64 → List Nat → Nat → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], cs, q => if q ≤ 1 ∧ (pop false cs).2.length = 1 then some (pop false cs).1 else none
  | f + 1, ts, cs, q => (splitTok ts).bind fun (a, r) =>
    if PipeSpec.cls a = 0 then (go f r cs 1).map (a ++ ·)
    else if PipeSpec.cls a = 2 then (go f r (0 :: cs) 0).map (a ++ ·)
    else if kind a q = 4 then none
    else if kind a q = 1 ∨ kind a q = 2 then (go f r (kind a q :: cs) (5 - kind a q)).map ([6] ++ ·)
    else if 2 ≤ q then none
    else
      let p := pop (kind a q == 3) cs
      if PipeSpec.cls a = 3 then (if p.2.length ≤ 1 then none else (go f r p.2.tail 1).map ((p.1 ++ a) ++ ·))
      else (go f r p.2 (if kind a q = 3 then 2 else 0)).map ((p.1 ++ a) ++ ·)

/-- every token is well formed and none is a prefix operator: no `~~~`, and every `-` follows an operand (`p`: the token
before) -/
def noOp : Nat → List UInt64 → List UInt64 → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | f + 1, ts, p => match splitTok ts with
    | none => false
    | some (a, r) => a != [54] && (a != [11] || PipeSpec.cls p == 0 || PipeSpec.cls p == 3) && noOp f r a

/-- **the prefix operators**: a text without them is unchanged; fewer than 2^24 words out -/
def ops (ts : List UInt64) : Option (List UInt64) :=
  if noOp (ts.length + 1) ts [] then some ts
  else (go (ts.length + 1) ts [0] 0).bind fun o => if o.length < 2 ^ 24 then some o else none

end OpSpec

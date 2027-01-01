/- Nano/Lexer/OpSpec: the SPECIFICATION of the operator forms: the prefix operators `~~~a` and `-a`, the names
`UInt64.add a b`, and `max a b`, `min a b` (part of the desugaring stage `C.t10`, code `C.t97`; used by `DsSpec.ds`), independent of its code.

PREFIX OPERATORS.  Lean (Init/Notation.lean, 4.35.0-rc3):

    prefix:75 "-" => Neg.neg            prefix:100 "~~~" => Complement.complement

both `unop%`: the operand and the operator belong to the operator tree around them (Lean/Elab/Extra.lean), so a numeral
in `-5 + a` has the type of `a`.  `ops ts = some ts'`: the token words `ts` (lexer tokens 54 = `~~~`, 11 = `-`, 55 = `.`)
become `ts'` without these forms.  M = 2^64 - 1:

    `~~~ E`  is  `( E ^^^ M )`  (`compl_eq`)          `- E`  is  `( E - 1 ^^^ M )`  (`neg_eq`; `-` binds tighter than `^^^`)

`^^^` with M is an operator of `UInt64` only: a `Nat` has none, M is no `UInt8`.  So `-n` of a `Nat` is refused, as in Lean (`E * M` would be a product of Nats).

M is a numeral in the same operator tree, on the right.  So the rewrite gives no operand a type it does not have in Lean: a
tree of numerals stays one (`-5` alone: Lean's `Int`; nano: arithmetic on untyped numerals, rejected by NumSpec).
* E is what Lean reads there: for `~~~` a function and its arguments (precedence 100: `~~~a <<< 3` is `(~~~a) <<< 3`),
  for `-` also shifts (precedence 75: `-a <<< 3` is `-(a <<< 3)`); either may start with more prefix operators.
* A `-` is a prefix operator where no operand stands before it.  As in Lean none stands after a shift (`a <<< -b`) or
  after `~~~` (`~~~-a`); Lean's `f ~~~a` is no application.
Narrower than Lean on purpose (rejected, never read differently): the operand may not start with `if`, `let`, `match`
(`-if c then a else b`).

NAMES.  For the operators of `methods` (`add` is `+`, .., `shiftLeft` is `<<<`), A and B one token or a parenthesis:

    `UInt64.add A B`  is  `( ( A &&& (M : UInt64) ) + B )`   (`UInt64.add` is the instance's `+`: `rfl`; `and_eq`)

* `&&& M` changes nothing and says that A is a `UInt64`: M is no `UInt8`, and a `Nat` has no `&&&`.  B then has the same type: no operator takes a `UInt64` and another type.
  M has its type written.  `AscSpec.dsA` reads it: `ds` runs `dsN`, of which this stage is a part, before `dsA`, and no stage between them looks into `( number : UInt64 )`; so it
  becomes `(@ M)`, as if the program had it, and the def `@` is put in front.  No text can write the name `@`, so nothing in the program can stand for it or hide it.
  Why with its type: every operand of `UInt64.add` is a `UInt64` in Lean, and here too; and M must not be a number without a type to the left of a shift, which NumSpec refuses
  (`UInt64.add a b + (b <<< 2)`).  A numeral the program writes as B is still one: `UInt64.add a 3 + (b <<< 2)` is refused, as `a + 3 + (b <<< 2)` is.  In `- E` M stays without a type: `-5` alone is an `Int` in Lean.
* An application binds tightest (`~~~UInt64.add a b * c` is `(~~~(UInt64.add a b)) * c`), and as an argument it needs parentheses.
Narrower than Lean on purpose: the dot form `a.add b` (its receiver needs its type at once, which no form of the parser's
language asks for without cost; Testing/notes/FE_UNARY.md), an operator name without its arguments.

MAX, MIN.  `max P Q` is `( if P < Q then Q else P )`, `min P Q` is `( if Q < P then Q else P )` (`max_eq`, `min_eq`), P and Q
one token (a name, a numeral); they are copied, so nothing is computed twice.  Lean's `max` has one type for both, as the
`<` and the branches of the rewrite.
Narrower than Lean on purpose: an operand in parentheses (`max (a + 1) b`: bind it with `let`), and other uses of the
names `max`, `min` in a program with an operator form (a variable or a definition called `max`). -/
import Nano.Lexer.PipeSpec
namespace OpSpec
open DsSpec (splitTok)

theorem compl_eq (x : UInt64) : ~~~x = x ^^^ 18446744073709551615 := by
  apply UInt64.toBitVec_inj.1
  rw [UInt64.toBitVec_not, UInt64.toBitVec_xor,
    show (18446744073709551615 : UInt64).toBitVec = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes]
theorem neg_eq (x : UInt64) : -x = x - 1 ^^^ 18446744073709551615 := by
  rw [← compl_eq, UInt64.neg_eq_not_add]; apply UInt64.toBitVec_inj.1; exact BitVec.not_sub_one_eq_not_add_one.symm
theorem and_eq (x : UInt64) : x &&& 18446744073709551615 = x := by
  apply UInt64.toBitVec_inj.1
  rw [UInt64.toBitVec_and, show (18446744073709551615 : UInt64).toBitVec = BitVec.allOnes 64 by rfl, BitVec.and_allOnes]

theorem max_eq (x y : UInt64) : max x y = if x < y then y else x := by
  show (if x ≤ y then y else x) = _
  by_cases h : x < y
  · rw [ite_eq_left h, ite_eq_left (UInt64.le_of_lt h)]
  · rw [ite_eq_right h]; split
    · exact UInt64.le_antisymm (UInt64.not_lt.1 h) (by assumption)
    · rfl
theorem min_eq (x y : UInt64) : min x y = if y < x then y else x := by
  show (if x ≤ y then x else y) = _
  by_cases h : y < x
  · rw [ite_eq_left h, ite_eq_right (UInt64.not_le.2 h)]
  · rw [ite_eq_right h, ite_eq_left (UInt64.not_lt.1 h)]

/-- the end of a rewrite, by its cell: 1 (`-`) `- 1 ^^^ M )`, 2 (`~~~`) `^^^ M )`, 3 (a named operator, after A) `&&& ( M : UInt64 ) )` -/
def close (c : Nat) : List UInt64 :=
  if c = 3 then [26, 6, 5, 255, 255, 255, 255, 255, 255, 255, 255, 8, 3, 7, 7]
  else (if c = 1 then [11, 5, 1, 0, 0, 0, 0, 0, 0, 0] else []) ++ [22, 5, 255, 255, 255, 255, 255, 255, 255, 255, 7]

/-- one row per operator with a name: the characters of its name in Lean's `UInt64` namespace, and its token -/
def methods : List (List UInt64 × UInt64) :=
  [([97, 100, 100], 10),                                       -- add, `+`
   ([115, 117, 98], 11),                                       -- sub, `-`
   ([109, 117, 108], 12),                                      -- mul, `*`
   ([120, 111, 114], 22),                                      -- xor, `^^^`
   ([100, 105, 118], 24),                                      -- div, `/`
   ([109, 111, 100], 25),                                      -- mod, `%`
   ([108, 97, 110, 100], 26),                                  -- land, `&&&`
   ([108, 111, 114], 27),                                      -- lor, `|||`
   ([115, 104, 105, 102, 116, 76, 101, 102, 116], 28),         -- shiftLeft, `<<<`
   ([115, 104, 105, 102, 116, 82, 105, 103, 104, 116], 29)]    -- shiftRight, `>>>`

/-- `max`, `min`: like `methods`, with numbers that are no tokens -/
def fns : List (List UInt64 × UInt64) := [([109, 97, 120], 48), ([109, 105, 110], 49)]

/-- the token words of the identifier with the characters `cs` -/
def ident (cs : List UInt64) : List UInt64 := 14 :: cs.flatMap (fun c => [1, c]) ++ [0]

/-- the operator token of a name token (`none`: not a row of `methods`) -/
def mtag (m : List UInt64) : Option UInt64 := (methods.find? fun e => ident e.1 == m).map (·.2)

/-- `max` (`some 48`) or `min` (`some 49`) -/
def fn (m : List UInt64) : Option UInt64 := (fns.find? fun e => ident e.1 == m).map (·.2)

/-- two operands of one token each, and the words after them (no `.` follows: `max a b.add c`) -/
def two (r : List UInt64) : Option (List UInt64 × List UInt64 × List UInt64) :=
  (splitTok r).bind fun (x, r1) => if PipeSpec.cls x = 0 then
    (splitTok r1).bind fun (y, r2) => if PipeSpec.cls y = 0 ∧ r2.head? ≠ some 55 then some (x, y, r2) else none
  else none

/-- `( if X < Y then Q else P )`; `max P Q` has X = P, Y = Q, `min P Q` has X = Q, Y = P -/
def sel (k : UInt64) (p q : List UInt64) : List UInt64 :=
  [6, 32] ++ (if k = 48 then p else q) ++ [20] ++ (if k = 48 then q else p) ++ [33] ++ q ++ [34] ++ p ++ [7]

/-- a token `a` before a `.`, and the words `r` after the `.`: the words written, the rest, and the new cell of `go` -/
def named (a r : List UInt64) : Option (List UInt64 × List UInt64 × Nat) :=
  (splitTok r).bind fun (m, r2) => (mtag m).bind fun k =>
    if a = [3] then some ([6, 6], r2, k.toNat + 3)
    else none

/-- what a token is here (`q`: the state before it): 1 the prefix operator `-`, 2 `~~~`, 3 a shift, 4 a `~~~` or `.` where
none may stand, 0 any other -/
def kind (a : List UInt64) (q : Nat) : Nat :=
  if a = [54] then (if q = 1 ∨ q = 5 then 4 else 2)
  else if a = [11] then (if q = 0 ∨ q = 4 then 1 else 0)
  else if a = [28] ∨ a = [29] then 3 else if a = [55] then 4 else 0

/-- the prefix operators on top of the stack end here (`s`: before a shift, which stays in the operand of a `-`): their
ends and the stack below them -/
def pop (s : Bool) : List Nat → List UInt64 × List Nat
  | c :: r => if c = 0 ∨ 3 ≤ c ∨ (c = 1 ∧ s = true) then ([], c :: r) else (close c ++ (pop s r).1, (pop s r).2)
  | [] => ([], [])

/-- the state after an operand: 6 when it is an argument (the top cell waits for one), else 1 -/
def after (cs : List Nat) : Nat := if 3 ≤ cs.headD 0 then 6 else 1

/-- the rewrite.  `cs`: the stack, innermost first: 0 the text or an open parenthesis, 1 a `-`, 2 a `~~~` whose operand is
being read, 3 a named operator before its last argument, k + 3 the operator k before its first one.  `q`: 0 an operand may
start here, 1 the last token ends an operand; an operand must start here: 2 after a shift, 3 after `~~~`, 4 after a
prefix `-`, 5 an argument (one token or a parenthesis); 6 an argument just ended (no token is read) -/
def go : Nat → List UInt64 → List Nat → Nat → Option (List UInt64)
  | 0, _, _, _ => none
  | f + 1, ts, cs, q =>
    if q = 6 then
      if cs.headD 0 = 3 then (go f ts cs.tail 1).map ([7] ++ ·)
      else if cs.headD 0 < 3 then none
      else (go f ts (3 :: cs.tail) 5).map ((close 3 ++ [UInt64.ofNat (cs.headD 0 - 3)]) ++ ·)
    else if ts = [] then (if q ≤ 1 ∧ (pop false cs).2.length = 1 then some (pop false cs).1 else none)
    else (splitTok ts).bind fun (a, r) =>
      if r.head? = some 55 then
        if q = 1 ∨ q = 5 then none
        else (named a r.tail).bind fun (w, r2, c) => (go f r2 (c :: cs) 5).map (w ++ ·)
      else if PipeSpec.cls a = 0 then match fn a with
        | none => (go f r cs (after cs)).map (a ++ ·)
        | some k => if q = 1 ∨ q = 5 then none
          else (two r).bind fun (x, y, r2) => (go f r2 cs (after cs)).map (sel k x y ++ ·)
      else if PipeSpec.cls a = 2 then (go f r (0 :: cs) 0).map (a ++ ·)
      else if kind a q = 4 then none
      else if kind a q = 1 ∨ kind a q = 2 then (go f r (kind a q :: cs) (5 - kind a q)).map ([6] ++ ·)
      else if 2 ≤ q then none
      else
        let p := pop (kind a q == 3) cs
        if PipeSpec.cls a = 3 then
          (if p.2.length ≤ 1 then none else (go f r p.2.tail (after p.2.tail)).map ((p.1 ++ a) ++ ·))
        else (go f r p.2 (if kind a q = 3 then 2 else 0)).map ((p.1 ++ a) ++ ·)

/-- every token is well formed and there is nothing to rewrite: no `~~~`, no `.`, no `max` or `min` with two
one-token operands, and every `-` follows an operand (`p`: the token before) -/
def noOp : Nat → List UInt64 → List UInt64 → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | f + 1, ts, p => match splitTok ts with
    | none => false
    | some (a, r) =>
      (a != [54] && a != [55]) && (a != [11] || PipeSpec.cls p == 0 || PipeSpec.cls p == 3) &&
        ((fn a).isNone || (two r).isNone) && noOp f r a

/-- **the operator forms**: a text without them is unchanged; fewer than 2^24 words out -/
def ops (ts : List UInt64) : Option (List UInt64) :=
  if noOp (ts.length + 1) ts [] then some ts
  else (go (2 * ts.length + 2) ts [0] 0).bind fun o => if o.length < 2 ^ 24 then some o else none

end OpSpec

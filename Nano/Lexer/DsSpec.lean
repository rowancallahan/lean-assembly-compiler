/- Nano/Lexer/DsSpec: the SPECIFICATION of the match desugaring stage (`C.t10`;
Testing/notes/archive/SYNTAX_EXP.md §2), independent of its code.  `ds ts = some ts'`: the lexer's token words `ts` desugar to
the token words `ts'` that the parser reads.  A token is `5` + 8 value words, `14 (1 b)* 0` (an identifier) or one word.
`match E with | 3 => a | 7 => b | y => c` becomes `let μ := E; if μ == 3 then a else if μ == 7 then b else let y := μ; c`
where μ = `MU`, an identifier no Lean text can spell; `| _ => e` becomes `else e`; a FIRST arm `| (x, y) => e` becomes
`let (x, y) := μ; e`.  Matches are tracked per paren depth (`cs`, innermost first): 0 none, 1 open (no catch-all arm
yet), 2 closed.  A match ends at the `)` of its depth, the next `def` (depth 0 only) or the end of the text, and must be
closed by then; an arm after the catch-all arm is rejected; a match inside a scrutinee is rejected; two literal arms of
one match with the same value are rejected (`dupOk`; Lean: redundant alternative). -/
import Nano.Main.Prelude
import Nano.Lexer.Lex2Spec
namespace DsSpec

/-- the identifier `$` (not a Lean name): the scrutinee's slot -/
def MU : List UInt64 := [14, 1, 36, 0]
/-- the identifiers `match`, `with`, `_` -/
def MATCH : List UInt64 := [14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0]
def WITH : List UInt64 := [14, 1, 119, 1, 105, 1, 116, 1, 104, 0]
def WILD : List UInt64 := [14, 1, 95, 0]

/-- the rest of an identifier token after its `14`: `(1 b)* 0` -/
def identTok : List UInt64 → Option (List UInt64 × List UInt64)
  | 0 :: r => some ([0], r)
  | 1 :: b :: r => (identTok r).map fun (w, r') => (1 :: b :: w, r')
  | _ => none

/-- the first token and the rest -/
def splitTok : List UInt64 → Option (List UInt64 × List UInt64)
  | [] => none
  | k :: r =>
    if k = 5 then (if 8 ≤ r.length then some (5 :: r.take 8, r.drop 8) else none)
    else if k = 14 then (identTok r).map fun (w, r') => (14 :: w, r')
    else some ([k], r)

/-- an arm's pattern and the rest after its `=>` -/
inductive Pat | lit (w : List UInt64) | wild | var (y : List UInt64) | pair (x y : List UInt64)

def pat (ts : List UInt64) : Option (Pat × List UInt64) :=
  (splitTok ts).bind fun (a, r) =>
    if a.head? = some 5 then (match r with | 19 :: r' => some (.lit a, r') | _ => none)
    else if a = WILD then (match r with | 19 :: r' => some (.wild, r') | _ => none)
    else if a.head? = some 14 then (match r with | 19 :: r' => some (.var a, r') | _ => none)
    else if a = [6] then
      (splitTok r).bind fun (x, r1) =>
        if x.head? = some 14 then
          match r1 with
          | 15 :: r2 => (splitTok r2).bind fun (y, r3) =>
              if y.head? = some 14 then (match r3 with | 7 :: 19 :: r4 => some (.pair x y, r4) | _ => none) else none
          | _ => none
        else none
    else none

/-- the code of an arm (`first`: the first arm of its match) and whether it is the catch-all arm -/
def armCode (first : Bool) : Pat → Option (List UInt64 × Bool)
  | .lit w => some ((if first then [] else [34]) ++ [32] ++ MU ++ [23] ++ w ++ [33], false)
  | .wild => some ((if first then [] else [34]), true)
  | .var y => some ((if first then [] else [34]) ++ [2] ++ y ++ [9] ++ MU ++ [13], true)
  | .pair x y => if first then some ([2, 6] ++ x ++ [15] ++ y ++ [7, 9] ++ MU ++ [13], true) else none

def cell (c : Bool) : Nat := if c then 2 else 1

/-- the desugaring loop: `cs` the match cells per depth (innermost first), `sc` inside a scrutinee -/
def go : Nat → List UInt64 → List Nat → Bool → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], cs, sc => if !sc ∧ cs.length = 1 ∧ cs.head? ≠ some 1 then some [] else none
  | f + 1, ts, cs, sc => (splitTok ts).bind fun (a, r) =>
    if sc then
      if a = WITH then
        match r with
        | 18 :: r1 => (pat r1).bind fun (p, r2) => (armCode true p).bind fun (w, c) =>
            (go f r2 (cell c :: cs.tail) false).map fun o => [13] ++ w ++ o
        | _ => none
      else if a = MATCH ∨ a = [18] ∨ a = [19] then none
      else (go f r cs true).map (a ++ ·)
    else if a = MATCH then
      if cs.head? = some 1 then none else (go f r cs true).map ([2] ++ MU ++ [9] ++ ·)
    else if a = WITH then none
    else if a = [18] then
      if cs.head? = some 1 then
        (pat r).bind fun (p, r2) => (armCode false p).bind fun (w, c) =>
          (go f r2 (cell c :: cs.tail) false).map (w ++ ·)
      else if cs.head? = some 2 then none
      else (go f r cs false).map (18 :: ·)
    else if a = [6] then (go f r (0 :: cs) false).map (6 :: ·)
    else if a = [7] then
      if cs.head? = some 1 ∨ cs.length ≤ 1 then none else (go f r cs.tail false).map (7 :: ·)
    else if a = [1] then
      if cs.length = 1 ∧ cs.head? ≠ some 1 then (go f r [0] false).map (1 :: ·) else none
    else (go f r cs false).map (a ++ ·)

/-- **no redundant arm**: two literal arms of one match never have the same value (Lean rejects a redundant
alternative; a literal word is its value mod 2^64).  Matches and arms are found as `go` finds them.  Each match gets a
fresh number at its `with` (`m`: the last one); `ids`: per paren depth (innermost first) the number of the match open
there (0: none, or after its catch-all arm); `seen`: the (match number, literal) pairs of the arms read so far;
`sc`: inside a scrutinee.  Only `true` matters (a text `go` rejects may pass). -/
def dupOk : Nat → List UInt64 → List Nat → List (Nat × List UInt64) → Nat → Bool → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, [], _, _, _, _ => true
  | f + 1, ts, ids, seen, m, sc => match splitTok ts with
    | none => true
    | some (a, r) =>
      if sc then
        if a = WITH then
          match r with
          | 18 :: r1 => match pat r1 with
            | some (.lit w, r2) => dupOk f r2 ((m + 1) :: ids.tail) ((m + 1, w) :: seen) (m + 1) false
            | some (_, r2) => dupOk f r2 (0 :: ids.tail) seen (m + 1) false
            | none => true
          | _ => true
        else dupOk f r ids seen m true
      else if a = MATCH then dupOk f r ids seen m true
      else if a = [18] then
        match ids.head? with
        | some k =>
          if k = 0 then dupOk f r ids seen m false
          else match pat r with
            | some (.lit w, r2) => if seen.contains (k, w) then false else dupOk f r2 ids ((k, w) :: seen) m false
            | some (_, r2) => dupOk f r2 (0 :: ids.tail) seen m false
            | none => true
        | none => dupOk f r ids seen m false
      else if a = [6] then dupOk f r (0 :: ids) seen m false
      else if a = [7] then dupOk f r ids.tail seen m false
      else if a = [1] then dupOk f r [0] seen m false
      else dupOk f r ids seen m false

/-- every token is well formed and none is `match` -/
def noMatch : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => a != MATCH && noMatch f r

/-- **the scope frame** (archive/SYNTAX_EXP.md, frame rule): the lexer's scope markers (`LexSpec.scopeTok`) may only
open scopes before every other token (`ph = 0`) and close them after every other token (`ph = 2`); each `end` names the
innermost open scope (`st`, innermost first; `[]`: an unnamed section); scopes may stay open at the end, as in Lean.
The other tokens, in order.  So all definitions are in the same scope, and nano's flat names mean what Lean's do. -/
def frame : Nat → List UInt64 → Nat → List (List UInt64) → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => some []
  | f + 1, k :: r, ph, st =>
    if k = 48 then
      (if ph = 0 then (match splitTok r with | some (n, r') => frame f r' 0 (n :: st) | none => none) else none)
    else if k = 50 then (if ph = 0 then frame f r 0 ([] :: st) else none)
    else if k = 49 then
      (match splitTok r with | some (n, r') => if st.head? = some n then frame f r' 2 st.tail else none | none => none)
    else if k = 51 then (if st.head? = some [] then frame f r 2 st.tail else none)
    else if ph = 2 then none
    else match splitTok (k :: r) with
      | some (a, r') => (frame f r' 1 st).map (a ++ ·)
      | none => none

/-- `let x := []` or `let x := ([])` (LEAN_DIFF M17): Lean infers `[]`'s element type only from a later use and rejects the
def when nothing fixes it (`don't know how to synthesize implicit argument α`); nano rejects every such let (stricter).
`r`: the tokens after the let's name -/
def nilAt (r : List UInt64) : Bool := r.take 3 == [9, 30, 31] || r.take 5 == [9, 6, 30, 31, 7]

/-- no token `let`, name, `:= []` -/
def noNilLet : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) =>
      !(a == [2] && (match splitTok r with | some (n, r') => n.head? == some 14 && nilAt r' | none => false)) &&
        noNilLet f r

/-- the match desugaring of the framed tokens -/
def ds0 (ts : List UInt64) : Option (List UInt64) :=
  if !noNilLet (ts.length + 1) ts then none else
  if ts.length < 2 ^ 24 then
    if noMatch (ts.length + 1) ts then some ts
    else if !dupOk (ts.length + 1) ts [0] [] 0 false then none
    else (go (ts.length + 1) ts [0] false).bind fun o => if o.length < 2 ^ 24 then some o else none
  else none

/-! ## Conditions (Testing/notes/FEAT_COMPARE.md): `>` `>=` `<=` `!=` `&&` `||` `!` and `( c )` in an `if` condition

Lean reads `a > b` as `b < a`, `a >= b` as `¬ (a < b)`, `a <= b` as `¬ (b < a)`, `a != b` as `!(a == b)`; `!`, `&&`, `||`
are `Bool`'s `not`, `and`, `or` (left to right, `and`/`or` stop early), and `if c then` on a `Bool` is
`if c = true then` (checked on 4.35.0-rc3: `#print` shows `if (decide (a > b) && decide (c < d)) = true then`).  The
parser only knows `if A < B` and `if A == B`, so `cmpDs` rewrites each condition into those, keeping every operand in
source order (A before B, as Lean elaborates them; nano evaluates A first):
* an operand pair `A op B` becomes `( A ) op' ( B )`; for `>` and `<=` both sides are xor-ed with M = 2^64 - 1, which
  reverses the order (`xorM_lt`: `a ^^^ M < b ^^^ M ↔ b < a`); op' is `<` or `==`;
* an and-chain `E1 && … && En` becomes `( if E1 then ( if E2 then … 1 … else 0 ) else 0 )`: a value 1 or 0; a negated
  element (`>=`, `<=`, `!=`, or under `!`) is `( if E then 0 else … )` instead;
* an or-chain `A1 || … || Am` becomes `( if A1 == 1 then 1 else ( if A2 == 1 then 1 else … 0 ) )`;
* a parenthesised condition `( c )` is an element `( if V == 1 then … )` with `V` its value;
* the condition `if c then` becomes `if V == 1 then`.  Two short forms: one `<` or `==` and nothing else at the
  condition's depth (a PLAIN condition, the only form before this stage) is unchanged; one `>` and nothing else is
  `if ( A ) ^^^ M < ( B ) ^^^ M then`.
The new tokens (52-58) are accepted nowhere else.  A text whose conditions are all plain and which has no new token is
unchanged (`noRw`). -/

/-- the numerals 1, 0 and `^^^` 2^64 - 1 -/
def ONE : List UInt64 := [5, 1, 0, 0, 0, 0, 0, 0, 0]
def ZERO : List UInt64 := [5, 0, 0, 0, 0, 0, 0, 0, 0]
def XM : List UInt64 := [22, 5, 255, 255, 255, 255, 255, 255, 255, 255]
/-- `== 1 then` -/
def EQ1 : List UInt64 := [23, 5, 1, 0, 0, 0, 0, 0, 0, 0, 33]

/-- xor with M reverses the order of UInt64 (the rewrite of `>` and `<=`) -/
theorem xorM (x : UInt64) : (x ^^^ 18446744073709551615).toNat = 18446744073709551615 - x.toNat := by
  have e : (x ^^^ 18446744073709551615).toBitVec = ~~~x.toBitVec := by
    rw [UInt64.toBitVec_xor]
    rw [show (18446744073709551615 : UInt64).toBitVec = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes]
  rw [← UInt64.toNat_toBitVec, e, BitVec.toNat_not, UInt64.toNat_toBitVec]
theorem xorM_lt (a b : UInt64) : (a ^^^ 18446744073709551615 < b ^^^ 18446744073709551615) ↔ b < a := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, xorM, xorM]
  have := a.toNat_lt; have := b.toNat_lt; omega

/-- a comparison token: `<` 20, `==` 23, `>` 52, `>=` 53, `<=` 54, `!=` 55 -/
def isCmp (k : UInt64) : Bool := k == 20 || k == 23 || (52 ≤ k && k ≤ 55)
/-- its test (`==` for `==` and `!=`, else `<`) -/
def cmpCore (k : UInt64) : UInt64 := if k == 23 || k == 55 then 23 else 20
/-- negated: `>=` `<=` `!=` -/
def cmpNeg (k : UInt64) : Nat := if 53 ≤ k && k ≤ 55 then 1 else 0
/-- operands xor-ed with M: `>` `<=` -/
def cmpSw (k : UInt64) : Nat := if k == 52 || k == 54 then 1 else 0
/-- a token an operand holds at its own depth: a numeral, a name, `+ - * ^^^ / % &&& ||| <<< >>> [ ]`, a prim -/
def isOpnd : List UInt64 → Bool
  | k :: _ => k == 5 || k == 14 || (10 ≤ k && k ≤ 12) || k == 22 || (24 ≤ k && k ≤ 31) || (39 ≤ k && k ≤ 47)
  | [] => false
/-- a token of this stage: `>` `>=` `<=` `!=` `&&` `||` `!` (52-58) -/
def isNew : List UInt64 → Bool
  | k :: _ => 52 ≤ k && k ≤ 58
  | [] => false

/-- the class of a condition from its counts: `n` comparisons, flags (0/1) `g` a `>`, `w` a `>=` `<=` `!=`, `l` a `&&`
`||` `!`, `o` a `||`, `i` an `if`.  0: none (a parenthesised operand), 1: one `<` or `==` alone, 2: one `>` alone,
3: other, 4: with `||`; an `if` makes it 0 -/
def cls (n g w l o i : Nat) : Nat :=
  if i = 1 then 0 else if o = 1 then 4 else if l = 1 ∨ 2 ≤ n then 3
  else if n = 1 then (if g = 1 then 2 else if w = 1 then 3 else 1) else 0

/-- `cls` of the tokens at depth 0 (`d`) from here to the `then` or `)` of depth 0 (or the end) -/
def scan : Nat → List UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, _, _ => 0
  | f + 1, ts, d, n, g, w, l, o, i =>
    match splitTok ts with
    | none => cls n g w l o i
    | some (a, r) =>
      if a = [6] then scan f r (d + 1) n g w l o i
      else if a = [7] then (if d = 0 then cls n g w l o i else scan f r (d - 1) n g w l o i)
      else if d ≠ 0 then scan f r d n g w l o i
      else if a = [33] then cls n g w l o i
      else match a with
        | [k] =>
          if isCmp k then scan f r d (n + 1) (if k = 52 then 1 else g) (if cmpNeg k = 1 then 1 else w) l o i
          else if k = 56 ∨ k = 58 then scan f r d n g w 1 o i
          else if k = 57 then scan f r d n g w 1 1 i
          else if k = 32 then scan f r d n g w l o 1
          else scan f r d n g w l o i
        | _ => scan f r d n g w l o i

/-- the class of the condition or parenthesis that `r` starts -/
def kOf (r : List UInt64) : Nat := scan (r.length + 1) r 0 0 0 0 0 0 0

/-- nothing to rewrite: every `if` condition is plain (class 1) and no token is new -/
def noRw : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => if a = [32] then decide (kOf r = 1) && noRw f r else !isNew a && noRw f r

/-- the closers of the finished elements on top (10: `else 0 )`, 11: `)`) and the stack below them -/
def popD : List Nat → List UInt64 × List Nat
  | c :: r => if c = 10 then ([34] ++ ZERO ++ [7] ++ (popD r).1, (popD r).2)
    else if c = 11 then ([7] ++ (popD r).1, (popD r).2) else ([], c :: r)
  | [] => ([], [])
/-- the closers `)` of the or-chain elements on top and the stack below them -/
def popO : List Nat → List UInt64 × List Nat
  | c :: r => if c = 12 then ([7] ++ (popO r).1, (popO r).2) else ([], c :: r)
  | [] => ([], [])

/-- the end of a condition at its `then` (cell 13) or of a parenthesised condition at its `)` (cell 15, above its
element 10/11, which then is finished) -/
def lvlEnd (a : List UInt64) : List Nat → Option (List UInt64 × List Nat)
  | l :: c :: r =>
    if l = 13 ∧ a = [33] then some (EQ1, c :: r)
    else if l = 15 ∧ a = [7] ∧ (c = 10 ∨ c = 11) then some (EQ1 ++ (if c = 11 then ZERO ++ [34] else []), c :: r)
    else none
  | _ => none

/-- the end of an and-chain at `||`, `)` or `then` (`a`); `cs` has its elements on top -/
def chainEnd (a : List UInt64) (cs : List Nat) : Option (List UInt64 × List Nat) :=
  if (popD cs).2.head? = some 12 then
    if a = [57] then some (ONE ++ (popD cs).1 ++ EQ1 ++ ONE ++ [34, 6, 32], 1 :: 12 :: (popD cs).2)
    else (lvlEnd a (popO (popD cs).2).2).map fun (w, cs') =>
      (ONE ++ (popD cs).1 ++ EQ1 ++ ONE ++ [34] ++ ZERO ++ (popO (popD cs).2).1 ++ w, cs')
  else if a = [57] then none
  else (lvlEnd a (popD cs).2).map fun (w, cs') => (ONE ++ (popD cs).1 ++ w, cs')

/-- **the condition rewrite**: `cs` the stack, innermost first.  0: outside a condition, or inside a parenthesised
operand; an element of a condition: 1/2 expected (2: negated), 3 the operand pair of a direct `>` expected, 4/5 in its
left operand (5: negated), 6 + 2p + s in its right operand (p: negated, s: xor-ed with M), 10/11 finished (its `then`
emitted; 11: negated, `0 else` emitted too); 12 an or-chain element; 13 the condition of an `if`; 14 the direct `>` of
an `if`; 15 a parenthesised condition. -/
def cgo : Nat → List UInt64 → List Nat → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], cs => if cs = [0] then some [] else none
  | _ + 1, _, [] => none
  | f + 1, ts, c :: rest => (splitTok ts).bind fun (a, r) =>
    if c = 0 then
      if a = [6] then (cgo f r (0 :: c :: rest)).map ([6] ++ ·)
      else if a = [7] then (if rest = [] then none else (cgo f r rest).map ([7] ++ ·))
      else if a = [32] then
        if kOf r = 1 then (cgo f r (c :: rest)).map ([32] ++ ·)
        else if kOf r = 2 then (cgo f r (3 :: 14 :: c :: rest)).map ([32] ++ ·)
        else if kOf r = 4 then (cgo f r (1 :: 12 :: 13 :: c :: rest)).map ([32, 6, 32] ++ ·)
        else (cgo f r (1 :: 13 :: c :: rest)).map ([32] ++ ·)
      else if isNew a then none
      else (cgo f r (c :: rest)).map (a ++ ·)
    else if c = 1 ∨ c = 2 then
      if a = [58] then cgo f r ((3 - c) :: rest)
      else if a = [6] then
        if kOf r = 0 then (cgo f r (0 :: (c + 3) :: rest)).map ([6, 32, 6, 6] ++ ·)
        else if kOf r = 4 then (cgo f r (1 :: 12 :: 15 :: (c + 9) :: rest)).map ([6, 32, 6, 32] ++ ·)
        else (cgo f r (1 :: 15 :: (c + 9) :: rest)).map ([6, 32] ++ ·)
      else if isOpnd a then (cgo f r ((c + 3) :: rest)).map ([6, 32, 6] ++ a ++ ·)
      else none
    else if c = 3 then
      if a = [6] then (cgo f r (0 :: 4 :: rest)).map ([6, 6] ++ ·)
      else if isOpnd a then (cgo f r (4 :: rest)).map ([6] ++ a ++ ·)
      else none
    else if c = 4 ∨ c = 5 then
      if a = [6] then (cgo f r (0 :: c :: rest)).map ([6] ++ ·)
      else if isOpnd a then (cgo f r (c :: rest)).map (a ++ ·)
      else match a with
        | [k] =>
          if isCmp k then
            (cgo f r ((6 + 2 * ((c - 4 + cmpNeg k) % 2) + cmpSw k) :: rest)).map
              ([7] ++ (if cmpSw k = 1 then XM else []) ++ [cmpCore k, 6] ++ ·)
          else none
        | _ => none
    else if 6 ≤ c ∧ c ≤ 9 then
      if a = [6] then (cgo f r (0 :: c :: rest)).map ([6] ++ ·)
      else if isOpnd a then (cgo f r (c :: rest)).map (a ++ ·)
      else if a = [56] ∨ a = [57] ∨ a = [7] ∨ a = [33] then
        if rest.head? = some 14 then
          (if a = [33] ∧ c < 8 then (cgo f r rest.tail).map ([7] ++ (if c = 7 then XM else []) ++ [33] ++ ·) else none)
        else
          (cgo f ts ((10 + (c - 6) / 2) :: rest)).map
            ([7] ++ (if (c - 6) % 2 = 1 then XM else []) ++ [33] ++ (if 8 ≤ c then ZERO ++ [34] else []) ++ ·)
      else none
    else if c = 10 ∨ c = 11 then
      if a = [56] then cgo f r (1 :: c :: rest)
      else if a = [57] ∨ a = [7] ∨ a = [33] then (chainEnd a (c :: rest)).bind fun (w, cs') => (cgo f r cs').map (w ++ ·)
      else none
    else none

/-- **the condition stage**: fewer than 2^24 words in and out; a text with nothing to rewrite is unchanged -/
def cmpDs (ts : List UInt64) : Option (List UInt64) :=
  if ts.length < 2 ^ 24 then
    if noRw (ts.length + 1) ts then some ts
    else (cgo (2 * ts.length + 2) ts [0]).bind fun o => if o.length < 2 ^ 24 then some o else none
  else none

/-- **the desugaring**: the scope frame (`frame`), the conditions (`cmpDs`), then no `let x := []` (`noNilLet`), fewer
than 2^24 words in and out; a text without `match` is unchanged; no redundant arm -/
def ds (ts : List UInt64) : Option (List UInt64) := (frame (ts.length + 1) ts 0 []).bind fun u => (cmpDs u).bind ds0

/-- **the token words a text means**: it lexes (`LexSpec.Lexes`) and the lexer's words desugar (`ds`) to `ts` -/
def LexesD (x : List UInt8) (ts : List UInt64) : Prop := ∃ t0, LexSpec.Lexes x t0 ∧ ds t0 = some ts

end DsSpec

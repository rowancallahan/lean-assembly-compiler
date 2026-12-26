/- Nano/Lexer/DsSpec: the SPECIFICATION of the match desugaring stage (`C.t10`;
Testing/notes/archive/SYNTAX_EXP.md §2), independent of its code.  `ds ts = some ts'`: the lexer's token words `ts` desugar to
the token words `ts'` that the parser reads.  A token is `5` + 8 value words, `14 (1 b)* 0` (an identifier) or one word.
`match E with | 3 => a | 7 => b | y => c` becomes `let μ := E; if μ == 3 then a else if μ == 7 then b else let y := μ; c`
where μ = `MU`, an identifier no Lean text can spell; `| _ => e` becomes `else e`; a FIRST arm `| (x, y) => e` becomes
`let (x, y) := μ; e`.  Matches are tracked per paren depth (`cs`, innermost first): 0 none, 1 open (no catch-all arm
yet), 2 closed.  A match ends at the `)` of its depth, the next `def` (depth 0 only) or the end of the text, and must be
closed by then; an arm after the catch-all arm is rejected; a match inside a scrutinee is rejected; two literal arms of
one match with the same value are rejected (`dupOk`; Lean: redundant alternative).
An or-pattern of literals `| 3 | 7 | 9 => a` (FE_MATCH.md) becomes `if (if μ == 3 then μ else if μ == 7 then μ else 9) == μ then a`:
the inner `if` is μ exactly when μ is one of the first literals, and the last literal otherwise, so the test holds iff μ
is one of them; each literal of an or-pattern counts for `dupOk`.
Two scrutinees (FE_MATCH.md): `match E , F with | 3 , 7 => a | 3 , _ => b | _ , 7 => c | _ , _ => d` becomes
`let μ := E; let μ' := F; if ((μ ^^^ 3) ||| (μ' ^^^ 7)) == 0 then a else if μ == 3 then b else if μ' == 7 then c else d`
(μ' = `MU2`); a pattern is a literal or `_`, the catch-all arm is `_ , _`.  While a scrutinee is read the cell of its
depth is 4 (one scrutinee so far) or 5 (two), and parentheses inside it open cells as elsewhere, so a `,` at cell 4 is
the separator; an open two-scrutinee match has cell 3; the arms of a match have as many patterns as it has scrutinees.
`dupOk` rejects an arm that an earlier arm of its match covers (`addArm2`). -/
import Nano.Main.Prelude
import Nano.Lexer.Lex2Spec
namespace DsSpec

/-- the identifier `$` (not a Lean name): the scrutinee's slot -/
def MU : List UInt64 := [14, 1, 36, 0]
/-- the identifiers `match`, `with`, `_` -/
def MATCH : List UInt64 := [14, 1, 109, 1, 97, 1, 116, 1, 99, 1, 104, 0]
def WITH : List UInt64 := [14, 1, 119, 1, 105, 1, 116, 1, 104, 0]
def WILD : List UInt64 := [14, 1, 95, 0]
/-- the identifier `$$` (not a Lean name): the second scrutinee's slot -/
def MU2 : List UInt64 := [14, 1, 36, 1, 36, 0]
/-- the numeral `0` -/
def ZERO : List UInt64 := [5, 0, 0, 0, 0, 0, 0, 0, 0]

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
  | or (ws : List (List UInt64))

/-- the literals of an or-pattern `l₁ | l₂ | … | lₖ =>` and the rest after its `=>` -/
def lits : Nat → List UInt64 → Option (List (List UInt64) × List UInt64)
  | 0, _ => none
  | f + 1, ts => (splitTok ts).bind fun (a, r) =>
    if a.head? = some 5 then
      match r with
      | 19 :: r' => some ([a], r')
      | 18 :: r' => (lits f r').map fun (ws, r2) => (a :: ws, r2)
      | _ => none
    else none

def pat (ts : List UInt64) : Option (Pat × List UInt64) :=
  (splitTok ts).bind fun (a, r) =>
    if a.head? = some 5 then
      (match r with | 19 :: r' => some (.lit a, r') | _ => (lits ts.length ts).map fun (ws, r2) => (.or ws, r2))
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

/-- the value `if μ == l₁ then μ else … if μ == lₖ₋₁ then μ else lₖ` of an or-pattern's literals: it is μ iff μ is one of them -/
def orCode : List (List UInt64) → List UInt64
  | [] => []
  | [w] => w
  | w :: w2 :: ws => [32] ++ MU ++ [23] ++ w ++ [33] ++ MU ++ [34] ++ orCode (w2 :: ws)

/-- the code of an arm (`first`: the first arm of its match) and whether it is the catch-all arm; a variable named
`match` or `with` is rejected (Lean keywords) -/
def armCode (first : Bool) : Pat → Option (List UInt64 × Bool)
  | .lit w => some ((if first then [] else [34]) ++ [32] ++ MU ++ [23] ++ w ++ [33], false)
  | .wild => some ((if first then [] else [34]), true)
  | .var y => if y = MATCH ∨ y = WITH then none else some ((if first then [] else [34]) ++ [2] ++ y ++ [9] ++ MU ++ [13], true)
  | .pair x y =>
    if first then
      if x = MATCH ∨ x = WITH ∨ y = MATCH ∨ y = WITH then none else some ([2, 6] ++ x ++ [15] ++ y ++ [7, 9] ++ MU ++ [13], true)
    else none
  | .or ws => some ((if first then [] else [34]) ++ [32, 6] ++ orCode ws ++ [7, 23] ++ MU ++ [33], false)

def cell (c : Bool) : Nat := if c then 2 else 1

/-- one pattern of a two-scrutinee arm, a literal (`some`) or `_` (`none`), and the rest -/
def pat1 (ts : List UInt64) : Option (Option (List UInt64) × List UInt64) :=
  (splitTok ts).bind fun (a, r) =>
    if a.head? = some 5 then some (some a, r) else if a = WILD then some (none, r) else none

/-- the patterns `p , q` of a two-scrutinee arm and the rest after its `=>` -/
def pat2 (ts : List UInt64) : Option (Option (List UInt64) × Option (List UInt64) × List UInt64) :=
  (pat1 ts).bind fun (p, r) =>
    match r with
    | 15 :: r1 => (pat1 r1).bind fun (q, r2) => (match r2 with | 19 :: r3 => some (p, q, r3) | _ => none)
    | _ => none

/-- the code of a two-scrutinee arm (`first`: the first arm of its match) and whether it is the catch-all arm -/
def armCode2 (first : Bool) : Option (List UInt64) → Option (List UInt64) → List UInt64 × Bool
  | some p, some q => ((if first then [] else [34]) ++ [32, 6, 6] ++ MU ++ [22] ++ p ++ [7, 27, 6] ++ MU2 ++ [22] ++ q ++
      [7, 7, 23] ++ ZERO ++ [33], false)
  | some p, none => ((if first then [] else [34]) ++ [32] ++ MU ++ [23] ++ p ++ [33], false)
  | none, some q => ((if first then [] else [34]) ++ [32] ++ MU2 ++ [23] ++ q ++ [33], false)
  | none, none => ((if first then [] else [34]), true)

def cell2 (c : Bool) : Nat := if c then 2 else 3

/-- the desugaring loop: `cs` the match cells per depth (innermost first), `sc` inside a scrutinee -/
def go : Nat → List UInt64 → List Nat → Bool → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], cs, sc => if !sc ∧ cs.length = 1 ∧ cs.head? ≠ some 1 ∧ cs.head? ≠ some 3 then some [] else none
  | f + 1, ts, cs, sc => (splitTok ts).bind fun (a, r) =>
    if sc then
      if a = WITH then
        match r with
        | 18 :: r1 =>
          if cs.head? = some 4 then
            (pat r1).bind fun (p, r2) => (armCode true p).bind fun (w, c) =>
              (go f r2 (cell c :: cs.tail) false).map fun o => [13] ++ w ++ o
          else if cs.head? = some 5 then
            (pat2 r1).bind fun (p, q, r2) =>
              (go f r2 (cell2 (armCode2 true p q).2 :: cs.tail) false).map fun o => [13] ++ (armCode2 true p q).1 ++ o
          else none
        | _ => none
      else if a = MATCH ∨ a = [18] ∨ a = [19] then none
      else if a = [15] then
        if cs.head? = some 4 then (go f r (5 :: cs.tail) true).map ([13, 2] ++ MU2 ++ [9] ++ ·)
        else if cs.head? = some 5 then none
        else (go f r cs true).map (15 :: ·)
      else if a = [6] then (go f r (0 :: cs) true).map (6 :: ·)
      else if a = [7] then
        if cs.head? = some 0 ∧ 1 < cs.length then (go f r cs.tail true).map (7 :: ·) else none
      else (go f r cs true).map (a ++ ·)
    else if a = MATCH then
      if cs.head? = some 1 ∨ cs.head? = some 3 then none else (go f r (4 :: cs.tail) true).map ([2] ++ MU ++ [9] ++ ·)
    else if a = WITH then none
    else if a = [18] then
      if cs.head? = some 1 then
        (pat r).bind fun (p, r2) => (armCode false p).bind fun (w, c) =>
          (go f r2 (cell c :: cs.tail) false).map (w ++ ·)
      else if cs.head? = some 3 then
        (pat2 r).bind fun (p, q, r2) =>
          (go f r2 (cell2 (armCode2 false p q).2 :: cs.tail) false).map ((armCode2 false p q).1 ++ ·)
      else if cs.head? = some 2 then none
      else (go f r cs false).map (18 :: ·)
    else if a = [6] then (go f r (0 :: cs) false).map (6 :: ·)
    else if a = [7] then
      if cs.head? = some 1 ∨ cs.head? = some 3 ∨ cs.length ≤ 1 then none else (go f r cs.tail false).map (7 :: ·)
    else if a = [1] then
      if cs.length = 1 ∧ cs.head? ≠ some 1 ∧ cs.head? ≠ some 3 then (go f r [0] false).map (1 :: ·) else none
    else (go f r cs false).map (a ++ ·)

/-- an arm of a two-scrutinee match: a `,` follows its first token -/
def isTwo (ts : List UInt64) : Bool :=
  match splitTok ts with
  | some (_, 15 :: _) => true
  | _ => false

/-- the key of a two-literal arm `p , q` of match `k`: its own number per value of `p` (the low four bytes of `p`;
above every match number, which is below 2^24), under which `q` is recorded -/
def key2 (k : Nat) (p : List UInt64) : Nat :=
  (UInt64.ofNat k + 2 + 16777216 * (p.getD 1 0 + 256 * p.getD 2 0 + 65536 * p.getD 3 0 + 16777216 * p.getD 4 0 + 1)).toNat

/-- a two-scrutinee arm `p , q` of match `k` joins `seen`: `none` if an earlier arm of the match covers it (the same
first literal with `_`, `_` with the same second literal, or the same two literals); else the new `seen` and whether the
arm is the catch-all arm.  First literals are recorded under `k`, second ones under `k + 1`, pairs under `key2` -/
def addArm2 (k : Nat) (seen : List (Nat × List UInt64)) :
    Option (List UInt64) → Option (List UInt64) → Option (List (Nat × List UInt64) × Bool)
  | some p, none => if seen.contains (k, p) then none else some ((k, p) :: seen, false)
  | none, some q =>
    if seen.contains ((UInt64.ofNat k + 1).toNat, q) then none else some (((UInt64.ofNat k + 1).toNat, q) :: seen, false)
  | some p, some q =>
    if seen.contains (k, p) then none else if seen.contains ((UInt64.ofNat k + 1).toNat, q) then none
    else if seen.contains (key2 k p, q) then none else some ((key2 k p, q) :: seen, false)
  | none, none => some (seen, true)

/-- the literals `ws` of an or-pattern of match `k` join `seen`; `none`: one of them is already there -/
def addLits (k : Nat) : List (List UInt64) → List (Nat × List UInt64) → Option (List (Nat × List UInt64))
  | [], seen => some seen
  | w :: ws, seen => if seen.contains (k, w) then none else addLits k ws ((k, w) :: seen)

/-- **no redundant arm**: two literal arms of one match never have the same value (Lean rejects a redundant
alternative; a literal word is its value mod 2^64); for a two-scrutinee match, `addArm2`.  Matches and arms are found as `go` finds them.  Each match gets a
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
          | 18 :: r1 => if isTwo r1 then (match pat2 r1 with
            | some (p, q, r2) => (match addArm2 (m + 1) seen p q with
              | some (seen', c) => dupOk f r2 ((if c then 0 else m + 1) :: ids.tail) seen' (m + 3) false
              | none => false)
            | none => true)
            else match pat r1 with
            | some (.lit w, r2) => dupOk f r2 ((m + 1) :: ids.tail) ((m + 1, w) :: seen) (m + 1) false
            | some (.or ws, r2) => (match addLits (m + 1) ws seen with
              | some seen' => dupOk f r2 ((m + 1) :: ids.tail) seen' (m + 1) false
              | none => false)
            | some (_, r2) => dupOk f r2 (0 :: ids.tail) seen (m + 1) false
            | none => true
          | _ => true
        else dupOk f r ids seen m true
      else if a = MATCH then dupOk f r ids seen m true
      else if a = [18] then
        match ids.head? with
        | some k =>
          if k = 0 then dupOk f r ids seen m false
          else if isTwo r then (match pat2 r with
            | some (p, q, r2) => (match addArm2 k seen p q with
              | some (seen', c) => dupOk f r2 (if c then 0 :: ids.tail else ids) seen' m false
              | none => false)
            | none => true)
          else match pat r with
            | some (.lit w, r2) => if seen.contains (k, w) then false else dupOk f r2 ids ((k, w) :: seen) m false
            | some (.or ws, r2) => (match addLits k ws seen with
              | some seen' => dupOk f r2 ids seen' m false
              | none => false)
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

/-- **the desugaring**: the scope frame (`frame`), then no `let x := []` (`noNilLet`), fewer than 2^24 words in and
out; a text without `match` is unchanged; no redundant arm -/
def ds (ts : List UInt64) : Option (List UInt64) := (frame (ts.length + 1) ts 0 []).bind ds0

/-- **the token words a text means**: it lexes (`LexSpec.Lexes`) and the lexer's words desugar (`ds`) to `ts` -/
def LexesD (x : List UInt8) (ts : List UInt64) : Prop := ∃ t0, LexSpec.Lexes x t0 ∧ ds t0 = some ts

end DsSpec

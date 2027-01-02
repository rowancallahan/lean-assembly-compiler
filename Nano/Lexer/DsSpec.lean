/- Nano/Lexer/DsSpec: the SPECIFICATION of the match desugaring stage (`C.t10`;
Testing/notes/archive/SYNTAX_EXP.md §2), independent of its code.  `ds ts = some ts'`: the lexer's token words `ts` desugar to
the token words `ts'` that the parser reads.  A token is `5` + 8 value words, `14 (1 b)* 0` (an identifier) or one word.
`match E with | 3 => a | 7 => b | y => c` becomes `let μ := E; if 3 == μ then a else if 7 == μ then b else let y := μ; c`
(the literal stands LEFT in a test, so that NumSpec can tell a desugared `match` from a hand-written `if v == 3`)
where μ = `MU`, an identifier no Lean text can spell; `| _ => e` becomes `else e`; a FIRST arm `| (x, y) => e` becomes
`let (x, y) := μ; e`.  Matches are tracked per paren depth (`cs`, innermost first): 0 none, 1 open (no catch-all arm
yet), 2 closed.  A match ends at the `)` of its depth, the next `def` (depth 0 only) or the end of the text, and must be
closed by then; an arm after the catch-all arm is rejected; a match inside a scrutinee is rejected; two literal arms of
one match with the same value are rejected (`dupOk`; Lean: redundant alternative).
An or-pattern of literals `| 3 | 7 | 9 => a` (FE_MATCH.md) becomes `if (if 3 == μ then μ else if 7 == μ then μ else 9) == μ then a`:
the inner `if` is μ exactly when μ is one of the first literals, and the last literal otherwise, so the test holds iff μ
is one of them; each literal of an or-pattern counts for `dupOk`.
Two scrutinees (FE_MATCH.md): `match E , F with | 3 , 7 => a | 3 , _ => b | _ , 7 => c | _ , _ => d` becomes
`let μ := E; let μ' := F; if (if 3 == μ then (if 7 == μ' then 1 else 0) else 0) == 1 then a else if 3 == μ then b else
if 7 == μ' then c else d` (μ' = `MU2`; the two tests stay two comparisons, never one operator tree: Lean types each
scrutinee on its own, so in `match 5 - 7 , b with` the first one is a Nat); a pattern is a literal or `_`, the catch-all arm is `_ , _`.  While a scrutinee is read the cell of its
depth is 4 (one scrutinee so far) or 5 (two), and parentheses inside it open cells as elsewhere, so a `,` at cell 4 is
the separator; an open two-scrutinee match has cell 3; the arms of a match have as many patterns as it has scrutinees.
`dupOk` rejects an arm that an earlier arm of its match covers (`addArm2`).
STAGE ORDER (`ds`, one fixed order; each stage's proof assumes only what the earlier stages guarantee):
0. `PropSpec.props`: the spellings `=` `≠` `≤` `≥` `∧` `∨` `¬` become `==` `!=` `<=` `>=` `&&` `||` `!`;
1. `frame`: the scope markers (sections, namespaces) are checked and removed;
   `SmlSpec.sml`: the small forms (`@&`, parameters before the `:` of a fuel loop, `let (a, b, c) :=`, `let c := a < b`, `min` of values in parentheses, tuple types with
   enums, structures, `Bool` or `Option`) become forms that the later stages read;
2. `DotSpec.dots`: dotted names become one token, the brackets of structure values become parentheses; then
   `OpSpec.ops`: the operator forms (`~~~`, prefix `-`, `UInt64.add a b`, `max`, `min`) become binary operators and `if`s;
3. `FunSpec.fnDs`: defs written with `fun` or equations get named parameters (Nano/Lexer/FunSpec.lean), and the names in
   patterns are checked;
   `ctrDs` (`CtrSpec.go`, Nano/Lexer/CtrSpec.lean): a def that is a `match` on its own `Nat` parameter becomes a fuel loop;
4. `PipeSpec.pipe`: `<|`, `$`, `|>` become parentheses;
5. `cmpDs`: the conditions `>` `>=` `<=` `!=` `&&` `||` `!` `( )` of an `if` become `<` / `==` tests;
   `ds0`: the match desugaring, or-patterns and two scrutinees included (4 and 5: `dsQ`; 1 to 5: `dsM`);
6. `dsS`: the clause order of fuel loops (a step clause first is exchanged with the clause after it);
7. `dsW`: the wildcards of fuel clauses become fresh binders (with 1 to 6: `dsF`);
8. `holes`: every other `_` where Lean reads a binder becomes the name `#`; any other `_` is rejected;
9. `NameSpec.keep`: no def is named like a root name of Lean;
10. `TypSpec.tyDs`: the structures become nested pairs. -/
import Nano.Lexer.SmlSpec
import Nano.Lexer.StrSpec
import Nano.Main.Prelude
import Nano.Lexer.Lex2Spec
import Nano.Lexer.NlSpec
import Nano.Lexer.PipeSpec
import Nano.Lexer.OpSpec
import Nano.Lexer.DotSpec
import Nano.Lexer.PropSpec
import Nano.Lexer.ValSpec
import Nano.Lexer.FunSpec
import Nano.Lexer.CtrSpec
import Nano.Lexer.LstSpec
import Nano.Lexer.BldSpec
import Nano.Lexer.NameSpec
import Nano.Lexer.TypSpec
import Nano.Lexer.AscSpec
import Nano.Lexer.PrjSpec
import Nano.Lexer.BytSpec
namespace DsSpec

/-- the identifier `$` (not a Lean name): the scrutinee's slot -/
def MU : List UInt64 := [14, 1, 36, 0]
/-- the identifier `$$` (not a Lean name): the second scrutinee's slot -/
def MU2 : List UInt64 := [14, 1, 36, 1, 36, 0]
/-- the numerals `0` and `1` -/
def ZERO : List UInt64 := [5, 0, 0, 0, 0, 0, 0, 0, 0]
def ONE : List UInt64 := [5, 1, 0, 0, 0, 0, 0, 0, 0]

/-- an arm's pattern and the rest after its `=>` -/
inductive Pat | lit (w : List UInt64) | wild | var (y : List UInt64) | pair (x y : List UInt64)
  | or (ws : List (List UInt64))
  | ctr (ws : List UInt64)
  | con (c : List UInt64) (ns : List (List UInt64))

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

/-- an identifier with a dot: `.red`, `C.red` -/
def hasDot : List UInt64 → Bool
  | 1 :: b :: r => b == 46 || hasDot r
  | _ => false

/-- the constructors `C.red | .green | … =>` of a pattern, as words, and the rest after its `=>` -/
def ctrs : Nat → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _ => none
  | f + 1, ts => (splitTok ts).bind fun (a, r) =>
    if a.head? = some 14 ∧ hasDot a.tail = true then
      match r with
      | 19 :: r' => some (a, r')
      | 18 :: r' => (ctrs f r').map fun (ws, r2) => (a ++ [18] ++ ws, r2)
      | _ => none
    else none

/-- the names `a b … =>` after a constructor, none with a dot, and the rest after its `=>` -/
def cnames : Nat → List UInt64 → Option (List (List UInt64) × List UInt64)
  | 0, _ => none
  | f + 1, ts => (splitTok ts).bind fun (a, r) =>
    if a = [19] then some ([], r)
    else if a.head? = some 14 ∧ hasDot a.tail = false then (cnames f r).map fun (l, r') => (a :: l, r') else none

/-- the characters after the last dot of a name, as a name -/
def lastP : List UInt64 → List UInt64
  | 1 :: b :: r => if hasDot (1 :: b :: r) then lastP r else 14 :: 1 :: b :: r
  | r => 14 :: r

/-- `let x := $.c@k ;` for each name from field `k` on; a `_` binds nothing -/
def clets (c : List UInt64) : Nat → List (List UInt64) → List UInt64
  | _, [] => []
  | k, x :: r => (if x = WILD then [] else [2] ++ x ++ [9] ++ MU.dropLast ++ [1, 46] ++ (DotSpec.fldN c k).tail ++ [13]) ++ clets c (k + 1) r

def pat (ts : List UInt64) : Option (Pat × List UInt64) :=
  (splitTok ts).bind fun (a, r) =>
    if a.head? = some 5 then
      (match r with | 19 :: r' => some (.lit a, r') | _ => (lits ts.length ts).map fun (ws, r2) => (.or ws, r2))
    else if a = WILD then (match r with | 19 :: r' => some (.wild, r') | _ => none)
    else if a.head? = some 14 then
      if hasDot a.tail = true then
        (match splitTok r with
        | some (b, _) => if b.head? = some 14 then (cnames ts.length r).map fun (ns, r2) => (.con a ns, r2) else (ctrs ts.length ts).map fun (ws, r2) => (.ctr ws, r2)
        | none => none)
      else (match r with | 19 :: r' => some (.var a, r') | _ => none)
    else if a = [6] then
      (splitTok r).bind fun (x, r1) =>
        if x.head? = some 14 then
          match r1 with
          | 15 :: r2 => (splitTok r2).bind fun (y, r3) =>
              if y.head? = some 14 then (match r3 with | 7 :: 19 :: r4 => some (.pair x y, r4) | _ => none) else none
          | _ => none
        else none
    else none

/-- the value `if l₁ == μ then μ else … if lₖ₋₁ == μ then μ else lₖ` of an or-pattern's literals: it is μ iff μ is one of them -/
def orCode : List (List UInt64) → List UInt64
  | [] => []
  | [w] => w
  | w :: w2 :: ws => [32] ++ w ++ [23] ++ MU ++ [33] ++ MU ++ [34] ++ orCode (w2 :: ws)

/-- the code of an arm (`first`: the first arm of its match) and whether it is the catch-all arm; a variable named
`match` or `with` is rejected (Lean keywords) -/
def armCode (first : Bool) : Pat → Option (List UInt64 × Bool)
  | .ctr _ => none
  | .con _ _ => none
  | .lit w => some ((if first then [] else [34]) ++ [32] ++ w ++ [23] ++ MU ++ [33], false)
  | .wild => some ((if first then [] else [34]), true)
  | .var y => if y = MATCH ∨ y = WITH then none else some ((if first then [] else [34]) ++ [2] ++ y ++ [9] ++ MU ++ [13], true)
  | .pair x y =>
    if first then
      if x = MATCH ∨ x = WITH ∨ y = MATCH ∨ y = WITH then none else some ([2, 6] ++ x ++ [15] ++ y ++ [7, 9] ++ MU ++ [13], true)
    else none
  | .or ws => some ((if first then [] else [34]) ++ [32, 6] ++ orCode ws ++ [7, 23] ++ MU ++ [33], false)

def cell (c : Bool) : Nat := if c then 2 else 1

/-- the same in a match on an enum (cell 6: no catch-all arm yet; it needs none if every constructor has its arm, which
`TypSpec.tyDs` checks).  109: the constructors of its first arm follow, up to the `then`; 110: those of a later arm, or an `else`.
A constructor with the names `a b` of its fields is followed by one word 8 per name (`TypSpec.arm` counts them), and `let a := $.c@1 ; let b := $.c@2 ;` comes after the `then` -/
def armE (first : Bool) : Pat → Option (List UInt64 × Nat)
  | .ctr ws => some ((if first then [109] else [110]) ++ ws ++ [33], 6)
  | .con c ns => if 9 < ns.length then none else some ((if first then [109] else [110]) ++ c ++ List.replicate ns.length 8 ++ [33] ++ clets (lastP c.tail) 1 ns, 6)
  | .wild => some (if first then [] else [110, 34], 2)
  | .var y => if y = MATCH ∨ y = WITH then none else some ((if first then [] else [110, 34]) ++ [2] ++ y ++ [9] ++ MU ++ [13], 2)
  | _ => none
/-- the first arm of a match, and its cell -/
def arm1 (p : Pat) : Option (List UInt64 × Nat) := match p with
  | .ctr _ => armE true p
  | .con _ _ => armE true p
  | _ => (armCode true p).map fun (w, c) => (w, cell c)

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
  | some p, some q => ((if first then [] else [34]) ++ [32, 6, 32] ++ p ++ [23] ++ MU ++ [33, 6, 32] ++ q ++ [23] ++ MU2 ++
      [33] ++ ONE ++ [34] ++ ZERO ++ [7, 34] ++ ZERO ++ [7, 23] ++ ONE ++ [33], false)
  | some p, none => ((if first then [] else [34]) ++ [32] ++ p ++ [23] ++ MU ++ [33], false)
  | none, some q => ((if first then [] else [34]) ++ [32] ++ q ++ [23] ++ MU2 ++ [33], false)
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
            (pat r1).bind fun (p, r2) => (arm1 p).bind fun (w, c) =>
              (go f r2 (c :: cs.tail) false).map fun o => [13] ++ w ++ o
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
      else if cs.head? = some 6 then
        (pat r).bind fun (p, r2) => (armE false p).bind fun (w, c) => (go f r2 (c :: cs.tail) false).map (w ++ ·)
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

/-- every token is well formed and none is `match` or `with` (Lean keywords) -/
def noMatch : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => a != MATCH && a != WITH && noMatch f r

/-- what may follow a `section` or `end` line that stands after the first definition: the end of the tokens, `def`
(tag 1), or another scope marker (48-51).  So such a line stands where Lean reads a command, between two complete
definitions: the parser must read the tokens before it as complete definitions (a `def` or the end follows them) -/
def bnd (r : List UInt64) : Bool :=
  match r with
  | [] => true
  | k :: _ => k == 1 || (decide (47 < k) && decide (k < 52))

/-- **the scope frame** (archive/SYNTAX_EXP.md, frame rule; Testing/notes/FE_TRIVIA.md): the lexer's scope markers
(`LexSpec.scopeTok`).  A `namespace` may only open before every other token (`ph = 0`) and close after every other
token (then `ph = 2`: only closing markers follow).  An unnamed `section` may also open, and its `end` close it, between
two definitions (`ph = 1`: after the first other token), where a command starts (`bnd`).  Each `end` names the innermost
open scope (`st`, innermost first; `[]`: an unnamed section); scopes may stay open at the end, as in Lean.
The other tokens, in order.  So all definitions are in the same namespace (a section does not change names), and nano's
flat names mean what Lean's do. -/
def frame : Nat → List UInt64 → Nat → List (List UInt64) → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => some []
  | f + 1, k :: r, ph, st =>
    if k = 48 then
      (if ph = 0 then (match splitTok r with | some (n, r') => frame f r' 0 (n :: st) | none => none) else none)
    else if k = 50 then
      (if ph = 0 then frame f r 0 ([] :: st) else if ph = 1 ∧ bnd r = true then frame f r 1 ([] :: st) else none)
    else if k = 49 then
      (match splitTok r with | some (n, r') => if st.head? = some n then frame f r' 2 st.tail else none | none => none)
    else if k = 51 then
      (if st.head? = some [] then
        (if ph = 1 then (if bnd r = true then frame f r 1 st.tail else none) else frame f r 2 st.tail) else none)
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
    else (go (ts.length + 1) ts [0] false).bind fun o =>
      if o.length < 2 ^ 24 ∧ noMatch (o.length + 1) o = true then some o else none
  else none

/-! ## Conditions (Testing/notes/FEAT_COMPARE.md): `>` `>=` `<=` `!=` `&&` `||` `!` and `( c )` in an `if` condition

Lean reads `a > b` as `b < a`, `a >= b` as `¬ (a < b)`, `a <= b` as `¬ (b < a)`, `a != b` as `!(a == b)`; `!`, `&&`, `||`
are `Bool`'s `not`, `and`, `or` (left to right, `and`/`or` stop early), and `if c then` on a `Bool` is
`if c = true then` (checked on 4.35.0-rc3: `#print` shows `if (decide (a > b) && decide (c < d)) = true then`).  The
parser only knows `if A < B`, `if A > B` and `if A == B`, so `cmpDs` rewrites each condition into those, keeping every operand in
source order (A before B, as Lean elaborates them; nano evaluates A first):
* an operand pair `A op B` becomes `( A ) op' ( B )`; op' is `<`, `>` or `==`;
* an and-chain `E1 && … && En` becomes `( if E1 then ( if E2 then … 1 … else 0 ) else 0 )`: a value 1 or 0; a negated
  element (`>=`, `<=`, `!=`, or under `!`) is `( if E then 0 else … )` instead;
* an or-chain `A1 || … || Am` becomes `( if A1 == 1 then 1 else ( if A2 == 1 then 1 else … 0 ) )`;
* a parenthesised condition `( c )` is an element `( if V == 1 then … )` with `V` its value;
* the condition `if c then` becomes `if V == 1 then`.  A short form: one `<`, `>` or `==` and nothing else at the
  condition's depth (a PLAIN condition) is unchanged.
The new tokens (61-66) are accepted nowhere else.  A text whose conditions are all plain and which has no new token is
unchanged (`noRw`). -/

/-- `== 1 then` -/
def EQ1 : List UInt64 := [23, 5, 1, 0, 0, 0, 0, 0, 0, 0, 33]

/-- its test: `==` for `==` and `!=`, `>` for `>` and `<=`, else `<` -/
def cmpCore (k : UInt64) : UInt64 := if k == 23 || k == 63 then 23 else if k == 60 || k == 62 then 60 else 20
/-- negated: `>=` `<=` `!=` -/
def cmpNeg (k : UInt64) : Nat := if 61 ≤ k && k ≤ 63 then 1 else 0
/-- a token of this stage: `>=` `<=` `!=` `&&` `||` `!` (61-66) -/
def isNew : List UInt64 → Bool
  | k :: _ => 61 ≤ k && k ≤ 66
  | [] => false

/-- the class of a condition from its counts: `n` comparisons, flags (0/1) `w` a `>=` `<=` `!=`, `l` a `&&`
`||` `!`, `o` a `||`, `i` an `if`.  0: none (a parenthesised operand), 1: one `<`, `>` or `==` alone,
3: other, 4: with `||`; an `if` makes it 0 -/
def cls (n w l o i : Nat) : Nat :=
  if i = 1 then 0 else if o = 1 then 4 else if l = 1 ∨ 2 ≤ n then 3
  else if n = 1 then (if w = 1 then 3 else 1) else 0

/-- `cls` of the tokens at depth 0 (`d`) from here to the `then` or `)` of depth 0 (or the end) -/
def scan : Nat → List UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, _ => 0
  | f + 1, ts, d, n, w, l, o, i =>
    match splitTok ts with
    | none => cls n w l o i
    | some (a, r) =>
      if a = [6] then scan f r (d + 1) n w l o i
      else if a = [7] then (if d = 0 then cls n w l o i else scan f r (d - 1) n w l o i)
      else if d ≠ 0 then scan f r d n w l o i
      else if a = [33] then cls n w l o i
      else match a with
        | [k] =>
          if isCmp k then scan f r d (n + 1) (if cmpNeg k = 1 then 1 else w) l o i
          else if k = 64 ∨ k = 66 then scan f r d n w 1 o i
          else if k = 65 then scan f r d n w 1 1 i
          else if k = 32 then scan f r d n w l o 1
          else scan f r d n w l o i
        | _ => scan f r d n w l o i

/-- the class of the condition or parenthesis that `r` starts -/
def kOf (r : List UInt64) : Nat := scan (r.length + 1) r 0 0 0 0 0 0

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
    if a = [65] then some (ONE ++ (popD cs).1 ++ EQ1 ++ ONE ++ [34, 6, 32], 1 :: 12 :: (popD cs).2)
    else (lvlEnd a (popO (popD cs).2).2).map fun (w, cs') =>
      (ONE ++ (popD cs).1 ++ EQ1 ++ ONE ++ [34] ++ ZERO ++ (popO (popD cs).2).1 ++ w, cs')
  else if a = [65] then none
  else (lvlEnd a (popD cs).2).map fun (w, cs') => (ONE ++ (popD cs).1 ++ w, cs')

/-- **the condition rewrite**: `cs` the stack, innermost first.  0: outside a condition, or inside a parenthesised
operand; an element of a condition: 1/2 expected (2: negated), 4/5 in its left operand (5: negated),
6 in its right operand (8: negated), 10/11 finished (its `then` emitted; 11: negated, `0 else` emitted too); 12 an or-chain element; 13 the condition of
an `if`; 15 a parenthesised condition; 16 the condition `p` of `if p then`.
A condition without a comparison is a `Bool`: `p` becomes `p` 114, the test `p == true`, and `TypSpec.oper` checks its type (word 114). -/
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
        else if kOf r = 4 then (cgo f r (1 :: 12 :: 13 :: c :: rest)).map ([32, 6, 32] ++ ·)
        else if kOf r = 0 ∧ r.head? ≠ some 6 then (cgo f r (16 :: c :: rest)).map ([32] ++ ·)
        else (cgo f r (1 :: 13 :: c :: rest)).map ([32] ++ ·)
      else if isNew a then none
      else (cgo f r (c :: rest)).map (a ++ ·)
    else if c = 1 ∨ c = 2 then
      if a = [66] then cgo f r ((3 - c) :: rest)
      else if a = [6] then
        if kOf r = 0 then (cgo f r (0 :: (c + 3) :: rest)).map ([6, 32, 6, 6] ++ ·)
        else if kOf r = 4 then (cgo f r (1 :: 12 :: 15 :: (c + 9) :: rest)).map ([6, 32, 6, 32] ++ ·)
        else (cgo f r (1 :: 15 :: (c + 9) :: rest)).map ([6, 32] ++ ·)
      else if isOpnd a then (cgo f r ((c + 3) :: rest)).map ([6, 32, 6] ++ a ++ ·)
      else none
    else if c = 4 ∨ c = 5 then
      if a = [6] then (cgo f r (0 :: c :: rest)).map ([6] ++ ·)
      else if isOpnd a then (cgo f r (c :: rest)).map (a ++ ·)
      else match a with
        | [k] =>
          if isCmp k then
            (cgo f r ((6 + 2 * ((c - 4 + cmpNeg k) % 2)) :: rest)).map ([7, cmpCore k, 6] ++ ·)
          else if k = 64 ∨ k = 65 ∨ k = 7 ∨ k = 33 then (cgo f ts ((6 + c) :: rest)).map ([7, 114, 33] ++ (if c = 5 then ZERO ++ [34] else []) ++ ·)
          else none
        | _ => none
    else if 6 ≤ c ∧ c ≤ 9 then
      if a = [6] then (cgo f r (0 :: c :: rest)).map ([6] ++ ·)
      else if isOpnd a then (cgo f r (c :: rest)).map (a ++ ·)
      else if a = [64] ∨ a = [65] ∨ a = [7] ∨ a = [33] then
        (cgo f ts ((10 + (c - 6) / 2) :: rest)).map ([7, 33] ++ (if 8 ≤ c then ZERO ++ [34] else []) ++ ·)
      else none
    else if c = 10 ∨ c = 11 then
      if a = [64] then cgo f r (1 :: c :: rest)
      else if a = [65] ∨ a = [7] ∨ a = [33] then (chainEnd a (c :: rest)).bind fun (w, cs') => (cgo f r cs').map (w ++ ·)
      else none
    else if c = 16 then
      if a = [6] then (cgo f r (0 :: c :: rest)).map ([6] ++ ·)
      else if isOpnd a then (cgo f r (c :: rest)).map (a ++ ·)
      else if a = [33] then (cgo f r rest).map ([114, 33] ++ ·)
      else none
    else none

/-- **the condition stage**: fewer than 2^24 words in and out; a text with nothing to rewrite is unchanged -/
def cmpDs (ts : List UInt64) : Option (List UInt64) :=
  if ts.length < 2 ^ 24 then
    if noRw (ts.length + 1) ts then some ts
    else (cgo (2 * ts.length + 2) ts [0]).bind fun o => if o.length < 2 ^ 24 then some o else none
  else none

/-- the pipeline sugar `<|`, `$`, `|>` (`PipeSpec.pipe`), the comparisons that are values (`ValSpec.vals`), the conditions (`cmpDs`), then the match desugaring (`ds0`: no
`let x := []` (`noNilLet`), fewer than 2^24 words in and out; a text without `match` is unchanged; no redundant arm) -/
def dsQ (ts : List UInt64) : Option (List UInt64) := (PipeSpec.pipe ts).bind fun b => (ValSpec.vals b).bind fun b => (cmpDs b).bind ds0

/-- **the counter stage** (`CtrSpec.go`): `def f (n : Nat) … := match n with | 0 => … | k + 1 => …` becomes a fuel loop.  A text without `match` is
unchanged; fewer than 2^24 words out -/
def ctrDs (ts : List UInt64) : Option (List UInt64) :=
  if noMatch (ts.length + 1) ts then some ts
  else (CtrSpec.go ts (ts.length + 1) ts).bind fun o => if o.length < 2 ^ 24 then some o else none

/-- the scope frame (`frame`), dotted names and brackets (`DotSpec.dots`), the operator forms (`OpSpec.ops`), the definition forms (`FunSpec.fnDs`: `fun` bodies and equations), the counter stage (`ctrDs`), then `dsQ` -/
def dsM (ts : List UInt64) : Option (List UInt64) :=
  (frame (ts.length + 1) ts 0 []).bind fun a => (SmlSpec.sml a).bind fun a => (DotSpec.dots a).bind fun d => (PrjSpec.prj d).bind fun d => (OpSpec.ops d).bind fun p => (LstSpec.lst p).bind fun p => (BldSpec.elms p).bind fun p => (BldSpec.bld p).bind fun p => (FunSpec.fnDs p).bind fun q => (ctrDs q).bind dsQ

/-- the pattern of a clause (the words before its `=>`) holds a `+`: it is a step clause -/
def plusP : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => a == [10] || (a != [19] && plusP f r) | none => false

/-- no fuel loop has its step clause first.  `a`: an `→` was read and no `|` since, so the next `|` starts the first
clause of a loop (only the type of a fuel loop has an `→`) -/
def noSwap : Nat → List UInt64 → Bool → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | f + 1, ts, a => match splitTok ts with
    | none => false
    | some (x, r) =>
      if x = [18] then !(a && plusP f r) && noSwap f r false
      else noSwap f r (a || x == [17])

/-- the tokens before the next `|` or `def` (or the end), and the rest -/
def seg : Nat → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | f + 1, ts => (splitTok ts).bind fun (x, r) =>
    if x = [18] ∨ x = [1] then some ([], ts) else (seg f r).map fun (s, r') => (x ++ s, r')

/-- **clause order of a fuel loop** (FE_FUEL.md): `| n + 1, … => S | 0, … => Z` means `| 0, … => Z | n + 1, … => S`
(the two patterns are disjoint, so Lean's first-match rule gives both orders the same meaning).  After the match
desugaring a `|` only starts a clause of a fuel loop.  A first clause (`a`) that starts with a name is exchanged with
the clause after it (up to the next `|` or `def`); it must have one. -/
def swap : Nat → List UInt64 → Bool → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, ts, a => (splitTok ts).bind fun (x, r) =>
    if x = [18] then
      if a = true ∧ plusP f r = true then
        (seg f r).bind fun (s1, r1) =>
          match r1 with
          | 18 :: r2 => (seg f r2).bind fun (s2, r3) => (swap f r3 false).map fun o => 18 :: s2 ++ 18 :: s1 ++ o
          | _ => none
      else (swap f r false).map (18 :: ·)
    else (swap f r (a || x == [17])).map (x ++ ·)

/-- the clause-order step: a text with no step clause first is unchanged -/
def dsS (ts : List UInt64) : Option (List UInt64) :=
  if noSwap (ts.length + 1) ts false then some ts else swap (ts.length + 1) ts false

/-- the rest of the identifier of `j` dollar signs after its `14` -/
def dollars : Nat → List UInt64
  | 0 => [0]
  | j + 1 => 1 :: 36 :: dollars j

/-- the identifier of `j + 2` dollar signs (not a Lean name, and not `MU`): the binder that stands for the `j`-th
wildcard of a fuel clause -/
def wname (j : Nat) : List UInt64 := 14 :: dollars (j + 2)

/-- every token is well formed and none is `_` -/
def noWild : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => a != WILD && noWild f r

/-- **wildcards of a fuel clause** (FE_FUEL.md): `| 0, _, _, a => e` means `| 0, w0, w1, a => e` with fresh binders
`w0`, `w1` that `e` cannot name.  After the match desugaring a `|` only starts a clause of a fuel loop and a `=>` only
ends its patterns (the parser accepts them nowhere else).  `p`: inside a clause's patterns; `j`: the wildcards read
there.  A `_` outside the patterns stays. -/
def wild : Nat → List UInt64 → Bool → Nat → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => some []
  | f + 1, ts, p, j => (splitTok ts).bind fun (a, r) =>
    if a = [18] then (wild f r true 0).map (18 :: ·)
    else if a = [19] then (wild f r false 0).map (19 :: ·)
    else if p = true ∧ a = WILD then (wild f r true (j + 1)).map (wname j ++ ·)
    else (wild f r p j).map (a ++ ·)

/-- the wildcard step: a text without `_` is unchanged; fewer than 2^24 words out -/
def dsW (ts : List UInt64) : Option (List UInt64) :=
  if noWild (ts.length + 1) ts then some ts
  else (wild (ts.length + 1) ts false 0).bind fun o => if o.length < 2 ^ 24 then some o else none

/-- the identifier `#` (not a Lean name, and not `MU`): the binder that stands for `_` -/
def HOLE : List UInt64 := [14, 1, 35, 0]

/-- where the token after `a` stands: 1 where Lean reads a binder (from `let` to `:=`, in a def's header after its name,
from `|` to `=>`), 2 at a def's name, 0 elsewhere -/
def zone (a : List UInt64) (p : Nat) : Nat :=
  if a = [1] then 2 else if a = [2] ∨ a = [18] then 1 else if a = [9] ∨ a = [19] then 0 else if p = 2 then 1 else p

/-- **the holes** (keep_round1_lexkw, last stage): a `_` where a binder stands is a binder no text can name (`HOLE`); any
other `_` (an expression, a def's name) is rejected, as Lean does.  The wildcards of fuel clauses are gone by then (`dsW`). -/
def holes : Nat → List UInt64 → Nat → Option (List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some []
  | f + 1, ts, p => (splitTok ts).bind fun (a, r) =>
    if a = WILD then (if p = 1 then (holes f r 1).map (HOLE ++ ·) else none)
    else (holes f r (zone a p)).map (a ++ ·)

/-- stages 1-7: the scope frame, pipeline, conditions and match (`dsM`), then the clause order (`dsS`) and the wildcards
(`dsW`) of fuel loops -/
def dsF (ts : List UInt64) : Option (List UInt64) := ((dsM ts).bind dsS).bind dsW

/-- **the desugaring**: stages 1-7 (`dsF`), then the `_` binders (`holes`) -/
def dsN (ts : List UInt64) : Option (List UInt64) := (dsF ts).bind fun o => holes (o.length + 1) o 0

/-- **the desugaring**: a text that starts with a declaration, after its opening scope lines (`StrSpec.start`), constant texts (`StrSpec.strs`), the propositional spellings (`PropSpec.props`: `=` `≠` `≤` `≥` `∧` `∨` `¬`), `dsN`, `let x : UInt64 :=` (`AscSpec.dsA`), no def of the result is named like a root name of Lean (`NameSpec.keep`), the conversions of `UInt8` become marks (`BldSpec.dot8`), and the
structures are removed (`TypSpec.tyDs`), then the word `Bytes` (`BytSpec.byts`).  A stage before the types stage is one more line here, one in `C.t10` (Typ.lean) and
one in each theorem of DsTop.lean -/
def ds (ts : List UInt64) : Option (List UInt64) :=
  (if StrSpec.start ts then StrSpec.strs ts else none).bind fun a =>
  (PropSpec.props a).bind fun a =>
  (dsN a).bind fun a =>
  (AscSpec.dsA a).bind fun a =>
  (NameSpec.keep a).bind fun a =>
  (TypSpec.tyDs (BldSpec.dot8 (a.length + 1) a)).bind
  BytSpec.byts

/-- **the token words a text means**: it lexes (`LexSpec.LexesN`: `LexSpec.Lexes`, with a `;` supplied for a `let`
whose body starts on a new line) and the lexer's words desugar (`ds`) to `ts` -/
def LexesD (x : List UInt8) (ts : List UInt64) : Prop := ∃ t0, LexSpec.LexesN x t0 ∧ ds t0 = some ts

end DsSpec

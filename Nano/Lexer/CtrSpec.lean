/- Nano/Lexer/CtrSpec: the COUNTER stage of the desugaring (`CtrSpec.go`, used by `DsSpec.ctrDs`, part of `DsSpec.dsM`, after the definition forms; trusted;
Testing/notes/COUNTER.md), on token words.  A def whose body is a `match` on its own `Nat` parameter becomes a fuel loop, the only form the parser reads:
  `def f (n : Nat) (a b : T) : R := match n with | 0 => Z | k + 1 => S`   becomes   `def f : Nat → T → T → R | 0 , a , b => Z | k + 1 , a , b => S`.
Lean gives both the same meaning.  The clauses keep their order (`DsSpec.dsS` puts the zero clause first).  The parser checks the rest: `n` is the first
parameter, a `Nat`, the patterns are `0` and `k + 1`, there is no third clause.
In Lean the name `n` still means the whole counter in Z and S; nano has no word for it.  So `n` may not occur there, except in S if `k` is called `n` too.
THIS STAGE DROPS THE NAME `n`, so the types stage never sees it.  In Lean it hides a structure or an enum with the same name in the rest of the def, also in the header.  So `n` may not
be the name of a declared one (`isStr`), the test that the types stage applies to every other variable (`TypSpec.okVar`). -/
import Nano.Lexer.FunSpec
namespace CtrSpec
open DsSpec FunSpec

/-- the words before the first token `k` outside parentheses (`d`: open ones), before the next `def` or the end; and the rest -/
def upto (k : UInt64) : Nat → List UInt64 → Nat → Option (List UInt64 × List UInt64)
  | 0, _, _ => none
  | _ + 1, [], _ => some ([], [])
  | f + 1, ts, d => (splitTok ts).bind fun (a, r) =>
    if a = [1] ∨ (a = [k] ∧ d = 0) then some ([], ts)
    else (upto k f r (if a = [6] then d + 1 else if a = [7] then d - 1 else d)).map fun (w, r') => (a ++ w, r')

/-- a pattern `k + …` -/
def plus (ts : List UInt64) : Bool :=
  match splitTok ts with
  | some (a, r) => a.head? == some 14 && r.head? == some 10
  | none => false

/-- the parts of `: = match n with | P1 => B1 | P2 => B2` -/
structure Parts where
  n : List UInt64
  p1 : List UInt64    -- P1 and what follows
  b1 : List UInt64    -- B1 and what follows
  P1 : List UInt64
  B1 : List UInt64
  p2 : List UInt64
  P2 : List UInt64
  b2 : List UInt64

/-- `r`: the words after a def's name.  `none`: malformed; `some none`: not this form; the parts -/
def parts (f : Nat) (r : List UInt64) : Option (Option Parts) :=
  (upto 9 f r 0).bind fun (_, e) =>
  if e.head? ≠ some 9 then some none else
  (splitTok e.tail).bind fun (m, r1) =>
  if m ≠ MATCH then some none else
  (splitTok r1).bind fun (n, r2) =>
  (splitTok r2).bind fun (w, r3) =>
  if w ≠ WITH ∨ r3.head? ≠ some 18 then some none else
  (upto 19 f r3.tail 0).bind fun (P1, e1) =>
  if e1.head? ≠ some 19 then some none else
  (upto 18 f e1.tail 0).bind fun (B1, e2) =>
  if e2.head? ≠ some 18 then some none else
  (upto 19 f e2.tail 0).bind fun (P2, e3) =>
  if e3.head? ≠ some 19 ∨ (plus r3.tail = false ∧ plus e2.tail = false) then some none else
  some (some ⟨n, r3.tail, e1.tail, P1, B1, e2.tail, P2, e3.tail⟩)

/-- the type of a binder group and the words after its `)`: the first `)` with a `(` or `:` after it -/
def tyT : List UInt64 → Option (List UInt64 × List UInt64)
  | [] => none
  | k :: r =>
    if k = 7 ∧ (r.head? = some 6 ∨ r.head? = some 8) then some ([], r)
    else if isTy k then (tyT r).map fun (T, r') => (k :: T, r') else none

/-- the words after an `Option` (121) -/
def unO (l : List UInt64) : List UInt64 := if l.head? = some 121 then l.tail else l

/-- the same for a group's type that is a structure's name, also after `Option` -/
def tyG (l : List UInt64) : Option (List UInt64 × List UInt64) :=
  if (unO l).head? = some 14 then (splitTok (unO l)).bind fun (a, r) => if r.head? = some 7 then some (l.take (l.length - r.length), r.tail) else none
  else if l.take 1 = [121] then (if (l.drop 1).take 2 = [3, 7] then some ([121, 3], l.drop 3) else none) else tyT l
/-- the type at the start of `l` (a structure's name, or the words of a type without one) and the rest -/
def tyR (l : List UInt64) : List UInt64 × List UInt64 :=
  if (unO l).head? = some 14 then (let r := ((splitTok (unO l)).getD ([], [])).2; (l.take (l.length - r.length), r))
  else (l.take (l.length - (aft (unO l)).length), aft (unO l))

/-- the header's binder groups, written anew: `P = none`: `T →` for each name, then the result type; `P = some p`: the names with `,` between them, `n` replaced
by the pattern `p`.  `g`: inside a group; `z`: no name has been written yet -/
def hdr (P : Option (List UInt64)) (n : List UInt64) : Nat → List UInt64 → Bool → Bool → Option (List UInt64)
  | 0, _, _, _ => none
  | f + 1, ts, g, z => (splitTok ts).bind fun (a, r) =>
    if g = false then
      if a = [6] ∧ r.head? = some 14 then hdr P n f r true z
      else if a = [8] ∧ (tyR r).2.head? = some 9 then some (if P = none then (tyR r).1 else [])
      else none
    else if a.head? = some 14 then
      match P with
      | none => (colon f r).bind fun U => (tyG U).bind fun (T, _) => (hdr P n f r true false).map (T ++ [17] ++ ·)
      | some p => (hdr P n f r true false).map ((if z then [] else [15]) ++ (if a = n then p else a) ++ ·)
    else if a = [8] then (tyG r).bind fun (_, r') => hdr P n f r' false z
    else none

/-- the token `n` occurs in `ts` before the next `def` and before the last `k` words -/
def occ (n : List UInt64) (k : Nat) : Nat → List UInt64 → Bool
  | 0, _ => true
  | f + 1, ts =>
    if ts.length ≤ k then false else
    match splitTok ts with
    | some (a, r) => if a = [1] then false else a == n || occ n k f r
    | none => true

/-- `ts` declares a structure (105) or an enum (107) with the name `n` (also true if malformed) -/
def isStr (n : List UInt64) : Nat → List UInt64 → Bool
  | 0, _ => true
  | f + 1, ts => if ts = [] then false else match splitTok ts with
    | some (a, r) => ((a == [105] || a == [107]) && (splitTok r).any (·.1 == n)) || isStr n f r
    | none => true

/-- the def from its name on (`tx`: the whole text, `r`: the words after the name) up to the second `=>`, and the rest -/
def form (tx : List UInt64) (f : Nat) (r : List UInt64) (q : Parts) : Option (List UInt64) :=
  if q.n.head? ≠ some 14 ∨ q.n = WILD ∨ isStr q.n (tx.length + 1) tx = true then none
  else if (¬ (q.n ++ [10]).isPrefixOf q.p1 = true ∧ occ q.n (q.b1.length - q.B1.length) f q.b1 = true) ∨
    (¬ (q.n ++ [10]).isPrefixOf q.p2 = true ∧ occ q.n 0 f q.b2 = true) then none
  else
    (hdr none q.n f r false true).bind fun A => (hdr (some q.P1) q.n f r false true).bind fun C1 => (hdr (some q.P2) q.n f r false true).map fun C2 =>
      [8] ++ A ++ [18] ++ C1 ++ [19] ++ q.B1 ++ [18] ++ C2 ++ [19]

/-- **the rewrite** -/
def go (tx : List UInt64) : Nat → List UInt64 → Option (List UInt64)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, ts => (splitTok ts).bind fun (a, r) =>
    if a = [1] then (splitTok r).bind fun (nm, r1) =>
      (parts f r1).bind fun q =>
        match q with
        | none => (go tx f r1).map (a ++ nm ++ ·)
        | some q => (form tx f r1 q).bind fun w => (go tx f q.b2).map (a ++ nm ++ w ++ ·)
    else (go tx f r).map (a ++ ·)

end CtrSpec

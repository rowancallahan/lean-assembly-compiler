/- From keep_round1_protostruct (b838437d), changed for this test: token tags 100-104, `.` before a digit, `structure` / `where`
read before the lexer.  Only its lexer, `blocks`, `braceOk` and name lists are used here (by Flat.lean). -/
/- Nano/Parser/StructSpec: PROTOTYPE (FEATURE_BLOCKERS #1, DECISIONS_TYPES (a) option A1, stage 1; Testing/notes/PROTO_STRUCT.md).
Non-recursive structures over scalars, as a typed SOURCE-TO-SOURCE lowering in front of the unchanged compiler:
`lower src = some src'` where `src'` is a plain nano text (no structures) in which every structure is a right-nested
tuple.  The existing chain (`LexSpec`, `DsSpec`, `ParSpec`, `emitXs`, `mC`) then runs on `src'`, unchanged.
NOT part of the compiled compiler C and not proved against any other definition: this file IS the definition (trusted
if the owner approves D2 / D3); it is tested against Lean (Testing/nano/struct/).

Surface (everything else is nano as before):
* `structure P where` + fields `x : T`, one per line, all at the same column, `T` = `UInt64` or an earlier structure;
* types: `P` wherever a type is read (binders, results, loop states, tuple components);
* construction: `P.mk a b` (atoms), `⟨a, b⟩` and `{ x := a, y := b }` (any field order) where the expected type is known
  (a def / arm body, a call argument, a field value, a branch or `let` body of such a position);
* projection: `e.x` on an atom, `P.x e`;  update: `{ e with x := a }`.
Lowering: `P` ↦ `(T1 × … × Tn)` (one field: `T1`), and per structure generated defs in the lowered text: a
constructor `def s_m0 (s_a0 : T1) … : (T1 × … × Tn) := ((s_a0), …)`, per field that some `.x` names a getter
`def s_g0_i (s_p : …) : Ti := let (s_0, s_1) := s_p; …` (pair lets: `Prod.casesOn` in the emitted term, D3), per field
that some `x :=` names a setter.  A construction ↦ a call of the constructor, `e.x` ↦ `(s_g0_i e)`, an update ↦
nested setter calls.  Calls (not inline tuples / lets) because the existing numeral check `NumSpec.numOkP` rejects a
`let` in an operand and a literal-only tuple in a `let`; a call gives each argument its parameter's type, as Lean's
`P.mk` does.  The generated names start with `s` and more `_` than any identifier of the text, so they are fresh.

TYPING IS NOMINAL (Lean's): `STy.st k` is the k-th structure and is equal only to itself.  Every place where the
existing parser compares shapes is checked here on the structure part (`fits`, `join`): call arguments, def and arm
bodies, branches, tuple components; operands, conditions, literal patterns and prim arguments may not be structures
(a one-field structure is one word after lowering, so the existing parser could not tell).  Types without a structure
in them are NOT checked here (`fits` is true): the existing parser checks them on the lowered text.
Layout: the text with `{ } ⟨ ⟩` read as parentheses and the structure declarations blanked must pass `LaySpec.layOk`;
the fields of a `{ … }` are at or right of its first field (`braceOk`); a declaration's fields are on one column. -/
import Nano.Parser.ParSpec
import Nano.Lexer.LaySpec
namespace StructSpec
open LexSpec

/-! ## tokens -/
/-- tags of the new tokens `.` `{` `}` `⟨` `⟩` (not tags of `LexSpec`) -/
def DOT : Nat := 100
def LB : Nat := 101
def RB : Nat := 102
def LA : Nat := 103
def RA : Nat := 104

/-- `sc`: a named scope line (`namespace N` / `end N`); the unnamed ones are `.k 50` / `.k 51` -/
inductive Tok | k (t : Nat) | num (n : Nat) | id (n : List UInt8) | sc (o : Bool) (n : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- a token with its byte offset, byte length and column (codepoints, as `LaySpec`) -/
structure PT where
  t : Tok
  off : Nat
  len : Nat
  col : Nat
  deriving Repr

/-- one step: the new tokens, else `LexSpec.step`.  A `.` must touch a name byte or `)` before it and a letter after
it (Lean: no whitespace in `e.x`); `prev`: the byte before -/
def stepS (prev : Option UInt8) (l : List UInt8) : Option (List UInt64 × List UInt8) :=
  match l with
  | 46 :: r =>
    if (prev.map fun b => isW b || b == 41).getD false && (r.head?.map isW).getD false
    then some ([100], r) else none
  | 123 :: r => some ([101], r)
  | 125 :: r => some ([102], r)
  | 226 :: 159 :: 168 :: r => some ([103], r)
  | 226 :: 159 :: 169 :: r => some ([104], r)
  | _ =>
    let w := l.takeWhile isW
    if w = "structure".toUTF8.toList || w = "where".toUTF8.toList || ((w = "len".toUTF8.toList || w = "put".toUTF8.toList) && prev = some 46) then
      some (14 :: (w.flatMap fun b => [1, b.toUInt64]) ++ [0], l.drop w.length) else LexSpec.step l

def idBytes : List UInt64 → Option (List UInt8)
  | [0] => some []
  | 1 :: b :: r => (idBytes r).map (b.toUInt8 :: ·)
  | _ => none

def decode : List UInt64 → Option Tok
  | 5 :: bs => if bs.length = 8 then some (.num (ParSpec.bytesVal (bs.map (·.toNat)))) else none
  | 14 :: r => (idBytes r).map .id
  | 48 :: 14 :: r => (idBytes r).map (.sc true)
  | 49 :: 14 :: r => (idBytes r).map (.sc false)
  | [k] => some (.k k.toNat)
  | _ => none

/-- the tokens of a text with their positions -/
def lexS : Nat → List UInt8 → Option UInt8 → Nat → Nat → List PT → Option (List PT)
  | _, [], _, _, _, acc => some acc.reverse
  | 0, _, _, _, _, _ => none
  | f + 1, l, prev, off, col, acc =>
    (stepS prev l).bind fun (e, r) =>
      let n := l.length - r.length
      let chunk := l.take n
      let col' := chunk.foldl (fun c b => if b = 10 then 0 else c + LaySpec.cw b.toNat) col
      let prev' := match chunk.getLast? with | some b => some b | none => prev
      if e = [] then lexS f r prev' (off + n) col' acc
      else (decode e).bind fun t => lexS f r prev' (off + n) col' (⟨t, off, n, col⟩ :: acc)

def STRUCTURE : List UInt8 := "structure".toUTF8.toList
def WHERE : List UInt8 := "where".toUTF8.toList
def WITH : List UInt8 := "with".toUTF8.toList
def MATCH : List UInt8 := "match".toUTF8.toList
def WILD : List UInt8 := "_".toUTF8.toList
def MK : List UInt8 := "mk".toUTF8.toList

/-- the text uses the extension: a `structure` word or one of the new tokens -/
def usesStruct (ts : List Tok) : Bool :=
  ts.any fun t => t == .id STRUCTURE || t == .k DOT || t == .k LB || t == .k RB || t == .k LA || t == .k RA

/-! ## layout -/
/-- the fields of a declaration from the token after `where`: `name : T` with `T` one token; the columns of the names
and the end offset of the last field -/
def fieldCols : List PT → List Nat → Nat → List Nat × Nat
  | ⟨.id _, _, _, c⟩ :: ⟨.k 8, _, _, _⟩ :: ⟨_, o, n, _⟩ :: r, cs, _ => fieldCols r (c :: cs) (o + n)
  | _, cs, e => (cs, e)

/-- the byte ranges of the structure declarations, if every declaration's fields are on one column right of the
`structure` word's (Lean: `structure … where` fields are `manyIndent`; a field right of the first one would be read as
an argument of the type before it) -/
def blocks : List PT → Option (List (Nat × Nat))
  | [] => some []
  | ⟨.id n, o, _, c⟩ :: r =>
    if n = STRUCTURE then
      match r with
      | ⟨.id _, _, _, _⟩ :: ⟨.id w, o2, n2, _⟩ :: r2 =>
        let (cs, e) := fieldCols r2 [] (o2 + n2)
        if w = WHERE ∧ cs ≠ [] ∧ cs.all (fun d => d == cs.head! && c < d) then (blocks r).map ((o, e) :: ·) else none
      | _ => none
    else blocks r
  | _ :: r => blocks r

/-- the fields of a `{ … }` are at or right of its first field's column (Lean: `sepByIndent`).  `st`: the open brackets,
innermost first: `none` for `(` / `⟨`, `some c` for a `{` (`c`: 1 + its first field's column, 0 before it).  A field
starts after the `{`, after a `with` or a `,` directly inside the `{`: a name followed by `:=` -/
def braceOk : List PT → List (Option Nat) → Bool
  | [], _ => true
  | t :: r, st =>
    let fld (st : List (Option Nat)) : Option (List (Option Nat)) :=
      match st, r with
      | some c :: st', ⟨.id _, _, _, col⟩ :: ⟨.k 9, _, _, _⟩ :: _ =>
        if c = 0 then some (some (col + 1) :: st') else if c ≤ col + 1 then some st else none
      | _, _ => some st
    match t.t with
    | .k 101 => (match fld (some 0 :: st) with | some st' => braceOk r st' | none => false)
    | .k 6 | .k 103 => braceOk r (none :: st)
    | .k 7 | .k 102 | .k 104 => braceOk r st.tail
    | .k 15 => (match fld st with | some st' => braceOk r st' | none => false)
    | .id n => if n = WITH then (match fld st with | some st' => braceOk r st' | none => false) else braceOk r st
    | _ => braceOk r st

/-- the text as `LaySpec.layOk` reads it: `{ ⟨` as `(`, `} ⟩` as `)`, the declarations blanked (columns kept) -/
def mask (bl : List (Nat × Nat)) : Nat → Nat → List UInt8 → List UInt8
  | _, _, [] => []
  | i, sk + 1, _ :: r => mask bl (i + 1) sk r
  | i, 0, b :: r =>
    if bl.any (fun (a, e) => a ≤ i && i < e) then
      (if b = 10 then [10] else if LaySpec.cw b.toNat = 0 then [] else [32]) ++ mask bl (i + 1) 0 r
    else if b = 123 then 40 :: mask bl (i + 1) 0 r
    else if b = 125 then 41 :: mask bl (i + 1) 0 r
    else if b = 226 ∧ r.take 2 = [159, 168] then 40 :: mask bl (i + 1) 2 r
    else if b = 226 ∧ r.take 2 = [159, 169] then 41 :: mask bl (i + 1) 2 r
    else b :: mask bl (i + 1) 0 r

/-! ## types -/
/-- `st k`: the k-th structure (nominal) -/
inductive STy | u | bf | ls | nt | st (k : Nat) | p (a b : STy)
  deriving DecidableEq, Repr, Inhabited
def STy.hasSt : STy → Bool | .st _ => true | .p a b => a.hasSt || b.hasSt | _ => false

/-- the type of an expression: a type or a numeral -/
inductive ETy | s (t : STy) | lit
  deriving DecidableEq, Repr, Inhabited
def ETy.sty : ETy → STy | .s t => t | .lit => .u
def ETy.noSt (a : ETy) : Bool := !a.sty.hasSt

/-- a value of type `a` where `e` is expected: equal when a structure is involved (the rest: the existing parser) -/
def fits (e : STy) (a : ETy) : Bool := if e.hasSt || a.sty.hasSt then e == a.sty else true
/-- the type of two branches -/
def join (a b : ETy) : Option ETy :=
  if a.sty.hasSt || b.sty.hasSt then (if a = b then some a else none) else some (if a = .lit then b else a)

structure SI where
  name : List UInt8
  fields : List (List UInt8 × STy)
  /-- the lowered type -/
  low : List Tok

structure DI where
  name : List UInt8
  params : List STy
  res : STy

structure Cx where
  ss : List SI
  defs : List DI
  env : List (List UInt8 × STy)
  self : Option (List UInt8 × List STy) := none
  sres : STy := .u
  /-- the stem of the generated names -/
  base : List UInt8

def findS (ss : List SI) (n : List UInt8) : Option (Nat × SI) :=
  (ss.zipIdx.find? fun e => e.1.name == n).map fun e => (e.2, e.1)
def findD (ds : List DI) (n : List UInt8) : Option DI := ds.find? fun d => d.name == n
def findE (env : List (List UInt8 × STy)) (n : List UInt8) : Option STy := (env.find? fun e => e.1 == n).map (·.2)
def fieldIx (fs : List (List UInt8 × STy)) (n : List UInt8) : Option (Nat × STy) :=
  (fs.zipIdx.find? fun e => e.1.1 == n).map fun e => (e.2, e.1.2)
/-- a bound name is not a structure's name (so `P.mk` always means the structure) -/
def okVar (ss : List SI) (n : List UInt8) : Bool := (findS ss n).isNone

def shTy : ParSpec.Sh → STy
  | .uw => .u | .bf => .bf | .ls => .ls | .nt => .nt | .p a b => .p (shTy a) (shTy b)

/-! ## the lowered forms -/
def nm (base : List UInt8) (j : Nat) : List UInt8 := base ++ (toString j).toUTF8.toList
def nm2 (base : List UInt8) (c : Char) (k i : Nat) : List UInt8 := base ++ (s!"{c}{k}_{i}").toUTF8.toList
/-- the generated defs of structure `k`: constructor, getter and setter of field `i` -/
def mkN (base : List UInt8) (k : Nat) : Tok := .id (base ++ (s!"m{k}").toUTF8.toList)
def getN (base : List UInt8) (k i : Nat) : Tok := .id (nm2 base 'g' k i)
def setN (base : List UInt8) (k i : Nat) : Tok := .id (nm2 base 'u' k i)
def paren (o : List Tok) : List Tok := [.k 6] ++ o ++ [.k 7]
/-- `((c1), …, (cn))`; one component: `(c1)` -/
def tupleOut : List (List Tok) → List Tok
  | [c] => paren c
  | cs => paren (((cs.map paren).intersperse [.k 15]).flatten)
/-- `s` pair lets from component `j` of `cur`: `let (h_j, r_j) := cur; let (h_j+1, r_j+1) := r_j; …` -/
def splitLets (base : List UInt8) (cur : List Tok) (j : Nat) : Nat → List Tok
  | 0 => []
  | s + 1 => [.k 2, .k 6, .id (nm base (2 * j)), .k 15, .id (nm base (2 * j + 1)), .k 7, .k 9] ++ cur ++ [.k 13] ++
      splitLets base [.id (nm base (2 * j + 1))] (j + 1) s
/-- the name of component `i` of `n ≥ 2` after `n - 1` (or `i + 1`) splits -/
def comp (base : List UInt8) (n i : Nat) : Tok := .id (if i + 1 < n then nm base (2 * i) else nm base (2 * (n - 2) + 1))
/-- a constructor call on parenthesised components -/
def mkOut (base : List UInt8) (k : Nat) (cs : List (List Tok)) : List Tok := paren (mkN base k :: (cs.map paren).flatten)
/-- `e` (an atom) with the fields `ov` (index, value) replaced: nested setter calls -/
def withOut (base : List UInt8) (k : Nat) (e : List Tok) (ov : List (Nat × List Tok)) : List Tok :=
  ov.foldl (fun cur (i, o) => paren ([setN base k i] ++ cur ++ paren o)) e
/-- the generated defs of structure `k` with field types `fs` (lowered) and lowered type `low`; `ug` / `uu`: the field
has a getter / a setter -/
def genDefs (base : List UInt8) (k : Nat) (fs : List (List Tok)) (low : List Tok) (ug uu : Nat → Bool) : List Tok :=
  let n := fs.length
  let P : Tok := .id (base ++ [112])
  let V : Tok := .id (base ++ [118])
  let A (i : Nat) : Tok := .id (base ++ (s!"a{i}").toUTF8.toList)
  let mk := [.k 1, mkN base k] ++ (fs.zipIdx.map fun (t, i) => paren ([A i, .k 8] ++ t)).flatten ++ [.k 8] ++ low ++ [.k 9] ++
    tupleOut ((List.range n).map fun i => [A i])
  let get (i : Nat) (t : List Tok) := [.k 1, getN base k i] ++ paren ([P, .k 8] ++ low) ++ [.k 8] ++ t ++ [.k 9] ++
    (if n ≤ 1 then [P] else splitLets base [P] 0 (min (i + 1) (n - 1)) ++ [comp base n i])
  let set (i : Nat) (t : List Tok) := [.k 1, setN base k i] ++ paren ([P, .k 8] ++ low) ++ paren ([V, .k 8] ++ t) ++ [.k 8] ++
    low ++ [.k 9] ++ splitLets base [P] 0 (n - 1) ++
    tupleOut ((List.range n).map fun j => if j = i then [V] else [comp base n j])
  mk ++ (fs.zipIdx.map fun (t, i) => (if ug i then get i t else []) ++ (if uu i then set i t else [])).flatten

abbrev Res := Option (ETy × List Tok × List Tok)

mutual
def pTyAtom : Nat → List SI → List Tok → Option (STy × List Tok × List Tok)
  | 0, _, _ => none
  | _ + 1, _, .k 3 :: r => some (.u, [.k 3], r)
  | _ + 1, _, .k 36 :: r => some (.bf, [.k 36], r)
  | _ + 1, _, .k 35 :: r => some (.nt, [.k 35], r)
  | _ + 1, _, .k 37 :: .k 38 :: r => some (.ls, [.k 37, .k 38], r)
  | _ + 1, ss, .id n :: r => (findS ss n).map fun (k, si) => (.st k, si.low, r)
  | f + 1, ss, .k 6 :: r => (pTy f ss r).bind fun (t, o, r1) =>
      match r1 with | .k 7 :: r2 => some (t, paren o, r2) | _ => none
  | _ + 1, _, _ => none
def pTy : Nat → List SI → List Tok → Option (STy × List Tok × List Tok)
  | 0, _, _ => none
  | f + 1, ss, ts => (pTyAtom f ss ts).bind fun (a, oa, r) =>
    match r with
    | .k 16 :: r1 => (pTy f ss r1).map fun (b, ob, r2) => (.p a b, oa ++ [.k 16] ++ ob, r2)
    | _ => some (a, oa, r)
end

/-! ## expressions: `ParSpec`'s grammar with the new forms; `exp`: the expected type; (type, lowered tokens, rest) -/
mutual
def pExpr : Nat → Cx → Option STy → List Tok → Res
  | 0, _, _, _ => none
  | f + 1, cx, exp, .k 2 :: .id x :: .k 9 :: r =>
    (pExpr f cx none r).bind fun (tv, ov, r1) =>
      match r1 with
      | .k 13 :: r2 =>
        if !okVar cx.ss x then none else
        (pExpr f { cx with env := (x, tv.sty) :: cx.env } exp r2).map fun (tb, ob, r3) =>
          (tb, [.k 2, .id x, .k 9] ++ ov ++ [.k 13] ++ ob, r3)
      | _ => none
  | f + 1, cx, exp, .k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r =>
    (pExpr f cx none r).bind fun (tv, ov, r1) =>
      match tv, r1 with
      | .s (.p l rr), .k 13 :: r2 =>
        if !okVar cx.ss x || !okVar cx.ss y then none else
        (pExpr f { cx with env := (y, rr) :: (x, l) :: cx.env } exp r2).map fun (tb, ob, r3) =>
          (tb, [.k 2, .k 6, .id x, .k 15, .id y, .k 7, .k 9] ++ ov ++ [.k 13] ++ ob, r3)
      | _, _ => none
  | f + 1, cx, exp, .k 32 :: r =>
    (pBin f cx none r).bind fun (ta, oa, r1) =>
      match r1 with
      | .k c :: r2 =>
        if (c = 23 ∨ c = 20) ∧ ta.noSt then
          (pBin f cx none r2).bind fun (tb, ob, r3) =>
            match r3 with
            | .k 33 :: r4 =>
              if !tb.noSt then none else
              (pExpr f cx exp r4).bind fun (tt, ot, r5) =>
                match r5 with
                | .k 34 :: r6 =>
                  (pExpr f cx exp r6).bind fun (te, oe, r7) =>
                    (join tt te).map fun ty => (ty, [.k 32] ++ oa ++ [.k c] ++ ob ++ [.k 33] ++ ot ++ [.k 34] ++ oe, r7)
                | _ => none
            | _ => none
        else none
      | _ => none
  | f + 1, cx, exp, .id n :: r =>
    if n = MATCH then
      (pExpr f cx none r).bind fun (tsc, os, r1) =>
        match r1 with
        | .id w :: r2 =>
          if w = WITH then (pArms f cx exp tsc r2).map fun (t, oa, r3) => (t, [.id MATCH] ++ os ++ [.id WITH] ++ oa, r3)
          else none
        | _ => none
    else pBin f cx exp (.id n :: r)
  | f + 1, cx, exp, ts => pBin f cx exp ts

/-- the arms `| pat => e` of a match on a value of type `tsc` (at least one) -/
def pArms : Nat → Cx → Option STy → ETy → List Tok → Res
  | 0, _, _, _, _ => none
  | f + 1, cx, exp, tsc, .k 18 :: ts =>
    let body (cx' : Cx) (pat r : List Tok) : Res :=
      (pExpr f cx' exp r).bind fun (t, o, r1) =>
        match r1 with
        | .k 18 :: _ => (pArms f cx exp tsc r1).bind fun (t2, o2, r2) =>
            (join t t2).map fun ty => (ty, [.k 18] ++ pat ++ [.k 19] ++ o ++ o2, r2)
        | _ => some (t, [.k 18] ++ pat ++ [.k 19] ++ o, r1)
    match ts with
    | .num k :: .k 19 :: r => if tsc.noSt then body cx [.num k] r else none
    | .id y :: .k 19 :: r =>
      if y = WILD then body cx [.id y] r
      else if okVar cx.ss y then body { cx with env := (y, tsc.sty) :: cx.env } [.id y] r else none
    | .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 19 :: r =>
      (match tsc with
       | .s (.p l rr) =>
         if okVar cx.ss x && okVar cx.ss y then
           body { cx with env := (y, rr) :: (x, l) :: cx.env } [.k 6, .id x, .k 15, .id y, .k 7] r
         else none
       | _ => none)
    | _ => none
  | _ + 1, _, _, _, _ => none

/-- operands joined by binary operators (no structure operand); the precedences are the existing parser's business -/
def pBin : Nat → Cx → Option STy → List Tok → Res
  | 0, _, _, _ => none
  | f + 1, cx, exp, ts => (pApp f cx exp ts).bind fun (ta, oa, r) => pOps f cx ta oa r

def pOps : Nat → Cx → ETy → List Tok → List Tok → Res
  | 0, _, _, _, _ => none
  | f + 1, cx, ta, oa, ts =>
    match ts with
    | .k t :: r =>
      if (ParSpec.opInfo t).isSome then
        if ta.noSt then
          (pApp f cx none r).bind fun (tb, ob, r') =>
            if tb.noSt then pOps f cx (.s .u) (oa ++ [.k t] ++ ob) r' else none
        else none
      else some (ta, oa, ts)
    | _ => some (ta, oa, ts)

/-- an application head (prim, `P.mk`, `P.x`, call, self-call) or an atom -/
def pApp : Nat → Cx → Option STy → List Tok → Res
  | 0, _, _, _ => none
  | f + 1, cx, exp, .k t :: r =>
    match ParSpec.primSig t with
    | some (_, ps, rs) =>
      (pArgs f cx (ps.map fun _ => none) r).map fun (os, r1) => (.s (shTy rs), .k t :: os.flatten, r1)
    | none => pAtom f cx exp (.k t :: r)
  | f + 1, cx, exp, .id n :: r =>
    match findE cx.env n with
    | some _ => pAtom f cx exp (.id n :: r)
    | none =>
      match findS cx.ss n, r with
      | some (k, si), .k 100 :: .id m :: r1 =>
        if m = MK then
          (pArgs f cx (si.fields.map fun fl => some fl.2) r1).map fun (os, r2) => (.s (.st k), mkN cx.base k :: os.flatten, r2)
        else
          (fieldIx si.fields m).bind fun (i, ft) =>
            (pArgs f cx [some (.st k)] r1).bind fun (os, r2) =>
              match os with
              | [o] => some (.s ft, getN cx.base k i :: o, r2)
              | _ => none
      | some _, _ => none
      | none, _ =>
        let call (ps : List STy) (res : STy) (hd r0 : List Tok) : Res :=
          (pArgs f cx (ps.map some) r0).map fun (os, r2) => (.s res, hd ++ os.flatten, r2)
        match cx.self with
        | some (sn, sps) =>
          if sn == n then
            match r with
            | .id fn :: r1 => if (findE cx.env fn).isSome then call sps cx.sres [.id n, .id fn] r1 else none
            | _ => none
          else (findD cx.defs n).bind fun d =>
            if d.params.isEmpty then pAtom f cx exp (.id n :: r) else call d.params d.res [.id n] r
        | none => (findD cx.defs n).bind fun d =>
            if d.params.isEmpty then pAtom f cx exp (.id n :: r) else call d.params d.res [.id n] r
  | f + 1, cx, exp, ts => pAtom f cx exp ts

/-- one atom per parameter (`some t`: of type `t`; `none`: a prim's argument, no structure) -/
def pArgs : Nat → Cx → List (Option STy) → List Tok → Option (List (List Tok) × List Tok)
  | 0, _, _, _ => none
  | _ + 1, _, [], ts => some ([], ts)
  | f + 1, cx, p :: ps, ts =>
    (pAtom f cx p ts).bind fun (ta, o, r1) =>
      if (match p with | some t => fits t ta | none => ta.noSt) then
        (pArgs f cx ps r1).map fun (os, r2) => (o :: os, r2)
      else none

/-- an atom and its projections `.x` -/
def pAtom : Nat → Cx → Option STy → List Tok → Res
  | 0, _, _, _ => none
  | f + 1, cx, exp, ts => (pAtom0 f cx exp ts).bind fun (t, o, r) => pDots f cx t o r

def pDots : Nat → Cx → ETy → List Tok → List Tok → Res
  | 0, _, _, _, _ => none
  | f + 1, cx, t, o, .k 100 :: .id m :: r =>
    match t with
    | .s (.st k) =>
      (cx.ss[k]?).bind fun si => (fieldIx si.fields m).bind fun (i, ft) =>
        pDots f cx (.s ft) (paren (getN cx.base k i :: o)) r
    | _ => none
  | _ + 1, _, t, o, ts => some (t, o, ts)

def pAtom0 : Nat → Cx → Option STy → List Tok → Res
  | 0, _, _, _ => none
  | _ + 1, _, _, .num k :: r => some (.lit, [.num k], r)
  | _ + 1, _, _, .k 30 :: .k 31 :: r => some (.s .ls, [.k 30, .k 31], r)
  | _ + 1, _, _, .k 43 :: r => some (.s .bf, [.k 43], r)
  | _ + 1, cx, _, .id n :: r =>
    match findE cx.env n with
    | some t => some (.s t, [.id n], r)
    | none => (findD cx.defs n).bind fun d => if d.params.isEmpty then some (.s d.res, [.id n], r) else none
  | f + 1, cx, exp, .k 6 :: r =>
    match pExpr f cx exp r with
    | some (t, o, .k 7 :: r2) => some (t, paren o, r2)
    | _ =>
      let (ea, eb) := (match exp with | some (.p a b) => (some a, some b) | _ => (none, none))
      (pExpr f cx ea r).bind fun (t1, o1, r1') =>
        (pTup f cx eb r1').map fun (st, ot, r3) => (.s (.p t1.sty st), [.k 6] ++ o1 ++ ot, r3)
  | f + 1, cx, exp, .k 103 :: r =>
    match exp with
    | some (.st k) =>
      (cx.ss[k]?).bind fun si =>
        (pFields f cx (si.fields.map (·.2)) r).map fun (os, r1) => (.s (.st k), mkOut cx.base k os, r1)
    | _ => none
  | f + 1, cx, exp, .k 101 :: .id x :: .k 9 :: r =>
    match exp with
    | some (.st k) =>
      (cx.ss[k]?).bind fun si =>
        (pAssign f cx si.fields (.id x :: .k 9 :: r)).bind fun (ov, r1) =>
          if ov.length = si.fields.length then some (.s (.st k), mkOut cx.base k ((List.range ov.length).map fun i => (ov.lookup i).getD []), r1)
          else none
    | _ => none
  | f + 1, cx, _, .k 101 :: r =>
    (pExpr f cx none r).bind fun (t, o, r1) =>
      match t, r1 with
      | .s (.st k), .id w :: r2 =>
        if w = WITH then
          (cx.ss[k]?).bind fun si =>
            (pAssign f cx si.fields r2).map fun (ov, r3) => (.s (.st k), withOut cx.base k (paren o) ov, r3)
        else none
      | _, _ => none
  | _ + 1, _, _, _ => none

/-- `, e2 , … , en )` -/
def pTup : Nat → Cx → Option STy → List Tok → Option (STy × List Tok × List Tok)
  | 0, _, _, _ => none
  | f + 1, cx, exp, .k 15 :: r =>
    let (ea, eb) := (match exp with | some (.p a b) => (some a, some b) | _ => (none, none))
    match pExpr f cx exp r with
    | some (t, o, .k 7 :: r2) => some (t.sty, [.k 15] ++ o ++ [.k 7], r2)
    | _ =>
      (pExpr f cx ea r).bind fun (t1, o1, r1') =>
        (pTup f cx eb r1').map fun (st, ot, r3) => (.p t1.sty st, [.k 15] ++ o1 ++ ot, r3)
  | _ + 1, _, _, _ => none

/-- `e1 , … , en ⟩`: one expression per field type -/
def pFields : Nat → Cx → List STy → List Tok → Option (List (List Tok) × List Tok)
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | f + 1, cx, t :: ts, r =>
    (pExpr f cx (some t) r).bind fun (te, o, r1) =>
      if !fits t te then none else
      match ts, r1 with
      | [], .k 104 :: r2 => some ([o], r2)
      | _ :: _, .k 15 :: r2 => (pFields f cx ts r2).map fun (os, r3) => (o :: os, r3)
      | _, _ => none

/-- `x := e , … }`: (field index, value), each field at most once -/
def pAssign : Nat → Cx → List (List UInt8 × STy) → List Tok → Option (List (Nat × List Tok) × List Tok)
  | 0, _, _, _ => none
  | f + 1, cx, fs, .id x :: .k 9 :: r =>
    (fieldIx fs x).bind fun (i, ft) =>
      (pExpr f cx (some ft) r).bind fun (te, o, r1) =>
        if !fits ft te then none else
        match r1 with
        | .k 102 :: r2 => some ([(i, o)], r2)
        | .k 15 :: r2 => (pAssign f cx fs r2).bind fun (ov, r3) =>
            if (ov.lookup i).isSome then none else some ((i, o) :: ov, r3)
        | _ => none
  | _ + 1, _, _, _ => none
end

/-! ## declarations -/
/-- binder groups `(a b : T)`: (name, type) per name and the lowered tokens -/
def pBinders : Nat → List SI → List Tok → Option (List (List UInt8 × STy) × List Tok × List Tok)
  | 0, _, _ => none
  | f + 1, ss, .k 6 :: r =>
    let rec ids : List Tok → List (List UInt8) × List Tok
      | .id a :: r => let (l, r') := ids r; (a :: l, r')
      | r => ([], r)
    let (ns, r1) := ids r
    match ns, r1 with
    | _ :: _, .k 8 :: r2 =>
      (pTy f ss r2).bind fun (t, o, r3) =>
        match r3 with
        | .k 7 :: r4 =>
          if !ns.all (okVar ss) then none else
          (pBinders f ss r4).map fun (g, og, r5) =>
            (ns.map (·, t) ++ g, [.k 6] ++ ns.map .id ++ [.k 8] ++ o ++ [.k 7] ++ og, r5)
        | _ => none
    | _, _ => none
  | _ + 1, _, ts => some ([], [], ts)

/-- `T → T → … → R` -/
def pArrows : Nat → List SI → List Tok → Option (List STy × List Tok × List Tok)
  | 0, _, _ => none
  | f + 1, ss, ts => (pTy f ss ts).bind fun (t, o, r) =>
    match r with
    | .k 17 :: r1 => (pArrows f ss r1).map fun (l, ol, r2) => (t :: l, o ++ [.k 17] ++ ol, r2)
    | _ => some ([t], o, r)

/-- `, a , b =>`: the names and the tokens read -/
def armPat : List Tok → Option (List (List UInt8) × List Tok × List Tok)
  | .k 19 :: r => some ([], [.k 19], r)
  | .k 15 :: .id a :: r => (armPat r).map fun (l, o, r') => (a :: l, [.k 15, .id a] ++ o, r')
  | _ => none

/-- field names Lean generates itself or reads specially -/
def badField (n : List UInt8) : Bool :=
  ["mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "inj", "injEq", "sizeOf_spec",
   "match", "with", "_", "structure", "where", "end", "namespace", "section", "open", "private"].any fun s => s.toUTF8.toList == n

/-- a name `structure` may declare: not a def's, not a structure's, none of the fragment's fixed names -/
def badStruct (n : List UInt8) : Bool :=
  ["ite", "Eq", "Prod", "Bool", "String", "Decidable", "DecidableEq", "BEq", "OfNat", "LT", "HAdd", "HSub", "HMul", "HDiv", "HMod",
   "HAnd", "HOr", "HXor", "HShiftLeft", "HShiftRight", "structure", "where", "match", "with", "_", "mk"].any
    fun s => s.toUTF8.toList == n

/-- one def -/
def pDef (f : Nat) (ss : List SI) (defs : List DI) (base : List UInt8) : List Tok → Option (DI × List Tok × List Tok)
  | .k 1 :: .id name :: ts =>
    if !okVar ss name then none else
    match ts with
    | .k 8 :: .k 35 :: .k 17 :: r =>
      (pArrows f ss r).bind fun (tys, oty, r1) =>
        match tys.reverse with
        | res :: revSt =>
          let sts := revSt.reverse
          match r1 with
          | .k 18 :: .num 0 :: r2 =>
            (armPat r2).bind fun (zn, oz, r3) =>
              if zn.length ≠ sts.length ∨ !zn.all (okVar ss) then none else
              (pExpr f { ss, defs, env := (zn.zip sts).reverse, base } (some res) r3).bind fun (tz, obz, r4) =>
                if !fits res tz then none else
                match r4 with
                | .k 18 :: .id nb :: .k 10 :: .num 1 :: r5 =>
                  (armPat r5).bind fun (sn, osn, r6) =>
                    if sn.length ≠ sts.length ∨ !(nb :: sn).all (okVar ss) then none else
                    (pExpr f { ss, defs, env := (nb, .nt) :: (sn.zip sts).reverse, self := some (name, sts), sres := res, base }
                      (some res) r6).bind fun (tst, obs, r7) =>
                      if !fits res tst then none else
                      some ({ name, params := .nt :: sts, res },
                        [.k 1, .id name, .k 8, .k 35, .k 17] ++ oty ++ [.k 18, .num 0] ++ oz ++ obz ++
                          [.k 18, .id nb, .k 10, .num 1] ++ osn ++ obs, r7)
                | _ => none
          | _ => none
        | [] => none
    | _ =>
      (pBinders f ss ts).bind fun (bs, ob, r1) =>
        match r1 with
        | .k 8 :: r2 =>
          (pTy f ss r2).bind fun (res, ores, r3) =>
            match r3 with
            | .k 9 :: r4 =>
              (pExpr f { ss, defs, env := bs.reverse, base } (some res) r4).bind fun (tb, obody, r5) =>
                if !fits res tb then none else
                some ({ name, params := bs.map (·.2), res }, [.k 1, .id name] ++ ob ++ [.k 8] ++ ores ++ [.k 9] ++ obody, r5)
            | _ => none
        | _ => none
  | _ => none

/-- the fields `x : T` of a declaration (`T`: one token, `UInt64` or an earlier structure) -/
def pFieldDecls (ss : List SI) : List Tok → List (List UInt8 × STy × List Tok) × List Tok
  | .id x :: .k 8 :: .k 3 :: r => let (l, r') := pFieldDecls ss r; ((x, .u, [.k 3]) :: l, r')
  | .id x :: .k 8 :: .id t :: r =>
    match findS ss t with
    | some (k, si) => let (l, r') := pFieldDecls ss r; ((x, .st k, si.low) :: l, r')
    | none => ([], .id x :: .k 8 :: .id t :: r)
  | r => ([], r)

/-- the declarations in order: structures (no output) and defs (lowered) -/
def pTop (fuel : Nat) (base : List UInt8) (ug uu : List UInt8 → Bool) : Nat → List SI → List DI → List Tok → Option (List Tok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => some []
  | f + 1, ss, defs, .id s :: .id n :: .id w :: r =>
    if s = STRUCTURE ∧ w = WHERE ∧ okVar ss n ∧ (findD defs n).isNone ∧ !badStruct n then
      let (fs, r1) := pFieldDecls ss r
      let ns := fs.map (·.1)
      if fs = [] ∨ ns.eraseDups.length ≠ ns.length ∨ ns.any badField then none else
      let low := (match fs with
        | [fl] => fl.2.2
        | _ => paren (((fs.map (·.2.2)).intersperse [.k 16]).flatten))
      (pTop fuel base ug uu f (ss ++ [{ name := n, fields := fs.map fun fl => (fl.1, fl.2.1), low }]) defs r1).map
        (genDefs base ss.length (fs.map (·.2.2)) low (fun i => ug (ns.getD i [])) (fun i => uu (ns.getD i [])) ++ ·)
    else none
  | f + 1, ss, defs, ts =>
    (pDef fuel ss defs base ts).bind fun (di, o, r) => (pTop fuel base ug uu f ss (defs ++ [di]) r).map (o ++ ·)

/-! ## the lowered text -/
def tokText : Tok → List UInt8
  | .k 50 => "section".toUTF8.toList
  | .k 51 => "end".toUTF8.toList
  | .k t => (match (opTable ++ kwTable).find? (fun e => e.2.toNat == t) with | some e => e.1 | none => [])
  | .num n => (toString n).toUTF8.toList
  | .id n => n
  | .sc o n => (if o then "namespace ".toUTF8.toList else "end ".toUTF8.toList) ++ n

/-- a `def` and a scope line start a line; every other token follows a space -/
def render (ts : List Tok) : List UInt8 :=
  ts.flatMap fun t => (match t with | .k 1 | .k 50 | .k 51 | .sc _ _ => [10] | _ => [32]) ++ tokText t

/-- the names after a `.` (they get getters) and before a `:=` (setters; a superset: `let` names too) -/
def dotted : List Tok → List UInt8 → Bool
  | .k 100 :: .id m :: r, n => m == n || dotted r n
  | _ :: r, n => dotted r n
  | [], _ => false
def assigned : List Tok → List UInt8 → Bool
  | .id m :: .k 9 :: r, n => m == n || assigned r n
  | _ :: r, n => assigned r n
  | [], _ => false

def isOpen : Tok → Bool | .sc true _ | .k 50 => true | _ => false
def isClose : Tok → Bool | .sc false _ | .k 51 => true | _ => false

/-- **the lowering**: a text that does not use the extension is unchanged; else its layout is checked, the scope lines
around the program are kept, and the declarations between them are lowered -/
def lower (src : List UInt8) : Option (List UInt8) :=
  (lexS (src.length + 1) src none 0 0 []).bind fun pts =>
    let toks := pts.map (·.t)
    if !usesStruct toks then some src else
    (blocks pts).bind fun bl =>
      if !LaySpec.layOk (mask bl 0 0 src) || !braceOk pts [] then none else
      let pre := toks.takeWhile isOpen
      let rest := toks.dropWhile isOpen
      let post := (rest.reverse.takeWhile isClose).reverse
      let body := (rest.reverse.dropWhile isClose).reverse
      let L := (toks.map fun t => match t with
        | .id (115 :: n) => (n.takeWhile (· == 95)).length | _ => 0).foldl max 0
      let base : List UInt8 := 115 :: List.replicate (L + 1) 95
      (pTop (8 * body.length + 8) base (dotted body) (assigned body) (body.length + 1) [] [] body).map fun o =>
        render (pre ++ o ++ post) ++ [10]

def lowerStr (s : String) : Option String := (lower s.toUTF8.toList).map fun b => String.fromUTF8! ⟨b.toArray⟩

end StructSpec

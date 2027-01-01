/- Nano/Lexer/FunSpec: the DEFINITION-FORM stage of the desugaring (`FunSpec.fnDs`, part of `DsSpec.dsM`; trusted;
Testing/notes/FE_FUN.md), on the token words of the framed program.  Two things:

1. **`fn`: a def whose type has arrows and whose body is a `fun`, or which is written with equations, becomes a def with
   named parameters**, the only form the later stages and the parser read:
     `def f (a : A) : B → C → R := fun b c => e`        `def f (a : A) ( b : B ) ( c : C ) : R := e`
     `def f : B → C → R := fun (b : B) => fun _ => e`   `def f ( b : B ) ( _ : C ) : R := e`
     `def f : B → C → R | b, c => e`                    `def f ( b : B ) ( c : C ) : R := e`
     `def f : B → R | 0 => e | n => e'`                 `def f ( ## : B ) : R := match ## with | 0 => e | n => e'`
     `def f : B → C → R | 0, _ => e | _, _ => e'`       `def f ( ## : B ) ( ### : C ) : R := match ## , ### with | …`
   (`##`, `###`: names no Lean text can spell).  `fun | …` is the equation form after a `fun`; `λ` is `fun`, `↦` is the
   `=>` of a `fun`.  Lean elaborates both sides to the same term, or (one clause `| n => e`) to `have n := x; e`.
   Every arrow of the type needs its parameter: a def that returns a function is rejected, and so is a `fun` anywhere else.
   The type of a typed group `(b c : B)` must be, word for word, the type of each arrow it stands for.
   In equations a `match` or `let` may not stand in a let value or in parentheses (`flat`).
   A def `: Nat → … | …` is a fuel loop (`ParSpec.pDef`) and stays as it is.
2. **`chk`: the names in a pattern** (from `|` to `=>`, and from `let (` to `:=`) are distinct, and none is a
   constructor Lean knows without a prefix (`ctors`): Lean reads `none` in a pattern as `Option.none`. -/
import Nano.Lexer.TokSplit
namespace FunSpec
open DsSpec

/-- a word of a type: `UInt64` `(` `)` `×` `→` `Nat` `Buf` `List` `UInt8` -/
def isTy (k : UInt64) : Bool := k == 3 || k == 4 || k == 6 || k == 7 || k == 16 || k == 17 || k == 35 || k == 36 || k == 37 || k == 38 || k == 96 || k == 97 || k == 98

/-- the words after a type -/
def aft (r : List UInt64) : List UInt64 := r.dropWhile isTy

/-- one of the types before an `→` is a bare `Nat`: a fuel loop.  `s`: a type starts here -/
def hasNat : Bool → List UInt64 → Bool
  | _, [] => false
  | s, k :: r => isTy k && ((s && k == 35 && r.head? == some 17) || hasNat (k == 17) r)

/-- `fun` or `λ` -/
def isFun (k : UInt64) : Bool := k == 72 || k == 73
/-- (Tokens: 71 `↦`, 72 `fun`, 73 `λ`; others are above.)
`r`, the words after a `:`, is the type of a def written with `fun` (`:= fun`) or with equations (`|`; not a fuel loop) -/
def hdK (r : List UInt64) : Bool :=
  match aft r with
  | 9 :: k :: _ => isFun k
  | 18 :: _ => !hasNat true r
  | _ => false

/-- the type before the first `→` and the words after that `→`.  An arrow inside parentheses gives a part with an
unbalanced parenthesis, which the parser accepts nowhere: parameters that are functions are rejected -/
def tySeg : List UInt64 → Option (List UInt64 × List UInt64)
  | [] => none
  | k :: r => if k = 17 then some ([], r) else if isTy k then (tySeg r).map fun (T, r') => (k :: T, r') else none

/-- `( a : T )` -/
def bndr (a T : List UInt64) : List UInt64 := [6] ++ a ++ [8] ++ T ++ [7]
/-- `: R :=`, `R` the type at `tys` -/
def res (tys : List UInt64) : List UInt64 := [8] ++ tys.takeWhile isTy ++ [9]

/-- the words after the `:` that follows the names at the start of `ts` -/
def colon : Nat → List UInt64 → Option (List UInt64)
  | 0, _ => none
  | f + 1, ts => (splitTok ts).bind fun (a, r) =>
    if a.head? = some 14 then colon f r else if a = [8] then some r else none

/-- a clause whose patterns are all names: `a , b , … =>` -/
def row : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => a.head? == some 14 && (match r with | 19 :: _ => true | 15 :: r' => row f r' | _ => false)
    | none => false

/-- in the equations of a def (up to the next `def`) no `match` and no `let` stands in a let value or in parentheses
(`c`: how many of these are open).  Lean elaborates the clauses of equations as match alternatives, where such a value's
type is found later than in a def with named parameters: with `let v := match …;`, `if v < 5` makes 5 a `Nat` and Lean
rejects the def (the same with a pair `let` there; a plain `let` is rejected to keep the test short) -/
def flat : Nat → List UInt64 → Nat → Bool
  | 0, _, _ => false
  | f + 1, ts, c => match splitTok ts with
    | none => true
    | some (a, r) =>
      if a = [1] then true
      else if c ≠ 0 ∧ (a = MATCH ∨ a = [2]) then false
      else flat f r (if a = [9] ∨ a = [6] then c + 1 else if a = [13] ∨ a = [7] then c - 1 else c)

/-- the identifiers `##`, `###` (not Lean names): the parameters matched by equations -/
def H2 : List UInt64 := [14, 1, 35, 1, 35, 0]
def H3 : List UInt64 := [14, 1, 35, 1, 35, 1, 35, 0]

/-- the header of equations on one or two parameters, up to and with the first `|` -/
def eqns (tys : List UInt64) : Option (List UInt64) :=
  (tySeg tys).bind fun (T, t1) =>
    match tySeg t1 with
    | none => some (bndr H2 T ++ res t1 ++ MATCH ++ H2 ++ WITH ++ [18])
    | some (T', t2) =>
      if tySeg t2 = none then some (bndr H2 T ++ bndr H3 T' ++ res t2 ++ MATCH ++ H2 ++ [15] ++ H3 ++ WITH ++ [18]) else none

/-- **the rewrite**.  Mode `m`: 0 copying; 1 right after a `fun`, or at the `|` of equations; 2 after a binder; 3 in a
typed group `( a b : U )` (`e`: the words after the group, known once a name has been read; `U` must start with that
name's type and `)`); 4 in a clause of names.  `tys`: the def's type from the next parameter on. -/
def fn : Nat → Nat → List UInt64 → List UInt64 → List UInt64 → Option (List UInt64)
  | 0, _, _, _, _ => none
  | _ + 1, m, [], _, _ => if m = 0 then some [] else none
  | f + 1, m, ts, tys, e => (splitTok ts).bind fun (a, r) =>
    if m = 0 then
      if 70 < a.headD 0 ∧ a.headD 0 < 74 then none
      else if a = [8] ∧ hdK r = true then fn f 1 (if (aft r).head? = some 9 then (aft r).drop 2 else aft r) r []
      else (fn f 0 r [] []).map (a ++ ·)
    else if a.head? = some 14 then
      (tySeg tys).bind fun (T, tys') =>
        if m = 3 then
          (colon f r).bind fun U =>
            if (T ++ [7]).isPrefixOf U then (fn f 3 r tys' (U.drop (T.length + 1))).map (bndr a T ++ ·) else none
        else if m = 4 then
          (match r with
            | 15 :: r' => (fn f 4 r' tys' []).map (bndr a T ++ ·)
            | 19 :: _ => (fn f 2 r tys' []).map (bndr a T ++ ·)
            | _ => none)
        else (fn f 2 r tys' []).map (bndr a T ++ ·)
    else if m = 3 then (if a = [8] ∧ e ≠ [] then fn f 2 e tys [] else none)
    else if m = 4 then none
    else if a = [6] then fn f 3 r tys []
    else if m = 2 then
      if a = [19] ∨ a = [71] then
        if isFun (r.headD 0) then fn f 1 r.tail tys []
        else if tySeg tys = none then (fn f 0 r [] []).map (res tys ++ ·) else none
      else none
    else if a = [18] ∧ flat f r 0 = true then
      if row f r then fn f 4 r tys []
      else (eqns tys).bind fun w => (fn f 0 r [] []).map (w ++ ·)
    else none

/-- the constructors that a one-word name in a pattern stands for in Lean's core library (`rfl`, the one other
`match_pattern`, is no name for nano: `KwRes.resWords`): `none` `some` `true` `false` `isTrue` `isFalse` -/
def ctors : List (List UInt64) :=
  [[14, 1, 110, 1, 111, 1, 110, 1, 101, 0], [14, 1, 115, 1, 111, 1, 109, 1, 101, 0],
   [14, 1, 116, 1, 114, 1, 117, 1, 101, 0], [14, 1, 102, 1, 97, 1, 108, 1, 115, 1, 101, 0],
   [14, 1, 105, 1, 115, 1, 84, 1, 114, 1, 117, 1, 101, 0],
   [14, 1, 105, 1, 115, 1, 70, 1, 97, 1, 108, 1, 115, 1, 101, 0]]

/-- the token `a` occurs in `ts` before the pattern ends (`=>` or `:=`) -/
def dup : Nat → List UInt64 → List UInt64 → Bool
  | 0, _, _ => true
  | f + 1, ts, a => match splitTok ts with
    | some (b, r) => if b = [19] ∨ b = [9] then false else b == a || dup f r a
    | none => false

/-- **the scan**: 0 a malformed token, or a pattern Lean rejects; 1 no def for `fn` to rewrite and no `fun`; 2 there is one.
`z`: 1 right after `let`, 2 inside a pattern; `q`: the result so far (1 or 2) -/
def chk : Nat → List UInt64 → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _ + 1, [], _, q => q
  | f + 1, ts, z, q => match splitTok ts with
    | none => 0
    | some (a, r) =>
      if z = 2 ∧ a.head? = some 14 ∧ a ≠ WILD ∧ (a ∈ ctors ∨ dup f r a = true) then 0
      else chk f r
        (if a = [18] then 2 else if a = [2] then 1 else if a = [6] ∧ z = 1 then 2 else if a = [19] ∨ a = [9] then 0
          else if z = 2 then 2 else 0)
        (if (70 < a.headD 0 ∧ a.headD 0 < 74) ∨ (a = [8] ∧ hdK r = true) then 2 else q)

/-- **the definition-form stage**: a text with nothing to rewrite is unchanged; fewer than 2^24 words out -/
def fnDs (ts : List UInt64) : Option (List UInt64) :=
  if chk (ts.length + 1) ts 0 1 = 0 then none
  else if chk (ts.length + 1) ts 0 1 = 1 then some ts
  else (fn (ts.length + 1) 0 ts [] []).bind fun o => if o.length < 2 ^ 24 then some o else none

end FunSpec

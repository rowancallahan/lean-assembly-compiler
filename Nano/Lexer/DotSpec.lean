/- Nano/Lexer/DotSpec: the SPECIFICATION of the second desugaring stage (code `C.t162`): names with dots become one token,
and every bracket of a structure value becomes a parenthesis, so that the stages between here and the types stage
(`TypSpec.tyDs`) read `{ … }` and `⟨ … ⟩` as they read `( … )`.

  `p . x . y`      is one identifier, its characters `p.x.y`      (the lexer's layout rule D: nothing stands between them)
  `p . 1`          is `p . x` with the digit as the name (Lean's field index, 1 to 9; `TypSpec.proj` finds the field)
  `| ⟨ a , b ⟩ => e`   is `| @$ => let a := @$.1 ; let b := @$.2$ ; e`: the pattern of the only arm of a `match`, or of a def written with
                   equations.  `@$` is a name no text can write; `2$`: field 2 must be the last one (`TypSpec.proj`).  The names are
                   different ones or `_`, at most 9, and none is a constructor Lean knows (`true`, `none`, …: `FunSpec.ctors`); no pattern inside the pattern
  `{ … }`          is `( { … } )`,        `⟨ … ⟩` is `( ⟨ … ⟩ )`
  `{ p with … }`   is `( W p … } )`, W the word 104; `p` may have dots

The `.` of `UInt64.add` stays (`OpSpec.ops`), and so does one after a `)` (`PrjSpec`: `(f a).x`).  A `.` after an identifier must be followed by one.  Any other `.` starts a constructor
without its type's name: `.red` is one identifier, its characters `.red` (a space before the `.`: token 108).

  `Bool` (113) is the enum `%`, `true` (111) is `%.%t`, `false` (112) `%.%f`: names that no text can write.  `inductive % where | %f | %t` is put before a text that has
one of the three.  For the later stages `Bool` is an enum like any other; `if p then` alone is new (`DsSpec.cgo`)

  `inductive C where | red | green`   is `inductive C where red green`: no later stage meets a `|` that is no arm.  A name without its `|` is refused.
  `deriving DecidableEq` makes this `inductive C 116 red green`: `==`, `!=`, `=`, `≠` on `C`.  `deriving BEq` alone gives `inductive C 118 red green`: `==` and `!=`; Lean refuses `=` and `≠` then, and as the later
stages read `=` as `==`, such a program may have no `=` and no `≠` at all.  `Repr` and `Inhabited` are read and give nothing.  `deriving` stands nowhere else.

  `| rect (w h : T)`   is `rect ( w rect@1 h rect@2 : T )`: field 2 of the constructor `rect` is called `rect@2`, a name no text can write; the user's `h` stays only
because it may hide a type (`TypSpec.ctrF`).  At most 9 fields
  `Option T`, `none`, `some`  are the word 121 before `T`, `%o.none`, `%o.some`, and `Option UInt64` is declared in front (`OPT`), and `Bool` with it.  So no variable, field or type can have one of these names -/
import Nano.Lexer.FunSpec
namespace DotSpec
open DsSpec

/-- `true`, `false`, `Bool` (`k`) -/
def bool (k : UInt64) : List UInt64 := if k = 113 then [14, 1, 37, 0] else if k = 111 then [14, 1, 37, 1, 46, 1, 37, 1, 116, 0] else [14, 1, 37, 1, 46, 1, 37, 1, 102, 0]
/-- `inductive % where | %f | %t`, with `==` (116) -/
def BOOL : List UInt64 := [107, 14, 1, 37, 0, 116, 14, 1, 37, 1, 102, 0, 14, 1, 37, 1, 116, 0]
/-- a word from `l` to `u` occurs -/
def has (l u : UInt64) : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => (l ≤ a.headD 0 && a.headD 0 ≤ u) || has l u f r | none => false
/-- `true`, `false` or `Bool` occurs -/
abbrev hasBool : Nat → List UInt64 → Bool := has 111 113

/-! ## `Option` and constructors with fields (Testing/notes/OPTION_DESIGN.md) -/
/-- `Option`, `none`, `some` as written -/
def OPTW : List UInt64 := [14, 1, 79, 1, 112, 1, 116, 1, 105, 1, 111, 1, 110, 0]
def NONEW : List UInt64 := [14, 1, 110, 1, 111, 1, 110, 1, 101, 0]
def SOMEW : List UInt64 := [14, 1, 115, 1, 111, 1, 109, 1, 101, 0]
/-- `%o`, which no text can write: `Option` in front of a `.`; `none` is `%o.none`, `some` is `%o.some`.  Before a type `Option` is the word 121 -/
def ON : List UInt64 := [14, 1, 37, 1, 111, 0]
/-- the name `c@k`: field `k` of the constructor `c` -/
def fldN (c : List UInt64) (k : Nat) : List UInt64 := c.dropLast ++ [1, 64, 1, 48 + UInt64.ofNat k, 0]
/-- `inductive %o where | none | some (a : UInt64)`, that is `Option UInt64`; the types stage adds `Option T` next to every type `T` after it -/
def OPT : List UInt64 := [107] ++ ON ++ [106] ++ NONEW ++ SOMEW ++ [6, 14, 1, 97, 0] ++ fldN SOMEW 1 ++ [8, 3, 7]
/-- the word for a name without a dot -/
def opt (a : List UInt64) : List UInt64 :=
  if a = OPTW then [121] else if a = NONEW ∨ a = SOMEW then ON.dropLast ++ [1, 46] ++ a.tail else a

/-- a field's type in a constructor: one word or name, or `Option` and one -/
def cty (ts : List UInt64) : Option (List UInt64 × List UInt64) :=
  let one (ts : List UInt64) := (splitTok ts).bind fun (a, r) =>
    if a = [3] ∨ (a.head? = some 14 ∧ a ≠ OPTW) then some (a, r) else if a = [113] then some (bool 113, r) else none
  match splitTok ts with
  | some (a, r) => if a = OPTW then (one r).map fun (w, r') => (121 :: w, r') else one ts
  | none => none
/-- the names `a b :` of a group of the constructor `c`, field `k` first: `a c@k b c@k+1 :`; at most 9 fields -/
def cnms (c : List UInt64) : Nat → Nat → List UInt64 → Option (Nat × List UInt64 × List UInt64)
  | 0, _, _ => none
  | f + 1, k, ts => (splitTok ts).bind fun (a, r) =>
    if a = [8] then some (k, [8], r)
    else if a.head? = some 14 ∧ a ≠ WILD ∧ k ≤ 9 then (cnms c f (k + 1) r).map fun (k', w, r') => (k', a ++ fldN c k ++ w, r') else none
/-- the groups `( a b : T ) …` of the constructor `c` -/
def cgrp (c : List UInt64) : Nat → Nat → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _, _ => none
  | f + 1, k, 6 :: ts => (cnms c (f + 1) k ts).bind fun (k', w, r) => (cty r).bind fun (t, r1) => match r1 with
    | 7 :: r2 => if k' = k then none else (cgrp c f k' r2).map fun (w', r3) => ([6] ++ w ++ t ++ [7] ++ w', r3)
    | _ => none
  | _ + 1, _, ts => some ([], ts)

/-- the classes after `deriving`: `DecidableEq` 117, `BEq` 118, `Repr` 119, `Inhabited` 120, with commas.  `z`: 116 after a `DecidableEq`, 118 after a `BEq` alone, 106 after neither -/
def classes : Nat → List UInt64 → UInt64 → Option (UInt64 × List UInt64)
  | f + 1, k :: r, z =>
    if 117 ≤ k ∧ k ≤ 120 then
      let z' := if k = 117 then 116 else if k = 118 ∧ z ≠ 116 then 118 else z
      match r with
      | 15 :: r1 => classes f r1 z'
      | _ => some (z', r)
    else none
  | _, _, _ => none
/-- the end of an enum: `deriving` and its classes, or nothing -/
def derive (ts : List UInt64) : Option (UInt64 × List UInt64) :=
  match ts with
  | 116 :: r => classes (r.length + 1) r 106
  | _ => some (106, ts)

/-- a type whose constructors have fields (`w`, from `bars`: a `(`) may have no `deriving` (`r`: the text after the constructors).  Lean wants an instance for the type of every field, and nano
has no use for the class: it knows no `==` on such a type -/
def drops (r w : List UInt64) : Prop := r.head? = some 116 ∧ has 6 6 (w.length + 1) w = true
instance (r w : List UInt64) : Decidable (drops r w) := inferInstanceAs (Decidable (_ ∧ _))

/-- the name `@$`, without its closing 0 -/
def PV : List UInt64 := [14, 1, 64, 1, 36]
/-- `let x := @$.k ;`, with `last`: `let x := @$.k$ ;` -/
def plet (k : Nat) (last : Bool) (x : List UInt64) : List UInt64 :=
  [2] ++ x ++ [9] ++ PV ++ [1, 46, 1, 48 + UInt64.ofNat k] ++ (if last then [1, 36] else []) ++ [0, 13]
/-- the names `a , b , … ⟩ =>` of the fields from `k` on (`xs`: the names before them): their `let`s and the words after the `=>` -/
def pat : Nat → Nat → List (List UInt64) → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _, _, _ => none
  | f + 1, k, xs, ts => (splitTok ts).bind fun (x, r) =>
    if x.head? ≠ some 14 ∨ 9 < k ∨ (x ≠ WILD ∧ x ∈ xs) ∨ x ∈ FunSpec.ctors then none else
    match r with
    | 15 :: r1 => (pat f (k + 1) (xs ++ [x]) r1).map fun (w, r2) => (plet k false x ++ w, r2)
    | 103 :: 19 :: r1 => some (plet k true x, r1)
    | _ => none

/-- a number after a `.` becomes a name of one digit; a pattern `⟨ a , b ⟩` becomes `let`s -/
def dig : Nat → List UInt64 → Option (List UInt64)
  | 0, _ => none
  | f + 1, ts =>
    if ts = [] then some [] else (splitTok ts).bind fun (a, r) =>
      if a = [55] ∧ r.head? = some 5 then
        let b := r.getD 1 0
        if 1 ≤ b ∧ b ≤ 9 ∧ (r.drop 2).take 7 = [0, 0, 0, 0, 0, 0, 0] then (dig f (r.drop 9)).map ([55, 14, 1, 48 + b, 0] ++ ·) else none
      else if a = [18] ∧ r.head? = some 102 then
        (pat (r.length + 1) 1 [] r.tail).bind fun (w, r1) => (dig f r1).map ([18] ++ PV ++ [0, 19] ++ w ++ ·)
      else (dig f r).map (a ++ ·)

/-- a name with its dots, then `with` -/
def isWith : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => a.head? == some 14 &&
        (if r.head? = some 55 then isWith f r.tail else (match splitTok r with | some (b, _) => b == WITH | none => false))
    | none => false

/-- `| red | rect (w h : T) …`: the constructors with their fields, one after the other, and the rest -/
def bars : Nat → List UInt64 → Option (List UInt64 × List UInt64)
  | f + 1, 18 :: ts => (splitTok ts).bind fun (a, r) => if a.head? ≠ some 14 then none else
      (cgrp a (r.length + 1) 1 r).bind fun (w, r1) => (bars f r1).map fun (w', r2) => (a ++ w ++ w', r2)
  | _, ts => some ([], ts)

/-- the rewrite.  `c`: a name continues after its `.`; `w`: in the name after a `{`, and a `with` follows it -/
def go : Nat → List UInt64 → Bool → Bool → Option (List UInt64)
  | 0, _, _, _ => none
  | f + 1, ts, c, w =>
    if ts = [] then (if c || w then none else some [])
    else (splitTok ts).bind fun (a, r) =>
      if a.head? = some 14 then
        if r.head? = some 55 then (go f r.tail true w).map ((if c then a.tail else if a = OPTW then ON else a).dropLast ++ [1, 46] ++ ·)
        else (if w then (splitTok r).map (·.2) else some r).bind fun r' =>
          (go f r' false false).map ((if c then a.tail else opt a) ++ ·)
      else if c || w then none
      else if a = [107] then (splitTok r).bind fun (n, r1) =>
        (bars (r.length + 1) (if r1.head? = some 106 then r1.tail else r1)).bind fun (w', r2) =>
        (derive r2).bind fun (z, r3) =>
        if n.head? = some 14 ∧ (r3 = [] ∨ DsSpec.first r3 = true) ∧ ¬ drops r2 w' then (go f r3 false false).map ([107] ++ n ++ [z] ++ w' ++ ·) else none
      else if a = [55] ∨ a = [108] then (go f r true false).map ([14, 1, 46] ++ ·)
      else if (a = [3] ∨ a = [7]) ∧ r.head? = some 55 then (go f r.tail false false).map (a ++ [55] ++ ·)
      else if r.head? = some 55 ∧ (a.head? = some 5 ∨ a = [31] ∨ a = [101] ∨ a = [103] ∨ 111 ≤ a.headD 0) then none
      else if 116 ≤ a.headD 0 ∧ a ≠ [135] then none
      else if 111 ≤ a.headD 0 ∧ a.headD 0 ≤ 113 then (go f r false false).map (bool (a.headD 0) ++ ·)
      else if a = [100] then
        (go f r false (isWith (r.length + 1) r)).map ([6, if isWith (r.length + 1) r then 104 else 100] ++ ·)
      else if a = [102] then (go f r false false).map ([6, 102] ++ ·)
      else if a = [101] ∨ a = [103] then (go f r false false).map (a ++ [7] ++ ·)
      else (go f r false false).map (a ++ ·)

/-- `Option`, `none` or `some` occurs -/
def hasOpt : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => a == OPTW || a == NONEW || a == SOMEW || hasOpt f r | none => false

/-- **the stage**: fewer than 2^24 words out; no `=`, `≠` next to an enum that derives `BEq` alone -/
def dots (ts : List UInt64) : Option (List UInt64) :=
  (dig (ts.length + 1) ts).bind fun ts => (go (ts.length + 1) ts false false).bind fun o =>
    let o' := if hasOpt (ts.length + 1) ts then OPT ++ BOOL ++ o else if hasBool (ts.length + 1) ts then BOOL ++ o else o
    if o'.length < 2 ^ 24 ∧ ¬ (has 118 118 (o'.length + 1) o' = true ∧ (has 79 79 (o'.length + 1) o' = true ∨ has 83 83 (o'.length + 1) o' = true)) then some o' else none

end DotSpec

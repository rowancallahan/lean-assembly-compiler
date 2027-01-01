/- Nano/Lexer/FrmSpec: the SPECIFICATION of a desugaring stage right behind the frame: `deriving` behind a type with fields.

  `structure P where a : T … deriving DecidableEq, Repr`   is   `structure P where a : T …`

The same for an `inductive` whose constructors have fields.  Nano has no use for the classes there: it knows no `==` on such a type.  But Lean makes an instance from the instances of the
fields' types, and refuses the program if one is missing.  So every type of the user's in the declaration must have the classes too; `DecidableEq` serves for `BEq` (Lean derives one from the other).
Types of Lean's own that nano knows have all four.  The four are `DecidableEq`, `BEq`, `Repr`, `Inhabited`; every other class is refused (`DotSpec.dots`).
An enum keeps its `deriving`: `DotSpec` reads it, for `==`.  A text without `deriving` is not touched.  Rules and tests: Testing/notes/FORMS.md, 3 -/
import Nano.Lexer.FunSpec
namespace FrmSpec
open DsSpec

/-- a class as bits: 1 `DecidableEq` (and with it 2), 2 `BEq`, 4 `Repr`, 8 `Inhabited`.  The same bits are what the fields' types must have -/
def gives (k : UInt64) : UInt64 := if k = 117 then 3 else if k = 118 then 2 else if k = 119 then 4 else if k = 120 then 8 else 0
/-- the classes behind `deriving`, with commas: their bits and the rest -/
def classes : Nat → List UInt64 → UInt64 → Option (UInt64 × List UInt64)
  | f + 1, k :: r, g =>
    if gives k = 0 then none else
    match r with
    | 15 :: r1 => classes f r1 (g ||| gives k)
    | _ => some (g ||| gives k, r)
  | _, _, _ => none
/-- the words of a declaration up to its `deriving` (116), the next declaration (`first`) or the end, and the rest -/
def body : Nat → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _ => none
  | f + 1, ts => if ts = [] ∨ ts.head? = some 116 ∨ first ts = true then some ([], ts) else
    (splitTok ts).bind fun (a, r) => (body f r).map fun (w, r') => (a ++ w, r')
/-- every name in `ts` that is a type of `E` (name, the bits of its classes) has all bits of `m` -/
def all (E : List (List UInt64 × UInt64)) (m : UInt64) : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => if ts = [] then true else match splitTok ts with
    | some (a, r) => E.all (fun (n, g) => n != a || g &&& m == m) && all E m f r
    | none => false
/-- a `(` occurs: a constructor has fields -/
def paren : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => a == [6] || paren f r | none => false

/-- the types so far are in `E` -/
def go : Nat → List (List UInt64 × UInt64) → List UInt64 → Option (List UInt64)
  | 0, _, _ => none
  | f + 1, E, ts =>
    if ts = [] then some [] else (splitTok ts).bind fun (a, r) =>
      if a = [105] ∨ a = [107] then
        (splitTok r).bind fun (n, r1) => (body (r1.length + 1) r1).bind fun (w, r2) =>
        if r2.head? = some 116 then
          (classes r2.length r2.tail 0).bind fun (g, r3) =>
          if ¬ (r3 = [] ∨ first r3 = true) then none
          else if a = [107] ∧ paren (w.length + 1) w = false then (go f ((n, g) :: E) r3).map (a ++ n ++ w ++ r2.take (r2.length - r3.length) ++ ·)
          else if all E g (w.length + 1) w = true then (go f ((n, g) :: E) r3).map (a ++ n ++ w ++ ·) else none
        else (go f ((n, 0) :: E) r2).map (a ++ n ++ w ++ ·)
      else (go f E r).map (a ++ ·)

/-- `deriving` occurs -/
def has : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => a == [116] || has f r | none => false
/-- **the stage** -/
def frm (ts : List UInt64) : Option (List UInt64) := if has (ts.length + 1) ts then go (ts.length + 1) [] ts else some ts
end FrmSpec

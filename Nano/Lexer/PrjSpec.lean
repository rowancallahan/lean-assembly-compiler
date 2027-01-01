/- Nano/Lexer/PrjSpec: the SPECIFICATION of the projection stage (code `C.t273`; trusted): `( f a ) . x`.  It runs right after the
names with dots (`DotSpec.dots`).

  `( E ) . x`                        is `( @T@x ( E ) )`, a call of the def `@T@x` (no text can write an `@`)
  `structure T where … x : U …`      is followed by `def @T@x ( $ : T ) : U := $.x` for each of its fields

T is read off the start of E: E is `f …` with a def `f` whose type ends with T, or `T.mk …`.  THIS IS ONLY A GUESS: the def `@T@x` takes
a T, and the types stage (`TypSpec`) refuses an argument of any other type.  So where the result is accepted, E has the type T, and
Lean's `(E).x` is `T.x E`.  Stricter than Lean: one field, by its name; nothing but `f …` or `T.mk …` in the parentheses.
A text without `) .` is unchanged. -/
import Nano.Lexer.TypSpec
namespace PrjSpec
open DsSpec TypSpec

/-- no `) .` -/
def noPrj : Nat → W → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => !(a == [7] && r.head? == some 55) && noPrj f r

/-- the words after the `)` that closes the innermost of `d + 1` open `(` -/
def close : Nat → W → Nat → Option W
  | 0, _, _ => none
  | f + 1, ts, d => (splitTok ts).bind fun (a, r) =>
    if a = [6] then close f r (d + 1) else if a = [7] then (if d = 0 then some r else close f r (d - 1)) else close f r d

/-- the first piece of a name -/
def base (n : W) : W := (pieces n.tail).headD []

/-- the words after the first `def n` -/
def aft (n : W) : Nat → W → Option W
  | 0, _ => none
  | f + 1, ts => (splitTok ts).bind fun (a, r) =>
    match (if a = [1] then name r else none) with
    | some (m, r1) => if m = n then some r1 else aft n f r
    | none => aft n f r

/-- the token before the first `:=` or `|` (`l`: the one before `ts`): in a def's header the last token of its type -/
def lastTy : Nat → W → W → Option W
  | 0, _, _ => none
  | f + 1, l, ts => (splitTok ts).bind fun (a, r) => if a = [9] ∨ a = [18] then some l else lastTy f a r

/-- a name whose first piece is T, from the words `r` after the `(`; `tx`: the whole text -/
def guess (tx r : W) : Option W :=
  (name r).bind fun (n, _) => match pieces n.tail with
    | [_] => ((aft n (tx.length + 1) tx).bind (lastTy (tx.length + 1) [])).bind fun a => if a.head? = some 14 then some a else none
    | _ => some n

/-- the name `@T@x`, T the first piece of `n` -/
def pn (n x : W) : W := [14, 1, 64] ++ ((base n).drop 1).dropLast ++ [1, 64] ++ x.drop 1
/-- `def @T@x ( $ : T ) : U := $.x` -/
def pdef (T x U : W) : W := [1] ++ pn T x ++ [6, 14, 1, 36, 0, 8] ++ T ++ [7, 8] ++ U ++ [9, 14, 1, 36, 1, 46] ++ x.drop 1

/-- a field's type: one word or name, or two: `List UInt8`, `Option T` -/
def fty (ts : W) : Option (W × W) :=
  (splitTok ts).bind fun (a, r) => if a = [37] ∨ a = [121] ∨ a = [97] then (splitTok r).map fun (b, r1) => (a ++ b, r1) else some (a, r)
/-- the fields `x : U` of a declaration: their words, their defs, the rest -/
def flds (T : W) : Nat → W → W × W × W
  | 0, ts => ([], [], ts)
  | f + 1, ts => match name ts with
    | some (x, 8 :: r) => (match fty r with
        | some (U, r1) => let (w, d, r2) := flds T f r1; (x ++ [8] ++ U ++ w, pdef T x U ++ d, r2)
        | none => ([], [], ts))
    | _ => ([], [], ts)

/-- `toUInt8` -/
def U8 : W := [14, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 56, 0]
def U32 : W := [14, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 51, 1, 50, 0]
def U64 : W := [14, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 54, 1, 52, 0]
/-- the rewrite of a text `tx` -/
def go (tx : W) : Nat → W → Option W
  | 0, _ => none
  | f + 1, ts =>
    if ts = [] then some [] else (splitTok ts).bind fun (a, r) =>
      if a = [7] ∧ r.head? = some 55 then (name r.tail).bind fun (_, r1) => (go tx f r1).map ([7, 7] ++ ·)
      else if a = [6] then
        match close (r.length + 1) r 0 with
        | some (55 :: r1) => (name r1).bind fun (x, _) => if x = U8 then (go tx f r).map ([6, 14, 1, 37, 1, 99, 0, 6] ++ ·) else if x = U64 then (go tx f r).map ([6, 14, 1, 37, 1, 54, 1, 52, 0, 6] ++ ·) else if x = U32 then (go tx f r).map ([6, 14, 1, 37, 1, 51, 1, 50, 0, 6] ++ ·) else (guess tx r).bind fun T => (go tx f r).map ([6] ++ pn T x ++ [6] ++ ·)
        | _ => (go tx f r).map (6 :: ·)
      else if a = [STR] then
        match name r with
        | some (T, 106 :: r1) => let (w, d, r2) := flds T (r1.length + 1) r1; (go tx f r2).map ([STR] ++ T ++ [106] ++ w ++ d ++ ·)
        | _ => none
      else (go tx f r).map (a ++ ·)

/-- **the stage**: fewer than 2^24 words out -/
def prj (ts : W) : Option W :=
  if noPrj (ts.length + 1) ts then some ts
  else (go ts (ts.length + 1) ts).bind fun o => if o.length < 2 ^ 24 then some o else none

end PrjSpec

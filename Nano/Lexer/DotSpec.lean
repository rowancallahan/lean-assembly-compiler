/- Nano/Lexer/DotSpec: the SPECIFICATION of the second desugaring stage (code `C.t162`): names with dots become one token,
and every bracket of a structure value becomes a parenthesis, so that the stages between here and the types stage
(`TypSpec.tyDs`) read `{ … }` and `⟨ … ⟩` as they read `( … )`.

  `p . x . y`      is one identifier, its characters `p.x.y`      (the lexer's layout rule D: nothing stands between them)
  `p . 1`          is `p . x` with the digit as the name (Lean's field index, 1 to 9; `TypSpec.proj` finds the field)
  `| ⟨ a , b ⟩ => e`   is `| @$ => let a := @$.1 ; let b := @$.2$ ; e`: the pattern of the only arm of a `match`, or of a def written with
                   equations.  `@$` is a name no text can write; `2$`: field 2 must be the last one (`TypSpec.proj`).  The names are
                   different ones or `_`, at most 9; no pattern inside the pattern
  `; ; . red`      is the name `.red` (the lexer writes `; ;` before a `.` with nothing before it: `LaySpec`, DL)
  `{ … }`          is `( { … } )`,        `⟨ … ⟩` is `( ⟨ … ⟩ )`
  `{ p with … }`   is `( W p … } )`, W the word 104; `p` may have dots

A `.` after a token that is no identifier stays (`UInt64.add`: `OpSpec.ops`).  A `.` after an identifier must be followed by one. -/
import Nano.Lexer.TokSplit
namespace DotSpec
open DsSpec

/-- the name `@$`, without its closing 0 -/
def PV : List UInt64 := [14, 1, 64, 1, 36]
/-- `let x := @$.k ;`, with `last`: `let x := @$.k$ ;` -/
def plet (k : Nat) (last : Bool) (x : List UInt64) : List UInt64 :=
  [2] ++ x ++ [9] ++ PV ++ [1, 46, 1, 48 + UInt64.ofNat k] ++ (if last then [1, 36] else []) ++ [0, 13]
/-- the names `a , b , … ⟩ =>` of the fields from `k` on (`xs`: the names before them): their `let`s and the words after the `=>` -/
def pat : Nat → Nat → List (List UInt64) → List UInt64 → Option (List UInt64 × List UInt64)
  | 0, _, _, _ => none
  | f + 1, k, xs, ts => (splitTok ts).bind fun (x, r) =>
    if x.head? ≠ some 14 ∨ 9 < k ∨ (x ≠ WILD ∧ x ∈ xs) then none else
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
      else if a = [13] ∧ r.take 3 = [13, 55, 14] then (dig f (r.drop 3)).map ([14, 1, 46] ++ ·)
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

/-- the rewrite.  `c`: a name continues after its `.`; `w`: in the name after a `{`, and a `with` follows it -/
def go : Nat → List UInt64 → Bool → Bool → Option (List UInt64)
  | 0, _, _, _ => none
  | f + 1, ts, c, w =>
    if ts = [] then (if c || w then none else some [])
    else (splitTok ts).bind fun (a, r) =>
      if a.head? = some 14 then
        if r.head? = some 55 then (go f r.tail true w).map ((if c then a.tail else a).dropLast ++ [1, 46] ++ ·)
        else (if w then (splitTok r).map (·.2) else some r).bind fun r' =>
          (go f r' false false).map ((if c then a.tail else a) ++ ·)
      else if c || w then none
      else if a = [100] then
        (go f r false (isWith (r.length + 1) r)).map ([6, if isWith (r.length + 1) r then 104 else 100] ++ ·)
      else if a = [102] then (go f r false false).map ([6, 102] ++ ·)
      else if a = [101] ∨ a = [103] then (go f r false false).map (a ++ [7] ++ ·)
      else (go f r false false).map (a ++ ·)

/-- **the stage**: fewer than 2^24 words out -/
def dots (ts : List UInt64) : Option (List UInt64) :=
  ((dig (ts.length + 1) ts).bind fun ts => go (ts.length + 1) ts false false).bind fun o => if o.length < 2 ^ 24 then some o else none

end DotSpec

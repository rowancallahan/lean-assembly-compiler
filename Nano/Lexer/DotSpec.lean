/- Nano/Lexer/DotSpec: the SPECIFICATION of the second desugaring stage (code `C.t162`): names with dots become one token,
and every bracket of a structure value becomes a parenthesis, so that the stages between here and the types stage
(`TypSpec.tyDs`) read `{ … }` and `⟨ … ⟩` as they read `( … )`.

  `p . x . y`      is one identifier, its characters `p.x.y`      (the lexer's layout rule D: nothing stands between them)
  `{ … }`          is `( { … } )`,        `⟨ … ⟩` is `( ⟨ … ⟩ )`
  `{ p with … }`   is `( W p … } )`, W the word 104; `p` may have dots

The `.` of `UInt64.add` stays (`OpSpec.ops`).  A `.` after an identifier must be followed by one.  Any other `.` starts a constructor
without its type's name: `.red` is one identifier, its characters `.red` (a space before the `.`: token 108).

  `Bool` (113) is the enum `#`, `true` (111) is `#.#t`, `false` (112) `#.#f`: names that no text can write.  `inductive # where | #f | #t` is put before a text that has
one of the three.  For the later stages `Bool` is an enum like any other; `if p then` alone is new (`DsSpec.cgo`)

  `inductive C where | red | green`   is `inductive C where red green`: no later stage meets a `|` that is no arm.  A name without its `|` is refused -/
import Nano.Lexer.TokSplit
namespace DotSpec
open DsSpec

/-- `true`, `false`, `Bool` (`k`) -/
def bool (k : UInt64) : List UInt64 := if k = 113 then [14, 1, 35, 0] else if k = 111 then [14, 1, 35, 1, 46, 1, 35, 1, 116, 0] else [14, 1, 35, 1, 46, 1, 35, 1, 102, 0]
/-- `inductive # where | #f | #t` -/
def BOOL : List UInt64 := [107, 14, 1, 35, 0, 106, 14, 1, 35, 1, 102, 0, 14, 1, 35, 1, 116, 0]
/-- `true`, `false` or `Bool` occurs -/
def hasBool : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => (111 ≤ a.headD 0 && a.headD 0 ≤ 113) || hasBool f r | none => false

/-- a name with its dots, then `with` -/
def isWith : Nat → List UInt64 → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with
    | some (a, r) => a.head? == some 14 &&
        (if r.head? = some 55 then isWith f r.tail else (match splitTok r with | some (b, _) => b == WITH | none => false))
    | none => false

/-- `| red | green …`: the names, one after the other, and the rest -/
def bars : Nat → List UInt64 → List UInt64 × List UInt64
  | f + 1, 18 :: ts => match splitTok ts with
    | some (a, r) => if a.head? = some 14 then (a ++ (bars f r).1, (bars f r).2) else ([], 18 :: ts)
    | none => ([], 18 :: ts)
  | _, ts => ([], ts)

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
      else if a = [107] then (splitTok r).bind fun (n, r1) =>
        let (w', r2) := bars (r.length + 1) (if r1.head? = some 106 then r1.tail else r1)
        if n.head? = some 14 ∧ r2.head? ≠ some 14 then (go f r2 false false).map ([107] ++ n ++ [106] ++ w' ++ ·) else none
      else if a = [55] ∨ a = [108] then (go f r true false).map ([14, 1, 46] ++ ·)
      else if a = [3] ∧ r.head? = some 55 then (go f r.tail false false).map ([3, 55] ++ ·)
      else if r.head? = some 55 ∧ (a.head? = some 5 ∨ a = [7] ∨ a = [31] ∨ a = [101] ∨ a = [103] ∨ 111 ≤ a.headD 0) then none
      else if 111 ≤ a.headD 0 ∧ a.headD 0 ≤ 113 then (go f r false false).map (bool (a.headD 0) ++ ·)
      else if a = [100] then
        (go f r false (isWith (r.length + 1) r)).map ([6, if isWith (r.length + 1) r then 104 else 100] ++ ·)
      else if a = [102] then (go f r false false).map ([6, 102] ++ ·)
      else if a = [101] ∨ a = [103] then (go f r false false).map (a ++ [7] ++ ·)
      else (go f r false false).map (a ++ ·)

/-- **the stage**: fewer than 2^24 words out -/
def dots (ts : List UInt64) : Option (List UInt64) :=
  (go (ts.length + 1) ts false false).bind fun o =>
    let o' := if hasBool (ts.length + 1) ts then BOOL ++ o else o
    if o'.length < 2 ^ 24 then some o' else none

end DotSpec

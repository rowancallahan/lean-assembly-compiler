/- Nano/Lexer/EnumSpec: the SPECIFICATION of the enum stage (code `C.t299`; trusted).  It runs right after the names with dots
(`DotSpec.dots`), which also makes one name of a `.red` (its first character is the dot), and before every other stage.

  `inductive C where | red | blu`     is a structure with one field `@e`, and defs:
        `structure C where @e : UInt64`      `def @C@ ( $ : C ) : UInt64 := $.@e`      `def @C@red : C := C.mk 0`      `def @C@blu : C := C.mk 1`
  `C.red`                             is `@C@red`
  `match E with | .red => a | C.blu => b`      is `let @m := E ; match @C@ @m with | 0 => a | _ => b`

So a value of C is the place of its constructor in the declaration, and C is a type of its own for the types stage (`TypSpec`), which
finds every mix-up of two enums, or of an enum and a number.  `.red` alone stays a name; the types stage gives it the type expected
there, and refuses it where none is (the value of `let @m := …` is such a place: Lean does not know the type of a scrutinee either).

The enum of a `match` is guessed from its arms (`guess`); if that is wrong, the types stage refuses the text, because `@C@` takes a C.
No name with an `@` can be written in a text.  The user cannot build or open a C as a structure: `C.mk` is no constructor here, and the types stage
refuses `⟨ 3 ⟩` and `c.1` for a structure whose field starts with `@`.
Stricter than Lean: if two enums share a constructor, an arm may have to say `C.red`; at most 255 constructors, none with an argument; one scrutinee; no constructor as the pattern of a def's equation. -/
import Nano.Lexer.PrjSpec
namespace EnumSpec
open DsSpec TypSpec PrjSpec

def IND : UInt64 := 107   -- `inductive`

/-- an enum: its name and its constructors -/
abbrev En := W × List W

/-- the variable `@m` -/
def MV : W := [14, 1, 64, 1, 109, 0]
/-- the number `i` -/
def num (i : Nat) : W := [5, UInt64.ofNat i, 0, 0, 0, 0, 0, 0, 0]

/-- a name with a dot, a `.red` among them -/
def dotted (n : W) : Bool := (pieces n.tail).length != 1

/-- a text for this stage: it has an `inductive`, or a name that starts with a dot -/
def noEnum : Nat → W → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => !(a == [IND]) && !(a.take 3 == [14, 1, 46]) && noEnum f r

/-- the place of the constructor `.x` or `C.x` of the enum `e` -/
def ix (e : En) (p : W) : Option Nat :=
  match pieces p.tail with
  | [c, x] => if c = [14, 0] ∨ c = e.1 then e.2.findIdx? (· == x) else none
  | _ => none

/-- **is a `match` one on the enum `e`?**  From the words after the `match`: the length of the text from the `|` of its last arm on, or none.  Its arms must be as Lean
wants them: every constructor once; or some of them, then `_` or a variable alone in the last arm.
`xs`: the places of the constructors tested, their number stands for `_`; `l`: the length at the last arm so far.  `d`: open `(`.  `q`: open `let`s.
`b`: 2 before the `with`, 1 in the arms of another `match` that stands in one of its arms without a `(` (they are the rest).  `h`: the next `|` starts an arm.
The arms end at a `)` or `;` of something opened before, at the next declaration, or with the text -/
def scan (e : En) : Nat → W → Nat → Nat → Nat → Bool → List Nat → Nat → Option Nat
  | 0, _, _, _, _, _, _, _ => none
  | f + 1, ts, d, q, b, h, xs, l =>
    let fin := if xs.length = e.2.length ∨ (e.2.length ∈ xs ∧ xs.length < e.2.length) then some l else none
    if ts = [] then fin else (splitTok ts).bind fun (a, r) =>
      if a = [1] ∨ a = [STR] ∨ a = [IND] then fin
      else if a = [6] then scan e f r (d + 1) q b h xs l
      else if a = [7] then (if d = 0 then fin else scan e f r (d - 1) q b h xs l)
      else if d ≠ 0 then scan e f r d q b h xs l
      else if a = [2] then scan e f r d (q + 1) b h xs l
      else if a = [13] then (if q = 0 then fin else scan e f r d (q - 1) b h xs l)
      else if q ≠ 0 then scan e f r d q b h xs l
      else if a = MATCH then (if b = 2 then none else scan e f r d q 1 h xs l)
      else if a = WITH ∧ b = 2 then scan e f r d q 0 h xs l
      else if a = [18] ∧ b = 0 then (name r).bind fun (x, r1) =>
        let k := r1.headD 0
        (if dotted x then ix e x else if xs ≠ [] ∧ h = true ∧ k = 19 then some e.2.length else none).bind fun i =>
          if (k = 18 ∨ k = 19) ∧ i ∉ xs ∧ e.2.length ∉ xs then scan e f r1 d q b false (xs ++ [i]) (if h then ts.length else l) else none
      else scan e f r d q b (h || a == [19]) xs l

/-- **the enum of a `match`**, from the words after it, and the length of the text from the `|` of its last arm on; none: another `match`.  THE ENUM IS A GUESS: the
last one declared whose constructors fit the arms.  If it is wrong, the types stage refuses the text -/
def guess (es : List En) (ts : W) : Option (En × Nat) := es.findSome? fun e => (scan e (ts.length + 1) ts 0 0 2 true [] 0).map fun l => (e, l)

/-- the constructors `| x | y …` -/
def ctors : Nat → W → List W × W
  | 0, ts => ([], ts)
  | f + 1, ts => match ts with
    | 18 :: r => (match name r with
        | some (x, r1) => let (xs, r2) := ctors f r1; (x :: xs, r2)
        | none => ([], ts))
    | _ => ([], ts)

/-- names that Lean itself defines for every inductive type: it refuses a constructor with such a name.  All but `mk` of `badFld`, and `ctorElim`, `ctorElimType` -/
def badCtor : List W := badFld.tail ++
  [[14, 1, 99, 1, 116, 1, 111, 1, 114, 1, 69, 1, 108, 1, 105, 1, 109, 0], [14, 1, 99, 1, 116, 1, 111, 1, 114, 1, 69, 1, 108, 1, 105, 1, 109, 1, 84, 1, 121, 1, 112, 1, 101, 0]]

/-- the enum's structure and defs -/
def decl (C : W) (xs : List W) : W :=
  [STR] ++ C ++ [WHE, 14, 1, 64, 1, 101, 0, 8, 3] ++
  [1] ++ pn C [14, 0] ++ [6, 14, 1, 36, 0, 8] ++ C ++ [7, 8, 3, 9, 14, 1, 36, 1, 46, 1, 64, 1, 101, 0] ++
  (xs.zipIdx.flatMap fun (x, i) => [1] ++ pn C x ++ [8] ++ C ++ [9] ++ C.dropLast ++ [1, 46] ++ MK.tail ++ num i)

/-- what is open: a `(`, a `let`, a `match` before its `with`, and one after it, with the enum and the last arm if it is one on an enum -/
inductive Fr
  | par | lt | mw (e : Option (En × Nat)) | mat (e : Option (En × Nat))

def isPar : Fr → Bool | .par => true | _ => false
def isLt : Fr → Bool | .lt => true | _ => false

/-- **the rewrite**.  `es`: the enums so far, the last one first; `s`: what is open, innermost first; `p`: 1 in the patterns of an arm of another `match` or of a
def, 2 in those of the last arm of an enum's `match`: they are dropped, the arm is `| _ =>` -/
def go : Nat → W → List En → List Fr → Nat → Option W
  | 0, _, _, _, _ => none
  | f + 1, ts, es, s, p =>
    if ts = [] then some [] else (splitTok ts).bind fun (a, r) =>
      if p = 2 ∧ a ≠ [19] then go f r es s p
      else if a = [IND] then (name r).bind fun (C, r1) =>
        let (xs, r2) := ctors (r1.length + 1) (if r1.head? = some WHE then r1.tail else r1)
        if dotted C ∨ xs = [] ∨ 255 < xs.length ∨ ¬ xs.Nodup ∨ xs.any (fun x => dotted x || badCtor.contains x) then none
        else (go f r2 ((C, xs) :: es) [] 0).map (decl C xs ++ ·)
      else if a = [1] ∨ a = [STR] then (go f r es [] 0).map (a ++ ·)
      else if a = [6] then (go f r es (.par :: s) p).map (a ++ ·)
      else if a = [7] then (go f r es (s.dropWhile (!isPar ·)).tail p).map (a ++ ·)
      else if a = [2] then (go f r es (.lt :: s) p).map (a ++ ·)
      else if a = [13] then (go f r es (s.dropWhile (!isLt ·)).tail p).map (a ++ ·)
      else if a = [19] then (go f r es s 0).map (a ++ ·)
      else if a = MATCH then
        let e := guess es r
        (go f r es (.mw e :: s) p).map ((if e.isSome then [2] ++ MV ++ [9] else a) ++ ·)
      else if a = WITH then
        match s with
        | .mw e :: s1 => (go f r es (.mat e :: s1) p).map ((match e with | some (e, _) => [13] ++ MATCH ++ pn e.1 [14, 0] ++ MV | none => []) ++ a ++ ·)
        | _ => none
      else if a = [18] then
        match s with
        | .mat (some (e, l)) :: _ => (name r).bind fun (x, r1) =>
          if ts.length ≠ l then (ix e x).bind fun i => (go f r1 es s p).map ([18] ++ num i ++ ·)
          else if dotted x ∨ x = WILD then (go f r1 es s 2).map ([18] ++ WILD ++ ·)
          else (go f r1.tail es s p).map ([18] ++ WILD ++ [19, 2] ++ x ++ [9] ++ MV ++ [13] ++ ·)
        | _ => (go f r es s 1).map (a ++ ·)
      else if a.head? = some 14 ∧ dotted a then
        if p = 1 then none else
        match es.find? (fun e => (pieces a.tail).head? = some e.1) with
        | some e => if (ix e a).isSome then (go f r es s p).map (pn e.1 ([14] ++ (((pieces a.tail).getD 1 []).drop 1)) ++ ·) else none
        | none => (go f r es s p).map (a ++ ·)
      else (go f r es s p).map (a ++ ·)

/-- **the stage**: fewer than 2^24 words out -/
def enums (ts : W) : Option W :=
  if noEnum (ts.length + 1) ts then some ts
  else (go (ts.length + 1) ts [] [] 0).bind fun o => if o.length < 2 ^ 24 then some o else none

end EnumSpec

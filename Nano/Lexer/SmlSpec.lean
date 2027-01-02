/- Nano/Lexer/SmlSpec: SMALL FORMS (Testing/notes/ARRAYS.md, step 1), the first stage behind the frame: four spellings of Lean become forms that nano reads already.
1. `(x : @& T)`  is `(x : T)`: `@&` says how compiled Lean passes the argument, not what the program means.
2. `def f (a b : A) : (n : Nat) → (c d : C) → R | P => S ..`  is `def f : A → A → Nat → C → C → R | a, b, P => S ..`; the groups in front of the `:` are moved only for a
   fuel loop (a bare `Nat` among the arrows); without one `FunSpec` reads them itself.
3. `let (a, b, c) := E; S`  is  `let (a, %u) := E; let (b, c) := %u; S`.
4. `let c := E; S`, `E` a comparison, no `&&` or `||` around it (then it is a `Bool` in Lean, and nano reads it as before): in Lean `c` is a PROPOSITION, not a `Bool`.  It is `let c : Bool := E; S` if `c` stands in `S` only in `if c then`, `c && b`, `c || b`, `!c`; else the text is refused,
   since a proposition can do less than a `Bool`: `match c with | true => ..` is an error in Lean, also behind `let d := c`.  (`c && b`, `c == true`, `f c` are not: Lean puts a `decide` there.)
5. `min k (E)`  is  `(let %h := E; min k %h)`, the same for the first operand (`%g`) and for `max`: `OpSpec` copies its operands and so takes only single words. -/
import Nano.Lexer.FunSpec
import Nano.Lexer.OpSpec
namespace SmlSpec
open DsSpec FunSpec

abbrev W := List UInt64
/-- `%u`: a name that no text can write -/
def U : W := [14, 1, 37, 1, 117, 0]
def LET : UInt64 := 2


/-- the tokens of a text -/
def toks : Nat → W → Option (List W)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, ts => (splitTok ts).bind fun (a, r) => (toks f r).map (a :: ·)
/-- the part up to the first token that is one of `ks` outside parentheses, and the rest -/
def upTo (ks : List W) : List W → Nat → List W × List W
  | [], _ => ([], [])
  | a :: r, d => if d = 0 ∧ (ks.contains a ∨ a = [7]) then ([], a :: r)
    else let (w, r') := upTo ks r (if a = [6] ∨ a = [30] then d + 1 else if a = [7] ∨ a = [31] then d - 1 else d); (a :: w, r')
def isNm (a : W) : Bool := a.head? == some 14

/-! 1 -/
def amp : List W → Option (List W)
  | [] => some []
  | [67] :: _ => none
  | a :: [67] :: r => if a = [8] ∨ a = [17] then (amp r).map (a :: ·) else none
  | a :: r => (amp r).map (a :: ·)

/-! 2 -/
/-- `( a b : T )` at the start: the names, `T`, the rest -/
def grp (ts : List W) : Option (List W × List W × List W) := match ts with
  | [6] :: r => let ns := r.takeWhile isNm; match r.dropWhile isNm with
    | [8] :: r1 => let (T, r2) := upTo [] r1 0; match r2 with | [7] :: r3 => if ns = [] ∨ T = [] then none else some (ns, T, r3) | _ => none
    | _ => none
  | _ => none
def groups : Nat → List W → List (List W × List W) × List W
  | 0, ts => ([], ts)
  | f + 1, ts => match grp ts with | some (ns, T, r) => let (g, r') := groups f r; ((ns, T) :: g, r') | none => ([], ts)
/-- the type of a def up to `|` or `:=`: `(n m : T) →` is `T → T →` -/
def arrows : Nat → List W → List W
  | 0, ts => ts
  | f + 1, ts => match grp ts with
    | some (ns, T, [17] :: r) => ns.flatMap (fun _ => T ++ [[17]]) ++ arrows f r
    | _ => let (T, r) := upTo [[17]] ts 0; match r with | [17] :: r' => T ++ [17] :: arrows f r' | _ => T ++ r
/-- `ns`, in front of the patterns of every clause (`p`: in a pattern).  A `match` outside parentheses takes all later `|` -/
def clauses (ns : List W) : Bool → List W → Nat → List W
  | _, [], _ => []
  | p, a :: r, d =>
    if d = 0 ∧ a = [18] then a :: ns.flatMap (fun n => [n, [15]]) ++ clauses ns true r d
    else if d = 0 ∧ a = [19] then a :: clauses ns false r d
    else if d = 0 ∧ a = MATCH ∧ p = false then a :: r
    else a :: clauses ns p r (if a = [6] ∨ a = [30] then d + 1 else if a = [7] ∨ a = [31] then d - 1 else d)
/-- one def, without the word `def` -/
def defn (ts : List W) : List W := match ts with
  | nm :: r => let (gs, r1) := groups r.length r; match r1 with
    | [8] :: r2 =>
      let (T, b) := upTo [[18], [9]] r2 0; let T := arrows T.length T
      if b.head? = some [18] ∧ hasNat true T.flatten ∧ gs ≠ [] then
        nm :: [8] :: gs.flatMap (fun (ns, A) => ns.flatMap fun _ => A ++ [[17]]) ++ T ++ clauses (gs.flatMap (·.1)) false b 0
      else nm :: r.take (r.length - r2.length) ++ T ++ b
    | _ => ts
  | [] => []

/-! 3 and 4 -/
/-- a tuple pattern of three or more names: the names and what follows `)` -/
def tup (ts : List W) : Option (List W × List W) := match ts with
  | a :: [15] :: r => if isNm a then (tup r).map fun (w, r') => (a :: w, r') else none
  | a :: [7] :: r => if isNm a then some ([a], r) else none
  | _ => none
/-- `let (a, b, c) := E;`: the lets behind the first one -/
def lets : List W → List W
  | a :: b :: c :: ns => [[LET], [6], a, [15], U, [7], [9], U, [13]] ++ lets (b :: c :: ns)
  | [a, b] => [[LET], [6], a, [15], b, [7], [9], U, [13]]
  | _ => []
/-- the comparisons that are propositions in Lean: `<` `>` `>=` `<=` `≥` `≤` `≠` `=` (`==` and `!=` give a `Bool`, read already) -/
def LT : List W := [[20], [60], [61], [62], [77], [78], [79], [83]]
/-- the names of a pattern are different, but for `_` -/
def dist : List W → Bool
  | [] => true
  | a :: r => (a == [14, 1, 95, 0] || !r.contains a) && dist r
/-- the first of `ks` outside parentheses occurs in `ts` -/
def occ (ks : List W) : List W → Nat → Bool
  | [], _ => false
  | a :: r, d => (d == 0 && ks.contains a) || occ ks r (if a = [6] ∨ a = [30] then d + 1 else if a = [7] ∨ a = [31] then d - 1 else d)
/-- in front of a truth value and behind it: `if`, `&&`, `||`, `!`; `then`, `&&`, `||`, `;`.  A `Bool` in Lean in each of these places, or decided there -/
def BB : List W := [[32], [64], [65], [66]]
def BE : List W := [[33], [64], [65], [13]]
/-- `c` stands in `ts` only as `if c then`, with `&&`, `||`, `!`, or a new `let c :=`; `p`: the token in front.  (What follows a new one is tested too: that refuses more, never less) -/
def only (c : W) : W → List W → Bool
  | _, [] => true
  | p, a :: r => (a != c || (BB.contains p && (r.head?.any fun x => BE.contains x)) || (p == [LET] && r.head? == some [9])) && only c a r
def body : Nat → List W → Option (List W)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, [2] :: [6] :: r => match tup r with
    | some (a :: b :: c :: ns, [9] :: r1) =>
      let (E, r2) := upTo [[13]] r1 0
      if r2.head? = some [13] ∧ occ [[LET]] E 0 = false ∧ dist (a :: b :: c :: ns) = true then (body f E).bind fun E => (body f r2.tail).map fun S => [[LET], [6], a, [15], U, [7], [9]] ++ E ++ [[13]] ++ lets (b :: c :: ns) ++ S
      else none
    | _ => (body f r).map ([[LET], [6]] ++ ·)
  | f + 1, [2] :: c :: [9] :: r =>
    let (E, r2) := upTo [[13]] r 0
    if isNm c ∧ occ [[LET], [32], MATCH, [72], [73]] E 0 = false ∧ occ LT E 0 = true ∧ occ [[64], [65]] E 0 = false then
      if r2.head? = some [13] ∧ only c [] r2 then (body f E).bind fun E => (body f r2).map fun S => [[LET], c, [8], [113], [9]] ++ E ++ S else none
    else (body f r).map ([[LET], c, [9]] ++ ·)
  | f + 1, a :: r => (body f r).map (a :: ·)

/-! 5 -/
/-- `%g`, `%h`; `%n` is the count of a list (`LstSpec`) -/
def M1 : W := [14, 1, 37, 1, 103, 0]
def M2 : W := [14, 1, 37, 1, 104, 0]
/-- a word behind which a `min` is an argument, not a call -/
def argPos (p : W) : Bool := p == [7] || p == [31] || p.head? == some 14 || p.head? == some 5 || (p.length == 1 && 39 ≤ p.headD 0 && p.headD 0 ≤ 47)
/-- one operand: a single word (`[]`, the word), or a value in parentheses (no pair, no type, nothing behind the `)`): the value and the name `n` for it; and the rest -/
def opnd (n : W) (ts : List W) : Option (List W × W × List W) := match ts with
  | [6] :: r => let (E, r1) := upTo [[8], [15]] r 0; match r1 with
    | [7] :: r2 => if E = [] ∨ r2.head? = some [55] then none else some (E, n, r2)
    | _ => none
  | a :: r => if isNm a ∨ a.head? = some 5 then some ([], a, r) else none
  | [] => none
/-- `let n := E;`, nothing for a single word -/
def side (n : W) (E o : List W) : List W := if E = [] then [] else [[LET], n, [9]] ++ o ++ [[13]]
/-- `p`: the word in front -/
def mm : Nat → W → List W → Option (List W)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, p, a :: r =>
    if (OpSpec.fn a).isSome ∧ argPos p = false then
      match opnd M1 r with
      | some (E1, x, r1) => match opnd M2 r1 with
        | some (E2, y, r2) => if E1 = [] ∧ E2 = [] then (mm f a r).map (a :: ·) else
            (mm f [9] E1).bind fun o1 => (mm f [9] E2).bind fun o2 => (mm f [7] r2).map fun o => [[6]] ++ side M1 E1 o1 ++ side M2 E2 o2 ++ [a, x, y, [7]] ++ o
        | none => (mm f a r).map (a :: ·)
      | none => (mm f a r).map (a :: ·)
    else (mm f a r).map (a :: ·)

/-! 6.  TUPLE TYPES with an enum, a structure, `Bool` or `Option` in them.  If the text has one, every tuple type `A × B` of it becomes a hidden structure
`structure %p where %y : A  %z : B`, declared in front of the declaration that uses it first (`A × B × C` is `A × (B × C)`; the same type is the same structure).
The pairs of the text: 7.  The parser gets pairs again (`TypSpec`). -/
def T0 : W := [14, 1, 37]
/-- `Option`, here still a name -/
def OP : W := [14, 1, 79, 1, 112, 1, 116, 1, 105, 1, 111, 1, 110, 0]
def FA : W := [14, 1, 37, 1, 121, 0]
def FB : W := [14, 1, 37, 1, 122, 0]
/-- `%p`, `%pp`, ..: structure number `k` -/
def tn (k : Nat) : W := T0 ++ (List.replicate (k + 1) [1, 112]).flatten ++ [0]
abbrev Tab := List (List W × List W)
/-- the type at the start: its words (parentheses only behind `Option`), the table with the new pairs, the rest.  `c`: a `×` may follow.  `Option List UInt8` is an error in Lean -/
def ty : Nat → Bool → Tab → List W → Option (List W × Tab × List W)
  | 0, _, _, _ => none
  | f + 1, true, t, ts => (ty f false t ts).bind fun (A, t, r) => match r with
    | [16] :: r => (ty f true t r).map fun (B, t, r) =>
        match t.findIdx? (· == (A, B)) with | some k => ([tn k], t, r) | none => ([tn t.length], t ++ [(A, B)], r)
    | _ => some (A, t, r)
  | f + 1, false, t, ts => match ts with
    | [6] :: r => (ty f true t r).bind fun (A, t', r) => match r with
      | [7] :: r => some (A, t', r)
      | _ => none
    | [37] :: [38] :: r => some ([[37], [38]], t, r)
    | a :: r => if a = OP then (if r.head? = some [37] ∨ r.head? = some OP then none else (ty f false t r).map fun (A, t, r) => (OP :: (if A.length = 1 then A else [[6]] ++ A ++ [[7]]), t, r)) else if isNm a ∨ ([[3], [4], [35], [36], [38], [135], [113]] : List W).contains a then some ([a], t, r) else none
    | [] => none
/-- the table's structures from number `i` on -/
def strs (t : Tab) (i : Nat) : List W := ((t.zipIdx).drop i).flatMap fun ((A, B), k) => [[105], tn k, [106], FA, [8]] ++ A ++ [FB, [8]] ++ B
/-- one declaration: every type behind a `:` or `→` -/
def tys : Nat → Tab → List W → List W × Tab
  | 0, t, ts => (ts, t)
  | _ + 1, t, [] => ([], t)
  | f + 1, t, a :: r =>
    if a = [8] ∨ a = [17] then match ty (2 * r.length + 2) true t r with
      | some (A, t, r) => let (o, t) := tys f t r; (a :: A ++ o, t)
      | none => let (o, t) := tys f t r; (a :: o, t)
    else let (o, t) := tys f t r; (a :: o, t)
def DECL : List W := [[1], [105], [107]]
def tups : Nat → Tab → List W → List W
  | 0, _, ts => ts
  | _ + 1, _, [] => []
  | f + 1, t, a :: r =>
    let (d, r') := r.span (!DECL.contains ·)
    let (d, t') := tys (d.length + 1) t d
    strs t' t.length ++ a :: d ++ tups f t' r'
/-- a tuple type of the text has more in it than numbers and lists -/
def nomT (t : List W) : Bool := (tys (t.length + 1) [] t).2.any fun (A, B) => (A ++ B).any fun a => a == [113] || (isNm a && !T0.isPrefixOf a)

/-- the text, def by def -/
def go : Nat → List W → Option (List W)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, a :: r =>
    let (d, r') := r.span (!DECL.contains ·)
    let d := if a = [1] then defn d else d
    (mm (d.length + 1) [] d).bind fun d => (body (d.length + 1) d).bind fun d => (go f r').map fun o => a :: d ++ o

/-! 7.  The same text: its pairs become values of these structures, `(a, b, c)` is `{ %y := a, %z := { %y := b, %z := c } }`, and `let (a, b, c) := E; S` is
`let %t := E; let a := %t.%y; let %t := %t.%z; let b := %t.%y; let %t := %t.%z; let c := %t; S`, `| (a, b) => S` is `| %t => let a := %t.%y; ..; S`.
No text can write these names, so no other structure is meant. -/
def PT : W := [14, 1, 37, 1, 116, 0]
def PY : W := [14, 1, 37, 1, 116, 1, 46, 1, 37, 1, 121, 0]
def PZ : W := [14, 1, 37, 1, 116, 1, 46, 1, 37, 1, 122, 0]
def parts : List W → List W
  | a :: b :: r => [[LET], a, [9], PY, [13], [LET], PT, [9], PZ, [13]] ++ parts (b :: r)
  | [a] => [[LET], a, [9], PT, [13]]
  | [] => []
def opB (a : W) : Bool := a == [6] || a == [30] || a == [100] || a == [102]
def clB (a : W) : Bool := a == [7] || a == [31] || a == [101] || a == [103]
/-- a `,` stands before the bracket that ends this one -/
def comma : Nat → List W → Bool
  | _, [] => false
  | d, a :: r => if opB a then comma (d + 1) r else if clB a then d != 0 && comma (d - 1) r else (a == [15] && d == 0) || comma d r
/-- an open bracket, `n`: so many `}` stand for its `)`, 0: it stays; or the names of a `let (..) :=` whose value is being read -/
inductive Fr
  | br (n : Nat) | lt (ns : List W)
/-- the value of a `let (a, b) :=` is a `( , )` itself: no function gives it, so it has a plain type, and the `let` stays -/
def plain (ns r : List W) : Bool := ns.isEmpty && r.head? == some [6] && comma 0 r.tail
def prs : Nat → List Fr → List W → Option (List W)
  | 0, _, _ => none
  | _ + 1, st, [] => if st.isEmpty then some [] else none
  | f + 1, st, a :: r =>
    if a = [6] then
      if comma 0 r then (prs f (.br 1 :: st) r).map ([[100], FA, [9]] ++ ·) else (prs f (.br 0 :: st) r).map (a :: ·)
    else if opB a then (prs f (.br 0 :: st) r).map (a :: ·)
    else if clB a then match st with
      | .br n :: st => if n = 0 then (prs f st r).map (a :: ·) else if a = [7] then (prs f st r).map (List.replicate n [101] ++ ·) else none
      | _ => none
    else if a = [15] then match st with
      | .br (n + 1) :: st => if comma 0 r then (prs f (.br (n + 2) :: st) r).map ([[15], FB, [9], [100], FA, [9]] ++ ·) else (prs f (.br (n + 1) :: st) r).map ([[15], FB, [9]] ++ ·)
      | _ => (prs f st r).map (a :: ·)
    else if a = [13] then match st with
      | .lt ns :: st => (prs f st r).map ([13] :: parts ns ++ ·)
      | _ => (prs f st r).map (a :: ·)
    else if a = [2] then match st with
      | .lt _ :: _ => none
      | _ => match r with
        | [6] :: r1 => match tup r1 with
          | some (x :: y :: ns, [9] :: r2) =>
            if dist (x :: y :: ns) = false then none
            else if plain ns r2 then (prs f (.br 0 :: st) r2.tail).map ([[LET], [6], x, [15], y, [7], [9], [6]] ++ ·)
            else (prs f (.lt (x :: y :: ns) :: st) r2).map ([[LET], PT, [9]] ++ ·)
          | _ => none
        | _ => (prs f st r).map (a :: ·)
    else if a = [18] then match r with
      | [6] :: r1 => match tup r1 with
        | some (x :: y :: ns, [19] :: r2) => if dist (x :: y :: ns) then (prs f st r2).map ([[18], PT, [19]] ++ parts (x :: y :: ns) ++ ·) else none
        | _ => (prs f st r).map (a :: ·)
      | _ => (prs f st r).map (a :: ·)
    else (prs f st r).map (a :: ·)

def sml (ts : W) : Option W := (toks (ts.length + 1) ts).bind fun t => (amp t).bind fun t =>
  if nomT t then (go ((tups (t.length + 1) [] t).length + 1) (tups (t.length + 1) [] t)).bind fun t => (prs (t.length + 1) [] t).map List.flatten
  else (go (t.length + 1) t).map List.flatten
end SmlSpec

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
/-- one operand: a single word, or a value in parentheses (no pair, no type, nothing behind the `)`): its `let` and the word that stands for it -/
def opnd (n : W) (ts : List W) : Option (List W × W × List W) := match ts with
  | [6] :: r => let (E, r1) := upTo [] r 0; match r1 with
    | [7] :: r2 => if E = [] ∨ occ [[8], [15]] E 0 ∨ r2.head? = some [55] then none else some ([[LET], n, [9]] ++ E ++ [[13]], n, r2)
    | _ => none
  | a :: r => if isNm a ∨ a.head? = some 5 then some ([], a, r) else none
  | [] => none
def mm : Nat → W → List W → Option (List W)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, p, a :: r =>
    if (OpSpec.fn a).isSome ∧ argPos p = false then
      match opnd M1 r with
      | some (l1, x, r1) => match opnd M2 r1 with
        | some (l2, y, r2) => if l1 = [] ∧ l2 = [] then (mm f a r).map (a :: ·) else
            (mm f [13] (l1 ++ l2)).bind fun l => (mm f [7] r2).map fun o => [[6]] ++ l ++ [a, x, y, [7]] ++ o
        | none => (mm f a r).map (a :: ·)
      | none => (mm f a r).map (a :: ·)
    else (mm f a r).map (a :: ·)

/-! 7.  ARRAYS: methods and `a[i]!` become words in front of their arguments (`M c`; `BldSpec.dot8` makes the parser's marks of them); only in a text that has an array in it. -/
def M (c : UInt64) : W := [14, 1, 37, 1, 91, 1, c, 0]
/-- `get!` `getD` `set!` `setIfInBounds` `push`: with arguments; `size` `toNat` `toList` `toByteArray` `toArray` `data`: without -/
def meth : List (W × UInt64 × Bool) :=
  [([14, 1, 103, 1, 101, 1, 116, 1, 33, 0], 71, true), ([14, 1, 103, 1, 101, 1, 116, 1, 68, 0], 100, true), ([14, 1, 115, 1, 101, 1, 116, 1, 33, 0], 115, true),
   ([14, 1, 115, 1, 101, 1, 116, 1, 73, 1, 102, 1, 73, 1, 110, 1, 66, 1, 111, 1, 117, 1, 110, 1, 100, 1, 115, 0], 83, true), ([14, 1, 112, 1, 117, 1, 115, 1, 104, 0], 112, true),
   ([14, 1, 115, 1, 105, 1, 122, 1, 101, 0], 122, false), ([14, 1, 116, 1, 111, 1, 78, 1, 97, 1, 116, 0], 110, false), ([14, 1, 116, 1, 111, 1, 76, 1, 105, 1, 115, 1, 116, 0], 85, false),
   ([14, 1, 116, 1, 111, 1, 66, 1, 121, 1, 116, 1, 101, 1, 65, 1, 114, 1, 114, 1, 97, 1, 121, 0], 98, false), ([14, 1, 116, 1, 111, 1, 65, 1, 114, 1, 114, 1, 97, 1, 121, 0], 116, false),
   ([14, 1, 100, 1, 97, 1, 116, 1, 97, 0], 119, false)]
/-- the text has this name of its own: not behind a dot, or as `def A.size` -/
def ownN (n : W) : W → List W → Bool
  | _, [] => false
  | p, a :: r => (a == n && p != [55]) || (match a, r with | [1], _ :: [55] :: b :: _ => b == n | _, _ => false) || ownN n a r
/-- the parts of `ts` between the commas outside parentheses -/
def commas : List W → Nat → List W → List (List W)
  | [], _, c => [c.reverse]
  | a :: r, d, c => if a = [15] ∧ d = 0 then c.reverse :: commas r 0 [] else commas r (if a = [6] ∨ a = [30] then d + 1 else if a = [7] ∨ a = [31] then d - 1 else d) (a :: c)
/-- `#[a, b]`: `( %q ( %q %e ( a ) ) ( b ) )` -/
def lit (es : List (List W)) : List W := es.foldl (fun o e => [[6], M 113] ++ o ++ [[6]] ++ e ++ [[7], [7]]) [[6], M 101, [7]]
def EMPTYN : List W := [[14, 1, 101, 1, 109, 1, 112, 1, 116, 1, 121, 0]]
def REPLN : W := [14, 1, 114, 1, 101, 1, 112, 1, 108, 1, 105, 1, 99, 1, 97, 1, 116, 1, 101, 0]
def HB (c : UInt64) : W := M c
mutual
/-- up to a closing bracket that is not opened here -/
def pst (own : List W) : Nat → List W → Option (List W × List W)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | f + 1, a :: r =>
    if a = [7] ∨ a = [31] ∨ a = [163] ∨ a = [164] then some ([], a :: r)
    else if a = [6] then (pst own f r).bind fun (w, r1) => match r1 with
      | [7] :: r2 => post own f ([[6]] ++ w ++ [[7]]) r2
      | _ => none
    else if a = [30] then (pst own f r).bind fun (w, r1) => match r1 with
      | [31] :: r2 => (pst own f r2).map fun (o, r3) => ([[30]] ++ w ++ [[31]] ++ o, r3)
      | _ => none
    else if a = [162] then (pst own f r).bind fun (w, r1) => match r1 with
      | [31] :: r2 => if w ≠ [] ∧ (commas w 0 []).contains [] then none else post own f (if w = [] then [[6], M 101, [7]] else lit (commas w 0 [])) r2
      | _ => none
    else if a = [97] ∨ a = [98] then match r with
      | [55] :: n :: r1 => if n = REPLN ∧ a = [97] then (pst own f r1).map fun (o, r2) => (M 114 :: o, r2)
          else if n ∈ EMPTYN then post own f [[6], M (if a = [97] then 101 else 69), [7]] r1 else none
      | _ => (pst own f r).map fun (o, r2) => (a :: o, r2)
    else if isNm a then post own f [a] r
    else if a = [165] then none
    else (pst own f r).map fun (o, r1) => (a :: o, r1)
/-- behind the operand `p` -/
def post (own : List W) : Nat → List W → List W → Option (List W × List W)
  | 0, _, _ => none
  | f + 1, p, ts => match ts with
    | [55] :: n :: r => match meth.lookup n with
      | some (c, args) => if own.contains n then post own f (p ++ [[55], n]) r
          else if args then (pst own f r).map fun (o, r1) => (M c :: p ++ o, r1)
          else post own f (if c = 85 then [[6], M 85, [6], M 118] ++ p ++ [[7], [7]] else if c = 98 ∨ c = 116 then [[6], M c, [6], M 67] ++ p ++ [[7], [7]] else [[6], M c] ++ p ++ [[7]]) r
      | none => post own f (p ++ [[55], n]) r
    | [165] :: r => (pst own f r).bind fun (w, r1) => match r1 with
      | [163] :: r2 => if w = [] then none else post own f ([[6], M 103] ++ p ++ [[6]] ++ w ++ [[7], [7]]) r2
      | _ => none
    | _ => (pst own f ts).map fun (o, r) => (p ++ o, r)
end
def num1 (k : UInt64) : W := [5, k, 0, 0, 0, 0, 0, 0, 0]
/-- the loops behind `Array.replicate`, `toList`, `toByteArray` and `toArray` -/
def aHelp : List (List W × List W) :=
  let a : W := [14, 1, 97, 0]; let i : W := [14, 1, 105, 0]; let o : W := [14, 1, 111, 0]; let n : W := [14, 1, 110, 0]
  let R := M 82; let T := M 84; let U' := M 85; let B := M 66; let C := M 67
  let step := [[18], num1 0, [15], a, [15], i, [15], o, [19], o, [18], n, [10], num1 1, [15], a, [15], i, [15], o, [19]]
  [([M 114], [[1], R, [8], [35], [17], [3], [17], [36], [17], [36], [18], num1 0, [15], a, [15], o, [19], o, [18], n, [10], num1 1, [15], a, [15], o, [19], R, n, a, [6], [47], o, a, [7],
      [1], M 81, [6], n, [8], [35], [7], [6], a, [8], [3], [7], [8], [36], [9], R, n, a, [43]]),
   ([U'], [[1], T, [8], [35], [17], [36], [17], [3], [17], [4], [17], [37], [38]] ++ step ++ [T, n, a, [6], i, [10], num1 1, [7], [6], [42], o, [6], [45], a, i, [7], [7],
      [1], U', [6], a, [8], [36], [7], [8], [37], [38], [9], T, [6], M 110, [6], [44], a, [7], [7], a, num1 0, [30], [31]]),
   ([C], [[1], B, [8], [35], [17], [37], [38], [17], [3], [17], [36], [17], [36]] ++ step ++ [B, n, a, [6], i, [10], num1 1, [7], [6], [47], o, [6], [40], a, i, [7], [7],
      [1], C, [6], a, [8], [37], [38], [7], [8], [36], [9], B, [6], [39], a, [7], a, num1 0, [43]])]
def arrs (t : List W) : Option (List W) :=
  if t.any (fun a => a = [166] ∨ a = [167]) then none else
  if !t.any fun a => ([[97], [98], [162], [163], [164], [165], [14, 1, 116, 1, 111, 1, 66, 1, 121, 1, 116, 1, 101, 1, 65, 1, 114, 1, 114, 1, 97, 1, 121, 0], [14, 1, 116, 1, 111, 1, 65, 1, 114, 1, 114, 1, 97, 1, 121, 0]] : List W).contains a then some t else
  let own := (meth.map (·.1)).filter fun n => ownN n [] t
  (pst own (4 * t.length + 4) t).bind fun (o, r) => if r ≠ [] then none else
    some ((aHelp.filter fun h => o.any fun a => h.1.contains a).flatMap (·.2) ++ o)

/-! 6.  TUPLE TYPES with an enum, a structure, `Bool` or `Option` in them.  If the text has one, every tuple type `A × B` of it becomes a hidden structure
`structure %p where %y : A  %z : B`, declared in front of the declaration that uses it first (`A × B × C` is `A × (B × C)`; the same type is the same structure).
`TypSpec` reads `(x, y)` and `let (x, y) := ..` for such a type as Lean does for the pair; the parser gets the pair. -/
def T0 : W := [14, 1, 37]
/-- `Option`, here still a name -/
def OP : W := [14, 1, 79, 1, 112, 1, 116, 1, 105, 1, 111, 1, 110, 0]
def FA : W := [14, 1, 37, 1, 121, 0]
def FB : W := [14, 1, 37, 1, 122, 0]
/-- `%p`, `%pp`, ..: structure number `k` -/
def tn (k : Nat) : W := T0 ++ (List.replicate (k + 1) [1, 112]).flatten ++ [0]
abbrev Tab := List (List W × List W)
/-- the type at the start: its words, the table with the new pairs, a tuple was in it, the rest.  `c`: a `×` may follow -/
def ty : Nat → Bool → Tab → List W → Option (List W × Tab × List W)
  | 0, _, _, _ => none
  | f + 1, true, t, ts => (ty f false t ts).bind fun (A, t, r) => match r with
    | [16] :: r => (ty f true t r).map fun (B, t, r) =>
        match t.findIdx? (· == (A, B)) with | some k => ([tn k], t, r) | none => ([tn t.length], t ++ [(A, B)], r)
    | _ => some (A, t, r)
  | f + 1, false, t, ts => match ts with
    | [6] :: r => (ty f true t r).bind fun (A, t', r) => match r with
      | [7] :: r => some (if t'.length = t.length ∧ (A.head?.any fun a => T0.isPrefixOf a) = false then [[6]] ++ A ++ [[7]] else A, t', r)
      | _ => none
    | [37] :: [38] :: r => some ([[37], [38]], t, r)
    | [97] :: k :: r => some ([[97], k], t, r)
    | a :: r => if a = OP then (ty f false t r).map fun (A, t, r) => (OP :: A, t, r) else if isNm a ∨ ([[3], [4], [35], [36], [38], [96], [113], [98]] : List W).contains a then some ([a], t, r) else none
    | [] => none
/-- the table's structures from number `i` on -/
def strs (t : Tab) (i : Nat) : List W := ((t.zipIdx).drop i).flatMap fun ((A, B), k) => [[105], tn k, [106], FA, [8]] ++ A ++ [FB, [8]] ++ B
/-- one declaration: every type behind a `:` or `→` -/
def tys : Nat → Tab → List W → List W × Tab
  | 0, t, ts => (ts, t)
  | _ + 1, t, [] => ([], t)
  | f + 1, t, a :: r =>
    if a = [8] ∨ a = [17] then match ty (r.length + 1) true t r with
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
    (mm (2 * d.length + 2) [] d).bind fun d => (body (d.length + 1) d).bind fun d => (go f r').map fun o => a :: d ++ o
def sml (ts : W) : Option W := (toks (ts.length + 1) ts).bind fun t => (arrs t).bind fun t => (amp t).bind fun t => let t := if nomT t then tups (t.length + 1) [] t else t; (go (t.length + 1) t).map List.flatten
end SmlSpec

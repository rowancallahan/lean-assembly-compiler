/- Nano/Lexer/LstSpec: the LIST stage of the desugaring (`LstSpec.lst`, used by `DsSpec.dsM` between the operator forms and the definition forms; trusted;
Testing/notes/LISTS.md), on token words.  A def that takes a `List UInt8` apart becomes a def that counts:
  `def f (a : A) (x : List UInt8) (c : C) : R := match x with | [] => Z | b :: t => S`   becomes
  `def f (a : A) (%n : Nat) (%x : List UInt8) (%i : UInt64) (c : C) : R := match %n with | 0 => Z | %n + 1 => S`     (`CtrSpec` makes a loop of it)
  `def f (a : A) : List UInt8 → R | [] => Z | b :: t => S`                               the same
  `def f : A → List UInt8 → C → R | a, [], c => Z | a, b :: t, c => S`                    becomes
  `def f : A → Nat → List UInt8 → UInt64 → C → R | a, 0, %x, %i, c => Z | a, %n + 1, %x, %i, c => S`
THE LIST IS A COUNT, A LIST AND AN INDEX: the `%n` bytes of `%x` from `%i` on, up to its end.  In S:
  `b.toUInt64`            is `( rd %x %i )`
  `g .. t ..`, `t` at the list's place of such a def g (also f):   `g .. %n %x ( %i + 1 ) ..`
and everywhere `g .. y ..` with another name y there is `g .. ( len' y ) y 0 ..`.
`%n`, `%x`, `%i` are names that no text can write.  `LstThm.lean` proves that such a loop is the recursion on the list.
REFUSED, so that nothing is read in another way than Lean reads it: `b`, `t` and the matched name `x` anywhere else, also as a new variable or before a dot (Lean has some of these,
such as `len t`); the name of such a def anywhere but in a call with a name at the list's place (a def's header is not looked at: there it can only be a variable, and the parser
refuses the call of a variable); an arm that is missing or there twice; a `::` that is left.  The parser refuses a call of f in
its own body with another list than `t`, and any call of f in the arm of `[]`.
A text without `::` is unchanged. -/
import Nano.Lexer.PrjSpec
import Nano.Lexer.CtrSpec
namespace LstSpec
open DsSpec FunSpec CtrSpec

abbrev W := List UInt64

/-- `%n`, `%x`, `%i` -/
def N : W := [14, 1, 37, 1, 110, 0]
def X : W := [14, 1, 37, 1, 120, 0]
def I : W := [14, 1, 37, 1, 105, 0]
def ZERO : W := [5, 0, 0, 0, 0, 0, 0, 0, 0]
def ONE : W := [5, 1, 0, 0, 0, 0, 0, 0, 0]
def CONS : UInt64 := 86

/-- a `::` occurs -/
def has : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (a, r) => a == [CONS] || has f r | none => false

/-! A PART OF THE TEXT is given by the words `ts` from its start to the end of the whole text, and the number `k` of words behind the part. -/

/-- the words of the part -/
def sl (ts : W) (k : Nat) : W := ts.take (ts.length - k)
/-- the name `x` stands at the start of `ts`, alone or with a dot behind it; `_` and `[]` (no name) stand nowhere -/
def hid (x ts : W) : Bool := x != [] && x != WILD && x.dropLast.isPrefixOf ts && ((ts.drop (x.length - 1)).head? == some 0 || (ts.drop x.length).head? == some 46)
/-- `b.toUInt64` stands at the start of `ts` -/
def toU (b ts : W) : Bool := b != [] && b != WILD && (b.dropLast ++ [1, 46, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 54, 1, 52, 0]).isPrefixOf ts

/-- the words after `j` arguments: a name, a number, `bnew`, `[]`, or something in parentheses -/
def skip : Nat → W → Option W
  | 0, ts => some ts
  | j + 1, ts => (splitTok ts).bind fun (a, r) =>
    if a.head? = some 14 ∨ a.head? = some 5 ∨ a = [43] then skip j r
    else if a = [6] then (PrjSpec.close (ts.length + 1) r 0).bind (skip j)
    else if a = [30] ∧ r.head? = some 31 then skip j r.tail
    else none

/-- the defs over a list: a name and the number of the parameters before the list -/
abbrev Defs := List (W × Nat)

/-- **the words of an arm, or of a def without a list pattern, rewritten**.  `x`: the matched name, `b`, `t`: the first byte and the rest (`[]`: none); none of them may stand here but as
`b.toUInt64` and as the list of a call; `q`: where the lists of the open calls stand, innermost first, each as the number of words from it to the end -/
def body (ds : Defs) (x b t : W) (k : Nat) : Nat → List Nat → W → Option W
  | 0, _, _ => none
  | f + 1, q, ts =>
    if ts.length ≤ k then some [] else (splitTok ts).bind fun (a, r) =>
    if q.head? = some ts.length then
      if a = t ∧ t ≠ WILD then (body ds x b t k f q.tail r).map (N ++ X ++ [6] ++ I ++ [10] ++ ONE ++ [7] ++ ·)
      else if a.head? ≠ some 14 ∨ hid x ts = true ∨ hid b ts = true ∨ hid t ts = true ∨ (ds.lookup a).isSome = true then none
      else (body ds x b t k f q.tail r).map ([6, 39] ++ a ++ [7] ++ a ++ ZERO ++ ·)
    else if a.head? = some 14 then
      if toU b ts = true then (body ds x b t k f q r).map ([6, 40] ++ X ++ I ++ [7] ++ ·)
      else if a = b ∧ b ≠ WILD then (body ds x b t k f q r).map ([6, 14, 1, 37, 1, 98, 0, 6, 40] ++ X ++ I ++ [7, 7] ++ ·)
      else if a = t ∧ t ≠ WILD then (body ds x b t k f q r).map ([6, 14, 1, 37, 1, 116, 0] ++ N ++ X ++ [6] ++ I ++ [10] ++ ONE ++ [7, 7] ++ ·)
      else if hid x ts = true ∨ hid b ts = true ∨ hid t ts = true then none
      else match ds.lookup a with
        | none => (body ds x b t k f q r).map (a ++ ·)
        | some j => (skip j r).bind fun e => if e.length ≤ k then none else (body ds x b t k f (e.length :: q) r).map (a ++ ·)
    else (body ds x b t k f q r).map (a ++ ·)

/-- a name (the words after its `14`) with a dot in it -/
def dotted : W → Bool
  | 1 :: b :: r => b == 46 || dotted r
  | _ => false
/-- a name that a pattern may bind: no dot, no constructor that Lean knows without a prefix, no `match` or `with` -/
def okN (a : W) : Bool := a.head? == some 14 && !dotted a.tail && !ctors.contains a && a != MATCH && a != WITH
/-- the pattern `[]` (`([], [])`) or `b :: t`, and the rest -/
def lpat (ts : W) : Option ((W × W) × W) :=
  if ts.take 2 = [30, 31] then some (([], []), ts.drop 2) else
  (splitTok ts).bind fun (b, r) => if r.head? ≠ some CONS then none else (splitTok r.tail).bind fun (t, r1) =>
    if okN b = true ∧ okN t = true ∧ (b ≠ t ∨ b = WILD) then some ((b, t), r1) else none

/-- how many names with a `,` behind them come first, and the rest -/
def pre : Nat → W → Nat × W
  | 0, ts => (0, ts)
  | f + 1, ts => match splitTok ts with
    | some (a, r) => if a.head? = some 14 ∧ r.head? = some 15 then ((pre f r.tail).1 + 1, (pre f r.tail).2) else (0, ts)
    | none => (0, ts)

/-- a clause (`ts`: after its `|`), the list being pattern `j`; `eq`: `%x` and `%i` are patterns too.  Its words, and whether it is that of `[]` -/
def clause (ds : Defs) (x : W) (eq : Bool) (j k : Nat) (ts : W) : Option (W × Bool) :=
  let p := pre (ts.length + 1) ts
  if p.1 ≠ j then none else (lpat p.2).bind fun ((b, t), r) =>
  if r.head? ≠ some 19 ∧ (eq = false ∨ r.head? ≠ some 15) then none else
  (body ds x b t p.2.length (ts.length + 1) [] ts).bind fun w => (body ds x b t k (ts.length + 1) [] r).map fun w' =>
    (w ++ (if b = [] then ZERO else N ++ [10] ++ ONE) ++ (if eq then [15] ++ X ++ [15] ++ I else []) ++ w', b = [])

/-- both clauses, `ts`: from after the first `|` -/
def both (ds : Defs) (x : W) (eq : Bool) (j k : Nat) (ts : W) : Option W :=
  (upto 18 (ts.length + 1) ts 0).bind fun (_, r) => if r.head? ≠ some 18 then none else
  (clause ds x eq j r.length ts).bind fun (w1, z1) => (clause ds x eq j k r.tail).bind fun (w2, z2) => if z1 = z2 then none else some (w1 ++ [18] ++ w2)

/-- a list pattern stands at the start -/
def isLP (ts : W) : Bool := ts.take 2 == [30, 31] || (match splitTok ts with | some (_, r) => r.head? == some CONS | none => false)
/-- the type of a list at the start of `ts`, before the word `z` -/
def lty (z : UInt64) (ts : W) : Option W := if ts.take 3 = [37, 38, z] then some [37, 38] else if ts.take 2 = [4, z] then some [4] else none
/-- `( %n : Nat ) ( %x : T ) ( %i : UInt64 )` -/
def bnds (T : W) : W := [6] ++ N ++ [8, 35, 7, 6] ++ X ++ [8] ++ T ++ [7, 6] ++ I ++ [8, 3, 7]
/-- `:= match %n with |` -/
def mat : W := [9] ++ MATCH ++ N ++ WITH ++ [18]

/-- how many names the binder groups `( a b : T ) …` bind: the names before a name or a `:` -/
def names (k : Nat) : Nat → W → Nat
  | 0, _ => 0
  | f + 1, ts => if ts.length ≤ k then 0 else match splitTok ts with
    | some (a, r) => names k f r + (if a.head? = some 14 ∧ (r.head? = some 14 ∨ r.head? = some 8) then 1 else 0)
    | none => 0
/-- the words from the last group `( x : T )` on with a list type `T` (`g`: from the last one so far, or `[]`) -/
def grp (x : W) (k : Nat) : Nat → W → W → W
  | 0, _, g => g
  | f + 1, ts, g => if ts.length ≤ k then g else match splitTok ts with
    | some (a, r) => grp x k f r (if a = [6] ∧ (x ++ [8]).isPrefixOf r = true ∧ (lty 7 (r.drop (x.length + 1))).isSome = true then ts else g)
    | none => g
/-- the words after `j` types, each with its `→` -/
def arrs : Nat → W → Option W
  | 0, ts => some ts
  | j + 1, ts => (upto 17 (ts.length + 1) ts 0).bind fun (_, r) => if r.head? = some 17 then arrs j r.tail else none

/-- equations: `ts` the words after the def's name `nm`, `c` from the `:` on, `b` from the first `|` on, `k` words behind the def; the list is parameter `j` of the clauses.
The new words and the list's place among all parameters -/
def eqn (ds : Defs) (nm ts c b : W) (j k : Nat) : Option (W × Nat) :=
  (arrs j c.tail).bind fun u => (lty 17 u).bind fun T => (upto 17 (u.length + 1) (u.drop (T.length + 1)) 0).bind fun (_, v) =>
  if u.length ≤ b.length then none
  else if j = 0 ∧ v.length ≤ b.length then
    let n := names c.length (ts.length + 1) ts
    (both (ds ++ [(nm, n)]) [] false 0 k b.tail).map fun w => (sl ts c.length ++ bnds T ++ [8] ++ sl (u.drop (T.length + 1)) b.length ++ mat ++ w, n)
  else if c.length ≠ ts.length then none
  else (both (ds ++ [(nm, j)]) [] true j k b.tail).map fun w => (sl ts u.length ++ [35, 17] ++ T ++ [17, 3] ++ sl (u.drop T.length) b.length ++ [18] ++ w, j)
/-- `match x with |`: `e` from the `:=` on, `b` after the first `|` -/
def mtc (ds : Defs) (nm ts e x b : W) (k : Nat) : Option (W × Nat) :=
  if dotted x.tail = true ∨ x = WILD then none else
  let g := grp x e.length (ts.length + 1) ts []
  (lty 7 (g.drop (x.length + 2))).bind fun T =>
  let n := names g.length (ts.length + 1) ts
  (body ds x [] [] e.length (ts.length + 1) [] (g.drop (x.length + T.length + 3))).bind fun w =>
  (both (ds ++ [(nm, n)]) x false 0 k b).map fun w' => (sl ts g.length ++ bnds T ++ w ++ mat ++ w', n)

/-- the words after `:= match x with |`, and `x` -/
def scr (e : W) : Option (W × W) :=
  if e.head? ≠ some 9 then none else (splitTok e.tail).bind fun (m, r) => if m ≠ MATCH then none else (splitTok r).bind fun (x, r1) => (splitTok r1).bind fun (w, r2) =>
    if x.head? ≠ some 14 ∨ w ≠ WITH ∨ r2.head? ≠ some 18 then none else some (x, r2.tail)

/-- a def, `ts` the words after its name `nm`, `k` words behind it.  `some none`: it is no def over a list -/
def form (ds : Defs) (nm ts : W) (k : Nat) : Option (Option (W × Nat)) :=
  (upto 9 (ts.length + 1) ts 0).bind fun (_, e) => (upto 8 (ts.length + 1) ts 0).bind fun (_, c) => 
  (if c.head? = some 8 then (upto 18 (ts.length + 1) c.tail 0).map (·.2) else some []).bind fun b =>
  if b.head? = some 18 ∧ e.length ≤ b.length ∧ k < b.length then
    let p := pre (ts.length + 1) b.tail
    if isLP p.2 = true then (eqn ds nm ts c b p.1 k).map some else some none
  else match (if e.length ≤ k then none else scr e) with
    | some (x, b) => if isLP b = true then (mtc ds nm ts e x b k).map some else some none
    | none => some none

/-- **the rewrite**, one declaration after the other -/
def go : Nat → Defs → W → Option W
  | 0, _, _ => none
  | f + 1, ds, ts =>
    if ts = [] then some []
    else if ts.head? = some 1 then (splitTok ts.tail).bind fun (nm, r) => (upto 1 (ts.length + 1) r 0).bind fun (_, r') =>
      (form ds nm r r'.length).bind fun o => match o with
      | some (w, j) => (go f (ds ++ [(nm, j)]) r').map ([1] ++ nm ++ w ++ ·)
      | none => (body ds [] [] [] r'.length (ts.length + 1) [] r).bind fun w => (go f ds r').map ([1] ++ nm ++ w ++ ·)
    else (upto 1 (ts.length + 1) ts 0).bind fun (_, r') => (body ds [] [] [] r'.length (ts.length + 1) [] ts).bind fun w => (go f ds r').map (w ++ ·)

/-- **the list stage**: a text without `::` is unchanged; no `::` and fewer than 2^24 words out -/
def lst (ts : W) : Option W :=
  if has (ts.length + 1) ts = false then some ts
  else (go (ts.length + 1) [] ts).bind fun o => if o.length < 2 ^ 24 then some o else none

end LstSpec

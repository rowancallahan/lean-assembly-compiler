/- Nano/Lexer/BldSpec: the BUILDING stage of the desugaring (after `LstSpec.lst`; Testing/notes/LISTS.md, step 2), on token words.  A def whose result is written with `::`, `++`, `[e]` or a rest `t`
gets one more parameter, the output so far `%q`, and writes behind it.  Code `C.t430`; proof `t430_sound` (BldTop.lean), whole tokens `bld_tokWF` (BldTok.lean). -/
import Nano.Lexer.PrjSpec
import Nano.Lexer.CtrSpec
namespace BldSpec
open DsSpec FunSpec CtrSpec
abbrev W := List UInt64

/-- the name `%c` -/
def nm (c : UInt64) : W := [14, 1, 37, 1, c, 0]
def O : W := nm 113                                                                -- `%q`: the output so far
def P : W := nm 112                                                                -- `%p`: a list that is the value of a `let`
def V : W := nm 118                                                                -- `%v`: an element
def B : W := nm 98                                                                 -- `%b ( rd x i )`: the first byte itself (from `LstSpec`)
def T : W := nm 114                                                                -- `%r n x ( i + 1 )`: the rest itself (from `LstSpec`)
def C : W := nm 99                                                                 -- `%c ( e )`: `( e ).toUInt8` (from `PrjSpec`)
def APP : W := nm 97                                                               -- `%a r o`: `o ++ r`, `r` a built list
def API : W := nm 106                                                              -- `%j x o`: `o ++ x`, `x` the input
def CAT : W := nm 107
def CAI : W := nm 108
def NIL : W := nm 101                                                              -- `%e`: a new list
def ZERO : W := [5, 0, 0, 0, 0, 0, 0, 0, 0]
def ONE : W := [5, 1, 0, 0, 0, 0, 0, 0, 0]
def TOU8 : W := [1, 46, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 56, 0]     -- `.toUInt8`
def LET : UInt64 := 2
def PUT : UInt64 := 42
/-- `put` of a list element: from a `UInt32` (`w.toUInt8`) too, which `put` itself does not take -/
def PTE : UInt64 := 134

/-- no name, and nano's own words (`rd`, `len`, `len'`, `put`, `bnew`, `bsize`, `bget`, `bset`, `bpush`, `Buf`): `put.toUInt8` is no element (no variable can have such a name) -/
def RES : List W := [[14, 0], [14, 1, 114, 1, 100, 0], [14, 1, 108, 1, 101, 1, 110, 0], [14, 1, 108, 1, 101, 1, 110, 1, 39, 0], [14, 1, 112, 1, 117, 1, 116, 0], [14, 1, 98, 1, 110, 1, 101, 1, 119, 0], [14, 1, 98, 1, 115, 1, 105, 1, 122, 1, 101, 0], [14, 1, 98, 1, 103, 1, 101, 1, 116, 0], [14, 1, 98, 1, 115, 1, 101, 1, 116, 0], [14, 1, 98, 1, 112, 1, 117, 1, 115, 1, 104, 0], [14, 1, 66, 1, 117, 1, 102, 0]]
/-- `w.toUInt8`: the name `w` -/
def toU8 (a : W) : Option W := let w := a.take (a.length - 17) ++ [0]
  if a.head? = some 14 ∧ TOU8.isSuffixOf a ∧ 17 < a.length ∧ RES.contains w = false then some w else none

/-- a name of the def `ds` that builds -/
abbrev Defs := List W
/-- context: the building defs, the name of the input (`[]`: none) -/
structure Cx where
  ds : Defs
  inp : W
  self : W := []

/-- THE SHIFT RULE.  Lean reads the parts of a `++` without the expected type.  A numeral as an element has then no type yet, and Lean refuses a shift by a number behind it
(`[1] ++ [(c >>> 4).toUInt8]`: "typeclass instance problem is stuck"; `1 :: (c >>> 4).toUInt8 :: y` is fine).  So nano refuses every shift there.
`nsh`: in the part of `ts` up to `z`, to an `else` or `|` that belongs to something around it, or to the end: a shift stands behind a numeral element, and a `++` is there too; or a `match` stands
behind a `++` (Lean refuses `y ++ match a with ..` without parentheses).  `p`: 2 a `++` was seen, 1 a `let` value, which counts as one for the shifts; `n`: such a numeral was seen; `s`: such a shift; `i`: open `if`s; `d`: open parentheses -/
def nsh (z : UInt64) : Nat → W → Bool → Bool → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => true
  | f + 1, ts, n, s, p, i, d => match splitTok ts with
    | none => s && p != 0
    | some (a, r) =>
      if d = 0 ∧ (if a = [34] then i = 0 else a = [z] ∨ a = [18]) then s && p != 0
      else if p = 2 ∧ a = MATCH then true
      else nsh z f r (n || (a.head? == some 5 && (r.head? == some 86 || r.head? == some 15 || r.head? == some 31))) (s || (n && (a == [28] || a == [29]))) (if a = [87] then 2 else p)
        (if a = [32] then i + 1 else if a = [34] then i - 1 else i) (if a = [6] then d + 1 else if a = [7] then d - 1 else d)

/-- `::`, `++`, a list with elements, or a rest `t` occurs, `k` words before the end -/
def has (k : Nat) : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => if ts.length ≤ k then false else match splitTok ts with
    | some (a, r) => a == [86] || a == [87] || a == T || (a == [30] && r.head? != some 31) || has k f r
    | none => false
/-- a list that is built in a `let` must show its type: numerals and `[]` alone leave it open in Lean (`let y := [10]`, `let z := [] ++ []`), and what comes later may close it as a list of `Nat`.
So the first word that is no numeral, `[]`, `[`, `,`, `]`, `::` or `++` must be a name, a `put` or an element -/
def typed (k : Nat) : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => if ts.length ≤ k then false else match splitTok ts with
    | some (a, r) => if a.head? = some 5 ∨ a = [30] ∨ a = [31] ∨ a = [15] ∨ a = [86] ∨ a = [87] then typed k f r
      else a.head? == some 14 || a == [PUT] || (a == [6] && (T.isPrefixOf r || B.isPrefixOf r || C.isPrefixOf r))
    | none => false

/-- a `++` stands behind the part that starts here, before the word `z`, an `else`, `|`, `;` or `)` around it (`d`: open parentheses) -/
def plus (z : UInt64) : Nat → W → Nat → Bool
  | 0, _, _ => false
  | f + 1, ts, d => match splitTok ts with
    | none => false
    | some (a, r) => if d = 0 ∧ a = [87] then true else if d = 0 ∧ (a = [z] ∨ a = [34] ∨ a = [18] ∨ a = [13] ∨ a = [7]) then false
      else plus z f r (if a = [6] then d + 1 else if a = [7] then d - 1 else d)

/-- the start of an element: a number, `w.toUInt8`, `( %b ..`, `( %c ..` -/
def isE (ts : W) : Bool := match splitTok ts with
  | some (a, r) => a.head? == some 5 || (toU8 a).isSome || (a == [6] && (B.isPrefixOf r || C.isPrefixOf r))
  | none => false
/-- the words of `ts` before its last `k` -/
def sl (ts : W) (k : Nat) : W := ts.take (ts.length - k)
/-- a number, `w.toUInt8`, `b` or `( e ).toUInt8` as the argument of a `put`, and the rest -/
def simple (ts : W) : Option (W × W) := (splitTok ts).bind fun (a, r) =>
  if a.head? = some 5 then some (a, r) else match toU8 a with
  | some w => some (w, r)
  | none => if a = [6] ∧ (B.isPrefixOf r ∨ C.isPrefixOf r) then (PrjSpec.close (r.length + 1) r 0).map fun r1 => (sl (r.drop 6) (r1.length + 1), r1) else none
/-- a word behind which no operand starts: a name, a number, a prim -/
def fnW (a : W) : Bool := (a.head? == some 14 && a != WITH) || a.head? == some 5 || [39, 40, 41, 42, 43, 44, 45, 46, 47, 111, 112].contains (a.headD 0)

/-- an argument that is one word: a name, a number, `bnew`, `true`, `false` -/
def atom (a : W) : Bool := a.head? == some 5 || (a.head? == some 14 && a != MATCH && a != WITH) || a == [43] || a == [111] || a == [112]
/-- an argument starts here -/
def argS (ts : W) : Bool := match splitTok ts with
  | some (a, _) => atom a || a == [30] || a == [6]
  | none => false

/-- the elements `e, .., e ]` in one step behind `q`: `( put ( put q e ) e )`; `n`: how many `( put` are still to be written -/
def elems : Nat → W → Option (W × W)
  | 0, _ => none
  | f + 1, ts => (simple ts).bind fun (e, r) => if r.head? = some 31 then some (e ++ [7], r.tail) else if r.head? = some 15 then (elems f r.tail).map fun (w, r1) => (e ++ [7] ++ w, r1) else none
/-- one `( put` for each `,` before the `]` -/
def puts : Nat → W → Nat → W
  | 0, _, _ => []
  | f + 1, ts, d => match splitTok ts with
    | none => []
    | some (a, r) => if a = [31] then [] else (if a = [15] ∧ d = 0 then [6, PTE] else []) ++ puts f r (if a = [6] then d + 1 else if a = [7] then d - 1 else d)

/-- THE REWRITE of a part of a text, and the rest.  `m`, the mode:
0 `R`: a result place, behind `%q`; `let`s may be written.  4: the arms `| p => R ..` of a `match` there
6 a sequence `A ++ E :: B ..` in `let`s behind the name `q`; the last part stands behind the words `p` (`let z :=`)
5 the elements `e, .., e ]` there, each a `let`; 8 one element
1 `Q`: any other place, one step behind the list `q`; 7: the same, but a name stands alone (the list argument of a `put`)
2 `V`: a value up to the word `z` outside parentheses (0: to the end); `q`: `[]` where an operand can start; 3: the arguments of a call -/
def tr (cx : Cx) : Nat → Nat → UInt64 → W → W → W → Option (W × W)
  | 0, _, _, _, _, _ => none
  | f + 1, 4, z, _, _, ts =>
    if ts.head? ≠ some 18 then none else (upto 19 (ts.length + 1) ts 0).bind fun (p, r) => if r.head? ≠ some 19 ∨ has r.length (ts.length + 1) ts then none else
    (tr cx f 0 z O [] r.tail).bind fun (w, r1) => if r1.head? = some 18 then (tr cx f 4 z [] [] r1).map fun (w', r2) => (p ++ [19] ++ w ++ w', r2) else some (p ++ [19] ++ w, r1)
  | f + 1, 8, _, q, _, ts =>
    if ts.head? = some 6 ∧ C.isPrefixOf ts.tail then (tr cx f 2 7 [] [] (ts.drop 7)).bind fun (w, r) =>
      if r.head? = some 7 then some ([LET] ++ V ++ [9] ++ w ++ [13, LET] ++ q ++ [9, PTE] ++ q ++ V ++ [13], r.tail) else none
    else (simple ts).map fun (e, r) => ([LET] ++ q ++ [9, PTE] ++ q ++ e ++ [13], r)
  | f + 1, 5, z, q, _, ts =>
    (tr cx f 8 z q [] ts).bind fun (w, r) => if r.head? = some 31 then some (w, r.tail) else if r.head? = some 15 then (tr cx f 5 z q [] r.tail).map fun (w', r1) => (w ++ w', r1) else none
  | f + 1, m, z, q, p, ts =>
    if m = 1 ∨ m = 7 then (splitTok ts).bind fun (a, r) =>
      if a = [30] then if r.head? = some 31 then some (q, r.tail) else               -- `[]`, `[e, .., e]`
        (elems (r.length + 1) r).map fun (w, r1) => ([6, PTE] ++ puts (r.length + 1) r 0 ++ q ++ w, r1)
      else if a = [6] then
        if T.isPrefixOf r then (PrjSpec.close (r.length + 1) r 0).map fun r1 => ([6] ++ CAI ++ sl (r.drop 6) (r1.length + 1) ++ q ++ [7], r1)
        else (tr cx f 1 7 q [] r).bind fun (w, r1) => if r1.head? = some 7 then some ([6] ++ w ++ [7], r1.tail) else none
      else if a = [32] then                                                          -- the last branch takes everything: `else B ++ C` is no `Q`
        (tr cx f 2 33 [] [] r).bind fun (w, r1) => (tr cx f 1 34 q [] r1.tail).bind fun (w1, r2) => if r2.head? ≠ some 34 then none else
        (tr cx f 1 z q [] r2.tail).bind fun (w2, r3) => if r3.head? = some 87 then none else some ([32] ++ w ++ [33] ++ w1 ++ [34] ++ w2, r3)
      else if a = [PUT] then (tr cx f 7 0 q [] r).bind fun (w, r1) => (tr cx f 3 0 [] [] r1).map fun (w', r2) => ([PUT] ++ w ++ w', r2)
      else if a.head? = some 14 then
        if m = 1 ∧ cx.ds.contains a then if a = cx.self ∧ q ≠ O then none else (tr cx f 3 0 [] [] r).map fun (w, r1) => (a ++ w ++ q, r1)
        else if m = 1 ∧ argS r then (tr cx f 3 0 [] [] r).map fun (w, r1) => ([6] ++ APP ++ [6] ++ a ++ w ++ [7] ++ q ++ [7], r1)
        else some ([6] ++ (if a = cx.inp then API else APP) ++ a ++ q ++ [7], r)
      else none
    else if m = 2 ∨ m = 3 then
      if ts = [] then (if m = 3 ∨ z = 0 then some ([], []) else none) else (splitTok ts).bind fun (a, r) =>
      if m = 2 ∧ a = [z] then some ([], ts)
      else if a = [6] then (tr cx f 2 7 [] [] r).bind fun (w, r1) => if r1.head? ≠ some 7 then none else (tr cx f m z [1] [] r1.tail).map fun (w', r2) => ([6] ++ w ++ [7] ++ w', r2)
      else if a = [30] then if r.head? = some 31 then (tr cx f m z [1] [] r.tail).map fun (w', r2) => ([30, 31] ++ w', r2)
        else (tr cx f 1 z [30, 31] [] ts).bind fun (w, r1) => (tr cx f m z [1] [] r1).map fun (w', r2) => (w ++ w', r2)
      else if m = 3 then if atom a then if cx.ds.contains a then none else (tr cx f 3 z [1] [] r).map fun (w, r1) => (a ++ w, r1) else some ([], ts)
      else if a = [7] ∨ a = [86] ∨ a = [87] ∨ a = [31] then none
      else if a = [LET] ∧ ((upto 13 (r.length + 1) r 0).all fun (_, e) => has e.length (r.length + 1) r) then none      -- no list is built in a `let` in an argument (`let y := [10]` is open, see `typed`)
      else if cx.ds.contains a then                                                  -- `g args`
        if q ≠ [] ∨ a = cx.self then none else (tr cx f 3 0 [] [] r).bind fun (w, r1) => (tr cx f 2 z [1] [] r1).map fun (w', r2) => ([6] ++ a ++ w ++ [30, 31, 7] ++ w', r2)
      else if q = [] ∧ a.head? = some 14 ∧ r.head? = some 87 then                     -- `y ++ Q`
        (tr cx f 1 z a [] r.tail).bind fun (w, r1) => (tr cx f 2 z [1] [] r1).map fun (w', r2) => ([6] ++ w ++ [7] ++ w', r2)
      else (tr cx f 2 z (if fnW a then [1] else []) [] r).map fun (w, r1) => (a ++ w, r1)
    else (splitTok ts).bind fun (a, r) =>
      if m = 0 ∧ a = [LET] then                                                      -- `let p := e; R`
        (upto 9 (r.length + 1) r 0).bind fun (p, r1) => if r1.head? ≠ some 9 ∨ has r1.length (r.length + 1) r then none else
        let v := r1.tail
        (upto 13 (v.length + 1) v 0).bind fun (_, e) =>
        if nsh 13 (v.length + 1) v false false 1 0 0 then none else
        (splitTok v).bind fun (y, v1) => let cp := y = cx.inp ∧ v1.head? = some 13          -- `let z := x;`
        if has e.length (v.length + 1) v ∨ cp then
          if ¬cp ∧ typed e.length (v.length + 1) v = false then none else
          let own := y.head? = some 14 ∧ y ≠ cx.inp ∧ v1.head? = some 87                    -- `y ++ ..`: the list `y` itself goes on
          (tr cx f 6 13 P ([LET] ++ p ++ [9]) (if own then v1.tail else v)).bind fun (w, r2) => if r2.head? ≠ some 13 then none else
          (tr cx f 0 z O [] r2.tail).map fun (w', r3) => ([LET] ++ P ++ [9] ++ (if own then y else NIL) ++ [13] ++ w ++ [13] ++ w', r3)
        else (tr cx f 2 13 [] [] v).bind fun (w, r2) => (tr cx f 0 z O [] r2.tail).map fun (w', r3) => ([LET] ++ p ++ [9] ++ w ++ [13] ++ w', r3)
      else if m = 0 ∧ a = [32] then                                                  -- `if c then R else R`
        (tr cx f 2 33 [] [] r).bind fun (w, r1) => (tr cx f 0 34 O [] r1.tail).bind fun (w1, r2) => if r2.head? ≠ some 34 then none else
        (tr cx f 0 z O [] r2.tail).map fun (w2, r3) => ([32] ++ w ++ [33] ++ w1 ++ [34] ++ w2, r3)
      else if m = 0 ∧ a = MATCH then                                                 -- `match u with | p => R | p => R`
        (tr cx f 2 18 [] [] r).bind fun (w, r1) => (tr cx f 4 z [] [] r1).map fun (w', r2) => (MATCH ++ w ++ w', r2)
      else if m = 0 ∧ nsh z (ts.length + 1) ts false false 0 0 0 then none
      else if isE ts then                                                            -- `e :: R`
        (tr cx f 8 z q [] ts).bind fun (w, r1) => if r1.head? ≠ some 86 then none else (tr cx f m z q p r1.tail).map fun (w', r2) => (w ++ w', r2)
      else if a = [30] ∧ r.head? ≠ some 31 then                                      -- `[e, .., e]`
        (tr cx f 5 z q [] r).bind fun (w, r1) => if r1.head? = some 87 then (tr cx f m z q p r1.tail).map fun (w', r2) => (w ++ w', r2) else some (w ++ p ++ q, r1)
      else if plus z (ts.length + 1) ts 0 then
        if a = [6] ∧ T.isPrefixOf r = false then                                     -- `( A ++ B ) ++ R`
          (tr cx f 6 7 q ([LET] ++ q ++ [9]) r).bind fun (w, r1) => if r1.head? ≠ some 7 ∨ r1.tail.head? ≠ some 87 then none else (tr cx f m z q p r1.tail.tail).map fun (w', r2) => (w ++ [13] ++ w', r2)
        else (tr cx f 1 z q [] ts).bind fun (w, r1) => if r1.head? ≠ some 87 then none else (tr cx f m z q p r1.tail).map fun (w', r2) => ([LET] ++ q ++ [9] ++ w ++ [13] ++ w', r2)
      else if m = 0 ∧ a = [6] ∧ T.isPrefixOf r = false then                          -- `( R )`
        (tr cx f 0 7 O [] r).bind fun (w, r1) => if r1.head? ≠ some 7 then none else some ([6] ++ w ++ [7], r1.tail)
      else (tr cx f 1 z q [] ts).bind fun (w, r1) => if r1.head? = some 87 then none else some (p ++ w, r1)

/-- `( x : T )` -/
def bnd (x T : W) : W := [6] ++ x ++ [8] ++ T ++ [7]
/-- `def k ( %n : Nat ) ( %x : T ) ( %i : UInt64 ) ( %q : Bytes ) : Bytes := match %n with | 0 => %q | %n + 1 => k %n %x ( %i + 1 ) ( put %q ( rd %x %i ) )` -/
def cat (k T : W) : W := let N := nm 110; let X := nm 120; let I := nm 105
  [1] ++ k ++ bnd N [35] ++ bnd X T ++ bnd I [3] ++ bnd O [4] ++ [8, 37, 38, 9] ++ MATCH ++ N ++ WITH ++ [18] ++ ZERO ++ [19] ++ O ++ [18] ++ N ++ [10] ++ ONE ++ [19] ++ k ++ N ++ X ++ [6] ++ I ++ [10] ++ ONE ++ [7, 6, PUT] ++ O ++ [6, 40] ++ X ++ I ++ [7, 7]
/-- `def a ( %x : T ) ( %q : Bytes ) : List UInt8 := k ( len' %x ) %x 0 %q` -/
def app (a k T : W) : W := let X := nm 120
  [1] ++ a ++ bnd X T ++ bnd O [4] ++ [8, 37, 38, 9] ++ k ++ [6, 39] ++ X ++ [7] ++ X ++ ZERO ++ O
/-- the name `a` occurs -/
def occ (a : W) : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => match splitTok ts with | some (b, r) => b == a || occ a f r | none => false
/-- the defs that the text `o` uses, to stand in front of it -/
def pre (o : W) : W := let u := fun a => occ a (o.length + 1) o
  (if u APP then cat CAT [4] ++ app APP CAT [4] else []) ++ (if u API ∨ u CAI then cat CAI [37, 38] else []) ++ (if u API then app API CAI [37, 38] else []) ++
  (if u NIL then [1] ++ NIL ++ [8, 37, 38, 9, 30, 31] else [])

/-- the input's name: the first group `( x : List UInt8 )`, if no `( y : Bytes )` stands before it -/
def inp : Nat → W → W
  | 0, _ => []
  | f + 1, ts => match splitTok ts with
    | some (a, r) => if a.head? = some 14 ∧ r.take 3 = [8, 37, 38] then a else if a.head? = some 14 ∧ r.take 2 = [8, 4] then [] else inp f r
    | none => []
/-- the name `x` stands alone behind a `:=`, `then`, `else`, `=>` or `;` (`p`: the word before `ts`): a list that must be copied, also if nothing else is built -/
def bare (x : W) : Nat → UInt64 → W → Bool
  | 0, _, _ => false
  | f + 1, p, ts => match splitTok ts with
    | some (a, r) => (x != [] && a == x && [9, 33, 34, 19, 13].contains p && (r == [] || [34, 18, 13].contains (r.headD 0))) || bare x f (if a.length = 1 then a.headD 0 else 0) r
    | none => false
def isL (T : W) : Bool := T == [37, 38] || T == [4]
/-- the words after the last `→` outside parentheses, `[]` if there is none -/
def last : Nat → W → W → W
  | 0, _, l => l
  | f + 1, c, l => match upto 17 (c.length + 1) c 0 with | some (_, 17 :: r) => last f r r | _ => l
/-- the name of `m` -/
def M : W := [14, 1, 109, 0]
/-- a def, `ts` the words after its name (without what comes behind the def): the new words, and whether it got the output -/
def form (ds : Defs) (n ts : W) : Option (W × Bool) :=
  let F := 8 * ts.length + 16
  (upto 9 (ts.length + 1) ts 0).bind fun (h, e) => (upto 8 (ts.length + 1) ts 0).bind fun (g, c) => (if c = [] then some ([], []) else upto 18 (c.length + 1) c 0).bind fun (t, b) =>
  let cx : Cx := ⟨ds, inp (ts.length + 1) (if e = [] then g else h), []⟩
  let all := (tr cx F 2 0 [] [] ts).map fun (w, _) => (w, false)
  let bs := has 0 (ts.length + 1) ts || bare cx.inp (ts.length + 1) 0 ts
  if bs = false then all
  else if n = M then
    if e = [] then none else
    (tr cx F 0 0 O [] e.tail).bind fun (w, r) => if r = [] then some (h ++ [9, LET] ++ O ++ [9] ++ NIL ++ [13] ++ w, false) else none
  else if e ≠ [] ∧ (b = [] ∨ b.length < e.length) then
    if isL (h.drop (g.length + 1)) = false then all else
    let cx := { cx with ds := ds ++ [n], self := n }
    (tr cx F 0 0 O [] e.tail).bind fun (w, r) => if r = [] then some (g ++ bnd O [4] ++ h.drop g.length ++ [9] ++ w, true) else none
  else let l := last (t.length + 1) t []
    if isL l = false then all else
    (arms { cx with ds := ds ++ [n], self := n } F b).map fun w => (g ++ t.take (t.length - l.length) ++ [4, 17] ++ l ++ w, true)
where
  /-- the clauses `| p, .. => R` of an equation: each gets the pattern `%q` -/
  arms (cx : Cx) : Nat → W → Option W
    | 0, _ => none
    | f + 1, b => if b.head? ≠ some 18 then none else (upto 19 (b.length + 1) b 0).bind fun (p, r) => if r.head? ≠ some 19 ∨ has r.length (b.length + 1) b then none else
      (tr cx (8 * r.length + 16) 0 0 O [] r.tail).bind fun (w, r1) => if r1 = [] then some (p ++ [15] ++ O ++ [19] ++ w) else (arms cx f r1).map (p ++ [15] ++ O ++ [19] ++ w ++ ·)
/-- a def has a list that must be copied -/
def anyBare : Nat → W → Bool
  | 0, _ => false
  | f + 1, ts => if ts = [] then false else match (if ts.head? = some 1 then upto 1 (ts.length + 1) ts.tail 0 else upto 1 (ts.length + 1) ts 0) with
    | some (d, r) => (ts.head? == some 1 && bare (inp (d.length + 1) d) (d.length + 1) 0 d) || anyBare f r
    | none => false
/-- one declaration after the other -/
def go : Nat → Defs → W → Option W
  | 0, _, _ => none
  | f + 1, ds, ts => if ts = [] then some [] else
    if ts.head? = some 1 then (splitTok ts.tail).bind fun (n, r) => if n.head? ≠ some 14 then none else (upto 1 (ts.length + 1) r 0).bind fun (d, r') =>
      (form ds n d).bind fun (w, b) => (go f (if b then ds ++ [n] else ds) r').map ([1] ++ n ++ w ++ ·)
    else (upto 1 (ts.length + 1) ts 0).bind fun (d, r') => (go f ds r').map (d ++ ·)
/-- **the stage**: a text that builds nothing is unchanged; the helper defs, before the first def, are shorter than 1,216 words, so the result stays below `2 ^ 24` -/
def bld (ts : W) : Option W :=
  if has 0 (ts.length + 1) ts = false ∧ anyBare (ts.length + 1) ts = false then some ts
  else (go (ts.length + 1) [] ts).bind fun o => if o.length < 16776000 ∧ has 0 (o.length + 1) o = false then (upto 1 (o.length + 1) o 0).map fun (h, r) => h ++ pre o ++ r else none

/-! ## elements that are any `UInt8` expression
`elm`, in front of `bld`: an element `E` that is no number, no `w.toUInt8`, no byte of a pattern and no `( e ).toUInt8` becomes `( %c ( ( %d ( E ) ) ) )`, `(E.toUInt64).toUInt8`.
`dot8`, behind it: `%b`, `%c`, `%d` and a name with `.toUInt8`, `.toUInt64` become the parser's marks 129, 130, 131. -/
def D : W := nm 100                                                                -- `%d ( e )`: `( e ).toUInt64`
/-- what follows an element that starts here: from the first `::`, `,` or `]` outside parentheses on; `none` if another word is there that ends an expression, or an operator
that binds weaker than `::` stands in front of the `::` (`o`) -/
def elE : Nat → W → Nat → Bool → Option W
  | 0, _, _, _ => none
  | f + 1, ts, d, o => (splitTok ts).bind fun (a, r) =>
    if d = 0 ∧ (a = [15] ∨ a = [31]) then some ts else if d = 0 ∧ a = [86] then (if o then none else some ts)
    else if d = 0 ∧ ([[1], [LET], [7], [8], [9], [13], [18], [19], [30], [33], [34], [87]].contains a ∨ a = MATCH) then none
    else elE f r (if a = [6] then d + 1 else if a = [7] then d - 1 else d) (o || (d == 0 && [[32], [10], [11], [22], [26], [27], [20], [23]].contains a))
/-- the element that ends `n` words before the end is one that `tr` reads: a number, `w.toUInt8`, `( %b .. )`, `( %c .. )` -/
def stdE (ts : W) (n : Nat) : Bool := match splitTok ts with
  | some (a, r) => ((a.head? == some 5 || (toU8 a).isSome) && r.length == n) || (a == [6] && (B.isPrefixOf r || C.isPrefixOf r) && (PrjSpec.close (r.length + 1) r 0).any fun r1 => r1.length == n)
  | none => false
/-- an element starts here that has to be marked; `l`: directly inside a `[` -/
def genE (l : Bool) (ts : W) : Bool := match elE (ts.length + 1) ts 0 false with
  | some r => r.length != ts.length && (l || r.head? == some 86) && !stdE ts r.length
  | none => false
/-- `elm` up to a `)` or `]` around it, and the rest; `o`: an element has been opened, `s`: an element can start -/
def elm : Nat → Bool → Bool → Bool → W → W × W
  | 0, _, _, _, ts => ([], ts)
  | f + 1, l, o, s, ts => match splitTok ts with
    | none => ([], ts)
    | some (a, r) =>
      let g := s && genE l ts
      let p := if g then [6] ++ C ++ [6, 6] ++ D ++ [6] else []
      let e := if o then [7, 7, 7, 7] else []
      if a = [7] ∨ a = [31] then (e, ts)
      else if a = [6] ∨ a = [30] then
        let (w, r1) := elm f (a == [30]) false true r
        let (w', r2) := elm f l (o || g) false r1.tail
        (p ++ a ++ w ++ r1.take 1 ++ w', r2)
      else if a = [86] ∨ a = [15] then let (w, r1) := elm f l false true r; (e ++ a ++ w, r1)
      else let (w, r1) := elm f l (o || g) ([[9], [13], [19], [33], [34], [87]].contains a) r; (p ++ a ++ w, r1)
/-- the pass over the text: the text itself if no `::` or `[ e` is in it; fewer than 2^24 words out -/
def elms (ts : W) : Option W := if has 0 (ts.length + 1) ts = false then some ts else
  let (o, r) := elm (ts.length + 1) false false false ts; if r = [] ∧ o.length < 2 ^ 24 then some o else none

/-- `.toUInt64` -/
def TOU64 : W := [1, 46, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 54, 1, 52, 0]
/-- the array words `%[c` (`SmlSpec`) and their marks -/
def arrM : List (UInt64 × UInt64) := [(103, 135), (115, 136), (112, 137), (122, 138), (110, 139), (100, 140), (101, 141), (113, 142), (114, 143), (118, 144), (98, 145), (69, 146), (71, 147), (116, 148), (119, 149), (83, 150)]
def TOU32 : W := [1, 46, 1, 116, 1, 111, 1, 85, 1, 73, 1, 110, 1, 116, 1, 51, 1, 50, 0]
/-- `%64`, `%32`: the user's `( e ).toUInt64`, `( e ).toUInt32` (`PrjSpec`) -/
def M64 : W := [14, 1, 37, 1, 54, 1, 52, 0]
def M32 : W := [14, 1, 37, 1, 51, 1, 50, 0]
/-- `y.toUInt8` is `( %c y )`, `y.toUInt64` is `( %64 y )`, from a byte or a `UInt32`, `y.toUInt32` is `( %32 y )`; `%d`, only from a byte, is the one of `elm`; the marks as words of their own, so that the types stage reads them as prims with one argument.
One of nano's own words in front (`rd.toUInt8`) stays: the types stage knows no such value and refuses it -/
def dot8 : Nat → W → W
  | 0, _ => []
  | f + 1, ts => match splitTok ts with
    | none => []
    | some (a, r) => (if a.head? = some 14 ∧ TOU8.isSuffixOf a ∧ 18 < a.length ∧ RES.contains (a.take (a.length - 17) ++ [0]) = false then [6, 130] ++ a.take (a.length - 17) ++ [0, 7]
      else if a.head? = some 14 ∧ TOU64.isSuffixOf a ∧ 20 < a.length ∧ RES.contains (a.take (a.length - 19) ++ [0]) = false then [6, 133] ++ a.take (a.length - 19) ++ [0, 7]
      else if a.head? = some 14 ∧ TOU32.isSuffixOf a ∧ 20 < a.length ∧ RES.contains (a.take (a.length - 19) ++ [0]) = false then [6, 132] ++ a.take (a.length - 19) ++ [0, 7]
      else if a = B then [129] else if a = C then [130] else if a = D then [131] else if a = M64 then [133] else if a = M32 then [132] else match a with | [14, 1, 37, 1, 91, 1, c, 0] => (match arrM.lookup c with | some k => [k] | none => a) | _ => a) ++ dot8 f r
end BldSpec

/- Nano/Lexer/Typ: the TYPES stage `t255` (specification: `TypSpec.tyDs`, Nano/Lexer/TypSpec.lean; Testing/notes/
STRUCT_NATIVE.md), in nano source.  Token words in, token words out, or the EMPTY Buf: reject.
A name is the position of its characters `(1 b)* 0` in `t`.  All other data is in ONE buffer `u` that is only appended to:
* FIELD rows `name type` (2): the fields of a structure, the parameters of a def.
* ENVIRONMENT rows, a list from the innermost name out: `next name kind type` (4) for a local (kind 0); a def (1) and a
  structure (2) go on with `from to` (its field rows), a structure with 4 template positions: type, value and split are
  the words between them (256: the hole).  A TYPE is the position of its row; 10 is the row of the plain types (`t259`),
  whose field rows, taken from the end, are also the arguments of the primitives; 27, 37, 47: `Buf`, `List UInt8`, `Nat` as a field's type; 0: none.
* STATE rows (10): `out part a b p env expected l type position`.  The LAST row is the state: the innermost open part, `out`
  the row of the part around it.  type 0: an operand must come.  A last word 0: reject.  Parts: 1 body, 2 `let x :=` (a),
  3 `let (x, y) :=` (a, b), 4 condition, 5 `then`, 6 `else` (a: the type of the `then` branch), 7 `(`, 8 arguments,
  9 `⟨`, 10 `{`, 11 `{ q with` (8 to 11: a: the row of the def or structure, b: the current field row; p: for 8 whether it
  is `P.mk`, for 11 the name `q`), 12 an arm of a `match` on an enum (a: the enum's row, b: the constructors so far, one bit each, p: the type of the arms before).
The row of a type has 13 words; the last three are `from to kind`: its CONSTRUCTOR rows `name end` (2; end: of its field rows, which start at the end of the one before)
and 0 a structure, 1 a type whose constructors have fields, 2 an `Option`, 3 an enum, 4 an enum with `==` (Testing/notes/ENUM_DESIGN.md, OPTION_DESIGN.md).
The first field of 1 and 2 is the constructor's number; `from` of the field rows is after it.  The row of `Option T` is the next one after that of `T`;
u[0] is 1 if the program has `Option`: then its first row is `Option UInt64`. -/
import Nano.Lexer.Byt
import Nano.Lexer.Str
set_option linter.unusedVariables false
namespace C

-- the row, from h on, named by the piece at i, or 0
def t202 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, u, i, h => 0
  | n + 1, t, u, i, h =>
    if h == 0 then 0 else if t200 16777216 t i (bget u (h + 1)) == 0 then t202 n t u i (bget u h) else h

-- the field row in [a, b) named by the piece at i, or 0
def t203 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, u, i, a, b => 0
  | n + 1, t, u, i, a, b =>
    if a < b then if t200 16777216 t i (bget u a) == 0 then t203 n t u i (a + 2) b else a else 0

-- the kind of the type c (above), 0 also for a plain one
def t311 (u : Buf) (c : UInt64) : UInt64 := if c < 48 then 0 else bget u (c + 12)

-- where the field rows of constructor x of the type c start; those of x - 1 end there
def t372 (u : Buf) (c x : UInt64) : UInt64 := if x == 0 then bget u (c + 4) else bget u (bget u (c + 10) + x * 2 - 1)

-- a digit from 1 to 9
def t267 (d : UInt64) : UInt64 := if d < 49 then 0 else if d < 58 then 1 else 0

-- the field row of the type c for the piece at i, a name or one digit (`2$`: it must be the last field), or 0
def t264 (t u : Buf) (c i : UInt64) : UInt64 :=
  let a := bget u (c + 4);
  let b := bget u (c + 5);
  let d := bget t (i + 1);
  let e := t263 16777216 t i;
  if (if e == i + 2 then t267 d else if e == i + 4 then (if bget t (i + 3) == 36 then t267 d else 0) else 0) == 1 then
    let r := a + (d - 49) * 2;
    if r < (if (if t311 u c == 0 then 0 else 1) == 1 then 0 else if e == i + 2 then b else if r + 2 == b then b else 0) then (if t263 16777216 t (bget u r) - bget u r < 254 then r else 0) else 0
  else t203 16777216 t u i a b

-- the type of the path that goes on at i (a closing 0 or a dot) from type c, or 0
def t206 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, u, c, i => 0
  | n + 1, t, u, c, i =>
    if bget t i == 0 then c else
    let r := t264 t u c (i + 2);
    if r == 0 then 0 else t206 n t u (bget u (r + 1)) (t263 16777216 t (i + 2))

-- a dot and the name at x, if there is one
def t204 (t : Buf) (x : UInt64) (o : Buf) : Buf := if x == 0 then o else t207 16777216 t x (t26 (t26 o 1) 46)

-- the path that goes on at i from type c, its fields by name
def t265 : Nat → Buf → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, u, c, i, o => o
  | n + 1, t, u, c, i, o =>
    if bget t i == 0 then o else
    let r := t264 t u c (i + 2);
    if r == 0 then o else t265 n t u (bget u (r + 1)) (t263 16777216 t (i + 2)) (t204 t (bget u r) o)

-- the template u[a, b), in its holes the words t[i, j) (a local of type c) and the path that goes on at j
def t266 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, u, a, b, c, i, j, o => o
  | n + 1, t, u, a, b, c, i, j, o =>
    if a < b then t266 n t u (a + 1) b c i j
      (if bget u a == 256 then t265 16777216 t u c j (t6 16777216 t i j o) else t26 o (bget u a)) else o

-- the template u[a, b), in its holes the name at i (and field x of it)
def t208 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, u, a, b, i, x, o => o
  | n + 1, t, u, a, b, i, x, o =>
    if a < b then t208 n t u (a + 1) b i x
      (if bget u a == 256 then t204 t x (t207 16777216 t i (t26 o 14)) else t26 o (bget u a)) else o

-- the template u[a, b) again at the end, with field x of the hole in its holes
def t244 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, x, u => u
  | n + 1, t, a, b, x, u =>
    if a < b then t244 n t (a + 1) b x (if bget u a == 256 then t204 t x (t26 u 256) else t26 u (bget u a)) else u

-- an environment row
def t205 (u : Buf) (h x k c : UInt64) : Buf := t26 (t26 (t26 (t26 u h) x) k) c

-- a new part g inside the one of row r, at i
def t209 (u : Buf) (r g a b p ex cl i : UInt64) : Buf :=
  let h := bget u (r + 5);
  t26 (t26 (t26 (t26 (t26 (t26 (t205 u r g a b) p) h) ex) cl) 0) i

-- the part of row r again: environment h, expected type ex, type cu, at i
def t210 (u : Buf) (r h ex cu i : UInt64) : Buf :=
  let l := bget u (r + 7);
  let q := bget u r;
  let g := bget u (r + 1);
  let a := bget u (r + 2);
  let b := bget u (r + 3);
  let p := bget u (r + 4);
  t26 (t26 (t26 (t26 (t26 (t26 (t205 u q g a b) p) h) ex) l) cu) i

-- the plain number x < 256
def t314 (x : UInt64) (o : Buf) : Buf := t260 7 0 (t26 (t26 o 5) x)

-- the types a and b agree: the same row, or two plain types
def t276 (a b : UInt64) : UInt64 := if a == b then 1 else if a < 48 then (if b < 48 then 1 else 0) else 0

-- the value of a field of type c in the part of row r: is it written as `( @ ( … ) )`, for a `Buf` with `@b`, for a list `( @l ( 0 , … ) )`, for a `Nat` (always) with `&`
def t257 (u : Buf) (r c : UInt64) : UInt64 := if c == 47 then 1 else if bget u (r + 7) == 1 then if bget u (c + 6) < 24 then 1 else 0 else 0
def t219 (c z : UInt64) (o : Buf) : Buf :=
  if z == 1 then
    (if c == 27 then t26 (t260 7 3448145774386182 o) 6 else if c == 37 then t26 (t314 0 (t26 (t260 7 3799989495274502 o) 6)) 15
     else t260 6 (if c == 47 then 211111333075974 else 211114822736902) o)
  else o
def t223 (z : UInt64) (o : Buf) : Buf := if z == 1 then t26 (t26 o 7) 7 else o
-- such a value ends in the part of row r, in the one of row s
def t222 (u : Buf) (r s : UInt64) (o : Buf) : Buf := t223 (if bget u (r + 7) == 2 then (if bget u (s + 7) == 2 then 0 else 1) else 0) o

-- the value `( @ ( x ) )`
def t315 (x : UInt64) (o : Buf) : Buf := t26 (t26 (t314 x (t260 6 211114822736902 o)) 7) 7

-- the value 0 of the type u[a, b)
def t373 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, u, a, b, o => o
  | n + 1, u, a, b, o =>
    if a < b then
      let w := bget u a;
      t373 n u (a + 1) b (if w == 3 then t315 0 o else if w == 35 then t26 (t26 (t314 0 (t219 47 1 o)) 7) 7 else if w == 16 then t26 o 15 else if w == 6 then t26 o 6 else if w == 7 then t26 o 7 else o)
    else o
-- a `,` and the value 0 for each of the fields [a, b)
def t374 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, u, a, b, o => o
  | n + 1, u, a, b, o =>
    if a < b then
      let c := bget u (a + 1);
      t374 n u (a + 2) b (t373 16777216 u (bget u (c + 6)) (bget u (c + 7)) (t26 o 15))
    else o
-- the words of a value of constructor x of the type c before and after its fields
def t375 (u : Buf) (c x : UInt64) (o : Buf) : Buf :=
  if 2 < t311 u c then t315 x o
  else
    let b := t372 u c x;
    let o1 := t374 16777216 u (bget u (c + 4)) b (t315 x (t26 o 6));
    if b == t372 u c (x + 1) then o1 else t26 o1 15
def t376 (u : Buf) (c x : UInt64) (o : Buf) : Buf :=
  if 2 < t311 u c then o else t26 (t374 16777216 u (t372 u c (x + 1)) (bget u (c + 5)) o) 7

-- the name at i may be bound: 1; 0: it has a dot or is a structure's name
def t211 (t u : Buf) (h i : UInt64) : UInt64 :=
  let r := t202 16777216 t u i h;
  if t201 16777216 t i == 0 then 0 else if r == 0 then 1 else if bget u (r + 2) == 2 then 0 else 1

-- an operand of type c of the part of row r is complete, at i (0: reject)
def t212 (u : Buf) (r c i : UInt64) (o : Buf) : Buf × Buf :=
  let q := bget u r;
  let a := bget u (r + 2);
  let b := bget u (r + 3);
  let p := bget u (r + 4);
  let e := bget u (r + 6);
  if bget u (r + 1) == 8 then
    let j := if t276 (bget u (b + 1)) c == 1 then i else 0;
    let v := bget u (a + 3);
    let w := bget u (q + 6);
    if b + 2 < (if p < 2 then bget u (a + 5) else t372 u a (p - 1)) then (t209 u q 8 a (b + 2) p 0 (bget u (r + 7)) j, if p == 0 then o else t26 o 15)
    else
      let o1 := if p == 0 then o else if p == 1 then t26 o 7 else t376 u a (p - 2) o;
      (t210 u q (bget u (q + 5)) w v (if w == 0 then j else if t276 w v == 1 then j else 0), o1)
  else (t210 u r (bget u (r + 5)) e c (if e == 0 then i else if t276 e c == 1 then i else 0), o)

-- the field row of `x :=` at i in the structure c, or 0
def t213 (t u : Buf) (c i : UInt64) : UInt64 :=
  if bget t i == 14 then if bget t (t0 t i) == 9 then if t201 16777216 t (i + 1) == 1 then
    t203 16777216 t u (i + 1) (bget u (c + 4)) (bget u (c + 5)) else 0 else 0 else 0

-- the values of the fields [a, b) of the variable at i, a `,` after (z = 0) or before (z = 1) each
def t214 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, u, a, b, i, z, o => o
  | n + 1, t, u, a, b, i, z, o =>
    if a < b then
      let c := bget u (a + 1);
      let o1 := t208 16777216 t u (bget u (c + 7)) (bget u (c + 8)) i (bget u a) (if z == 1 then t26 o 15 else o);
      t214 n t u (a + 2) b i z (if z == 1 then o1 else t26 o1 15)
    else o

-- a type at i: the position after it (0: reject), its row
def t231 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, d => i
  | n + 1, t, i, d =>
    let q := bget t i;
    if q == 7 then (if d == 0 then i else t231 n t (i + 1) (d - 1))
    else if q == 6 then t231 n t (i + 1) (d + 1)
    else if q == 3 then t231 n t (i + 1) d else if q == 16 then t231 n t (i + 1) d
    else if q == 4 then t231 n t (i + 1) d else if q < 35 then i else if q < 39 then t231 n t (i + 1) d else i
-- the row of `Option` of the type c (0: `UInt64`), from h on, or 0
def t377 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, u, h, c => 0
  | n + 1, u, h, c => if h == 0 then 0 else if bget u h == c then (if bget u (h + 2) == 2 then (if t311 u h == 2 then h else 0) else 0) else t377 n u (bget u h) c
def t232 (t u : Buf) (h i : UInt64) : UInt64 × UInt64 :=
  let p := if bget t i == 121 then i + 1 else i;
  if bget t p == 14 then
    let c := t202 16777216 t u (p + 1) h;
    let d := if t201 16777216 t (p + 1) == 0 then 0 else if c == 0 then 0 else if bget u (c + 2) == 2 then (if p == i then c else t377 16777216 u h c) else 0;
    (if d == 0 then 0 else t0 t p, d)
  else if (if p == i then 1 else 0) == 0 then
    let d := if bget t p == 3 then t377 16777216 u h 0 else 0;
    (if d == 0 then 0 else p + 1, d)
  else
    let j := t231 16777216 t i 0;
    if j == i then (0, 0) else (j, 10)

-- the words of the type of row c at [i, j)
def t233 (t u : Buf) (i j c : UInt64) (o : Buf) : Buf :=
  if c == 10 then t6 16777216 t i j o else t6 16777216 u (bget u (c + 6)) (bget u (c + 7)) o

-- the constructor named at i, `C.red` or, of the type e, `.red` (of an `Option`: `%o.none`): its type (0: none) and its number
def t312 (t u : Buf) (h e i : UInt64) : UInt64 × UInt64 :=
  let g := if t258 3 t i 0 == 2453294 then i + 4 else if (if bget t i == 1 then bget t (i + 1) else 0) == 46 then i else 0;
  let r := if g == 0 then t202 16777216 t u i h else 0;
  let d := if g == i then e else if g == 0 then (if r == 0 then 0 else if bget u (r + 2) == 2 then r else 0) else if t311 u e == 2 then e else 0;
  let x := if g == 0 then (if d == 0 then i else t200 16777216 t i (bget u (d + 1))) else g;
  let f := if t311 u d == 0 then 0 else if bget t x == 0 then 0 else if t201 16777216 t (x + 2) == 0 then 0
    else t203 16777216 t u (x + 2) (bget u (d + 10)) (bget u (d + 11));
  if f == 0 then (0, 0) else (d, (f - bget u (d + 10)) >>> 1)

-- the position after the name of a constructor at i and a word 8 for each of its fields
def t381 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i => if bget t i == 8 then t381 n t (i + 1) else i
def t382 (t : Buf) (i : UInt64) : UInt64 := t381 16777216 t (t0 t i)

-- WHICH CONSTRUCTORS HAD THEIR ARM is one number m.  A type with up to 62: a bit for each, the arms in any order; with more: how many, the arms in the order of the declaration.
-- i23: how many constructors the type c has; i24: 0 if the arm of number x may come behind m; i25: m with it; i26: m with all
def i23 (u : Buf) (c : UInt64) : UInt64 := (bget u (c + 11) - bget u (c + 10)) >>> 1
def i24 (n x m : UInt64) : UInt64 := if n < 63 then (m >>> x) &&& 1 else if x == m then 0 else 1
def i25 (n x m : UInt64) : UInt64 := if n < 63 then m ||| (k1 <<< x) else m + 1
def i26 (n : UInt64) : UInt64 := if n < 63 then (k1 <<< n) - 1 else n
-- the constructors of an arm from i up to `then`: the position after it (0: reject), and m with theirs
def t313 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, t, u, h, c, i, m => (0, m)
  | n + 1, t, u, h, c, i, m =>
    let j := t382 t i;
    let (d, x) := t312 t u h c (i + 1);
    let y := i24 (i23 u c) x m;
    let k := if bget t i == 14 then (if d == 0 then 0 else if d == c then (if y == 0 then (if t372 u c x + (j - t0 t i) * 2 == t372 u c (x + 1) then bget t j else 0) else 0) else 0) else 0;
    let a := i25 (i23 u c) x m;
    if k == 33 then (j + 1, a) else if k == 18 then t313 n t u h c (j + 1) a else (0, m)

-- the number of the constructor of the scrutinee `$` of type c: `$`, or its first field; `== $ then`
def t383 (t u : Buf) (c : UInt64) (o : Buf) : Buf := t26 (t204 t (if t311 u c < 3 then bget u (c + 1) else 0) (t260 3 9437710 o)) 0
def t384 (t u : Buf) (c : UInt64) (o : Buf) : Buf := t26 (t383 t u c (t26 o 23)) 33

-- the constructors from i on as one number: `if 1 == $ then $ else 2`
def t316 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, u, h, c, i, o => o
  | n + 1, t, u, h, c, i, o =>
    let j := t382 t i;
    let (d, x) := t312 t u h c (i + 1);
    if bget t j == 18 then t316 n t u h c (j + 1) (t26 (t383 t u c (t384 t u c (t314 x (t26 o 32)))) 34)
    else t314 x o
-- the test of the arm at i
def t317 (t u : Buf) (h c i : UInt64) (o : Buf) : Buf :=
  let z := if bget t (t382 t i) == 18 then k1 else k0;
  let o1 := t316 16777216 t u h c i (if z == 1 then t26 (t26 o 32) 6 else t26 o 32);
  t384 t u c (if z == 1 then t26 o1 7 else o1)

-- the arm at i of a match on the enum c in the part of row s; m: the constructors before; p: the type of the arms before, 0: the first arm
def t318 (t u : Buf) (s c i m p : UInt64) (o : Buf) : Buf × Buf :=
  let h := bget u (s + 5);
  let e := bget u (s + 6);
  let l := bget u (s + 7);
  let (j, a) := t313 16777216 t u h c i m;
  let o1 := if p == 0 then o else t26 o 34;
  let f := i26 (i23 u c);
  if a == f then
    (if p == 0 then t210 u s h e 0 j else t209 u s 6 p 0 0 e l j, o1)
  else
    let o2 := t317 t u h c i o1;
    (t209 u s 12 c a p e l j, o2)

-- row r is in an arm of a match on an enum, with only branches of `if` between
def t319 : Nat → Buf → UInt64 → UInt64
  | 0, u, r => 1
  | n + 1, u, r =>
    let y := bget u (r + 1);
    if y == 12 then 1 else if y == 5 then t319 n u (bget u r) else if y == 6 then t319 n u (bget u r) else 0

-- the first arm of a match on an enum, at i, in the part of row r
def t320 (t u : Buf) (r i : UInt64) (o : Buf) : Buf × Buf :=
  let h := bget u (r + 5);
  let c := bget u (h + 3);
  if (if t319 16777216 u r == 1 then 0 else if h == 0 then 0 else if bget u (h + 2) == 0 then t311 u c else 0) == 0 then (t26 u 0, o)
  else t318 t u r c i 0 0 o

-- the position after the `(`s from i on
def t324 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i => if bget t i == 6 then t324 n t (i + 1) else i

-- the name `@:T` of the identity on the type c, for `Option T` `@: T`
def t385 (t u : Buf) (c : UInt64) (o : Buf) : Buf :=
  let z := if t311 u c == 2 then 1 else 0;
  let d := if z == 1 then bget u c else c;
  let o1 := t260 5 3985880646158 o;
  t26 (t207 16777216 t (if d == 0 then 0 else bget u (d + 1)) (if z == 1 then t26 (t26 o1 1) 32 else o1)) 0

-- the type of the variable at i if it is a structure or a sum and `;` follows, else 0
def i28 (t u : Buf) (h i : UInt64) : UInt64 :=
  if bget t i == 14 then
    if bget t (t0 t i) == 13 then
      let l := t202 16777216 t u (i + 1) h;
      let c := if l == 0 then 0 else if bget u (l + 2) == 0 then (if bget t (t200 16777216 t (i + 1) (bget u (l + 1))) == 0 then bget u (l + 3) else 0) else 0;
      if c < 48 then 0 else if t311 u c < 3 then c else 0
    else 0
  else 0
-- the name `x.f` of the variable at x and the field at f
def i30 (t : Buf) (x f : UInt64) (o : Buf) : Buf := t26 (t204 t f (t207 16777216 t x (t26 o 14))) 0
-- `let x.f := y.f ;` for the field rows [a, b) of the variables at x and y, and what splits `x.f`
def i29 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, u, a, b, x, y, o => o
  | n + 1, t, u, a, b, x, y, o =>
    if a < b then
      let f := bget u a;
      let c := bget u (a + 1);
      let o1 := t26 (i30 t x f (t26 o 2)) 9;
      let o2 := t26 (t208 16777216 t u (bget u (c + 7)) (bget u (c + 8)) y f o1) 13;
      i29 n t u (a + 2) b x y (t208 16777216 t u (bget u (c + 8)) (bget u (c + 9)) x f o2)
    else o

-- `let` at i, in the part of row r
def t215 (t u : Buf) (r i : UInt64) (o : Buf) : Buf × Buf :=
  let h := bget u (r + 5);
  let g := if bget t (i + 1) == 6 then i + 2 else i + 1;
  let x := t0 t g;
  let k := bget t x;
  if t211 t u h (g + 1) == 0 then (t26 u 0, o)
  else if bget t g == 14 then
    if g == i + 2 then
      let y := t0 t (x + 1);
      let z := if k == 15 then if bget t (x + 1) == 14 then if bget t y == 7 then if bget t (y + 1) == 9 then t211 t u h (x + 2)
        else 0 else 0 else 0 else 0;
      (t209 u r 3 (g + 1) (x + 2) 0 10 1 (if z == 1 then y + 2 else 0), t6 16777216 t i (y + 2) o)
    else
      let v := if k == 9 then i28 t u h (x + 1) else 0;
      if 0 < v then
        let e := bget u (r + 6);
        let z := bsize u;
        let c := bget u (v + 1);
        let o0 := if t311 u v == 0 then o else t26 (i30 t (x + 2) c (t26 (i30 t (g + 1) c (t26 o 2)) 9)) 13;
        let o1 := i29 16777216 t u (bget u (v + 4)) (bget u (v + 5)) (g + 1) (x + 2) o0;
        (t210 (t205 u h (g + 1) 0 v) r z (if e == 0 then 10 else e) 0 (t0 t (x + 1) + 1), o1)
      else
      let (y, c) := if k == 8 then t232 t u h (x + 1) else (x, k0);
      let z := if c == 10 then 0 else bget t y;
      let e := if 2 < t311 u c then k1 else if c == 0 then 0 else if bget t (t324 16777216 t (y + 1)) == 2 then 2 else 0;
      let m := if 0 < e then k1 else if c == 0 then (if bget t (g + 2) == 36 then (if x == g + 4 then (if bget t (t324 16777216 t (y + 1)) == 14 then 0 else 2) else 0) else 0) else 0;
      let o1 := t26 (t6 16777216 t i x o) 9;
      let o2 := if e == 0 then o1 else if e == 1 then t260 5 412333638158 o1 else t26 (t385 t u c o1) 6;
      (t209 u r 2 (g + 1) m 0 c (if e == 0 then 1 else 0) (if z == 9 then y + 1 else 0), o2)
  else (t26 u 0, o)

-- the type of the name at i if it starts with a local, else 0; 1 more, so that 1 is: a local, but no such field
def t216 (t u : Buf) (h i : UInt64) : UInt64 :=
  let l := t202 16777216 t u i h;
  if l == 0 then 0 else if bget u (l + 2) == 0 then
    t206 16777216 t u (bget u (l + 3)) (t200 16777216 t i (bget u (l + 1))) + 1
  else 0

-- `(` at i in the part of row r; w: the expected type
def t217 (t u : Buf) (r i w : UInt64) (o : Buf) : Buf × Buf :=
  let q := bget t (i + 1);
  let l := bget u (r + 7);
  if (if q < 100 then k1 else if q == 115 then 1 else 0) == 1 then
    let b := if bget u (r + 1) == 8 then if bget u (r + 4) == 0 then 0 else t257 u r w else 0;
    (t209 u r 7 0 0 0 w (if b == 1 then 2 else l) (i + 1), t26 (t219 w b o) 6)
  else if (if w < 48 then 1 else t311 u w) == 0 then
    let f := bget u (w + 4);
    let p := if q == 104 then i + 3 else 0;
    let j := if q == 104 then t0 t (i + 2) else i + 2;
    let v := if q == 102 then (if f == bget u (w + 5) then 0 else f) else t213 t u w j;
    let z := if v == 0 then 1 else if q == 104 then (if bget t (i + 2) == 14 then (if t216 t u (bget u (r + 5)) p == w + 1 then 0 else 1) else 1)
      else if v == f then (if q == 103 then 1 else if q == 101 then 1 else if 104 < q then 1 else 0) else 1;
    let o1 := t214 16777216 t u f v p 0 (t26 o 6);
    let g := if q == 102 then j else t0 t j + 1;
    let c := bget u (v + 1);
    let b := t257 u r c;
    (t209 u r (if q == 102 then 9 else if q == 100 then 10 else 11) w v p c (if b == 1 then 2 else l) (if z == 1 then 0 else g), t219 c b o1)
  else (t26 u 0, o)

-- `.mk` at i
def t218 (t : Buf) (i : UInt64) : UInt64 := if t258 4 t i 0 == 3042667 then 1 else 0

-- a name from i to j in the part of row r; w: the expected type; ia: an argument is expected; m: it is a field's value in a `let`
def t220 (t u : Buf) (r i j w ia m : UInt64) (o : Buf) : Buf × Buf :=
  let h := bget u (r + 5);
  let c := t216 t u h (i + 1);
  let (e, x) := t312 t u h w (i + 1);
  if (if c == 0 then (if e == 0 then 0 else k1) else 0) == 1 then
    let o1 := t375 u e x o;
    let f := t372 u e x;
    if f == t372 u e (x + 1) then t212 u r e j (t376 u e x o1)
    else (t209 u r 8 e f (x + 2) 0 (bget u (r + 7)) (if ia == 1 then 0 else j), o1)
  else if c == 0 then
    let d := t202 16777216 t u (i + 1) h;
    let y := bget u (d + 2);
    let k := if d == 0 then 0 else if y == 2 then (if t311 u d == 0 then 2 else 0) else y;
    let f := bget u (d + 4);
    let z := if k == 0 then 0 else if k == 1 then t201 16777216 t (i + 1) else t218 t (t200 16777216 t (i + 1) (bget u (d + 1)));
    let b := if f == bget u (d + 5) then if bget u (d + 3) < 48 then m else 0 else 0;
    let o1 := if k == 2 then t26 o 6 else t6 16777216 t i j (t219 w b o);
    if f == bget u (d + 5) then t212 u r (bget u (d + 3)) (if z == 1 then j else 0) (t223 b o1)
    else (t209 u r 8 d f (k - 1) 0 (if k == 2 then bget u (r + 7) else 0) (if ia == 1 then 0 else if z == 1 then j else 0), o1)
  else
    let l := t202 16777216 t u (i + 1) h;
    let y := if c < 49 then m else 0;
    let o1 := t266 16777216 t u (bget u (c + 6)) (bget u (c + 7)) (bget u (l + 3)) i (t263 16777216 t (i + 1)) (t219 w y o);
    t212 u r (c - 1) (if c == 1 then 0 else j) (t223 y o1)

-- the number of arguments of the primitive q, 9: it is none
def t221 (q : UInt64) : UInt64 :=
  if q == 43 then 0 else if q == 39 then 1 else if q == 41 then 1 else if q == 44 then 1 else if q == 46 then 3
  else if q < 40 then 9 else if q < 48 then 2 else 9

-- a binary operator
def t225 (q : UInt64) : UInt64 :=
  if q < 10 then 0 else if q < 13 then 1 else if q == 22 then 1 else if q < 24 then 0 else if q < 30 then 1 else 0

-- the type c is `Bool`
def t322 (t u : Buf) (c : UInt64) : UInt64 :=
  if t311 u c == 0 then 0
  else
    let x := bget u (c + 1);
    if bget t x == 1 then (if bget t (x + 1) == 37 then (if bget t (x + 2) == 0 then 1 else 0) else 0) else 0

-- a step where an operand must come, at the token from i to j (0: reject), in the part of row r
def t224 (t u : Buf) (r i j : UInt64) (o : Buf) : Buf × Buf :=
  let q := bget t i;
  let y := bget u (r + 1);
  let w := if y == 8 then bget u (bget u (r + 3) + 1) else bget u (r + 6);
  let z := if y == 8 then (if bget u (r + 4) == 0 then 0 else if w == 47 then k1 else if bget u (r + 7) == 1 then k1 else 0) else 0;
  if q == 5 then t212 u r 10 j (t223 z (t6 16777216 t i j (t219 w z o)))
  else if q == 14 then t220 t u r i j w (if y == 8 then 1 else 0) z o
  else if q == 6 then t217 t u r i w o
  else if q == 30 then t212 u r 10 (if bget t j == 31 then j + 1 else 0) (t223 z (t26 (t26 (t219 w z o) 30) 31))
  else if q == 43 then t212 u r 10 j (t223 z (t26 (t219 w z o) 43))
  else if q == 115 then (t210 u r (bget u (r + 5)) (bget u (r + 6)) 0 (if t322 t u w == 1 then j else 0), o)
  else if y == 8 then (t26 u 0, o)
  else if q == 2 then (if bget u (r + 7) == 2 then (t26 u 0, o) else t215 t u r i o)
  else if q == 32 then (t209 u r 4 0 0 0 0 0 j, t26 o 32)
  else if q == 109 then t320 t u r j o
  else
    let k := t221 q;
    (t209 u r 8 10 (10 - k * 2) 0 0 0 (if k == 9 then 0 else j), t26 o q)

-- after field b of the structure a, at the word q at i; y: 9 `⟨ ⟩`, 10 `{ }`, 11 `{ q with }`; r: the row of the part around it
def t226 (t u : Buf) (r i q y a b p : UInt64) (o : Buf) : Buf × Buf :=
  let e := bget u (a + 5);
  let f := b + 2;
  if q == 15 then
    let v := if y == 9 then (if f < e then f else 0) else t213 t u a (i + 1);
    let z := if y == 11 then (if b < v then 1 else 0) else if v == f then 1 else 0;
    let o1 := t214 16777216 t u f v p 0 (t26 o 15);
    let g := if y == 9 then i + 1 else t0 t (i + 1) + 1;
    let w := bget u (v + 1);
    let c := t257 u r w;
    (t209 u r y a v p w (if c == 1 then 2 else bget u (r + 7)) (if z == 0 then 0 else g), t219 w c o1)
  else
    let z := if q == (if y == 9 then 103 else 101) then if y == 11 then bget t (i + 1) else if f == e then bget t (i + 1) else 0 else 0;
    let o1 := t26 (t214 16777216 t u f e p 1 o) 7;
    t212 u r a (if z == 7 then i + 2 else 0) o1

-- the same in a condition, not at `then`: a comparison, or the test 114 that an operand is `true`
def t323 (t u : Buf) (r h cu q j : UInt64) (o : Buf) : Buf × Buf :=
  let b := t322 t u cu;
  if q == 114 then (t210 u r h cu cu (if b == 1 then j else 0), t314 1 (t26 o 23))
  else (t210 u r h cu 0 (if (if cu == 10 then k1 else if cu == 47 then k1 else if q == 23 then (if t311 u cu == 4 then 1 else 0) else 0) == 1 then (if q == 23 then j else if q == 20 then j else if q == 60 then j else 0) else 0), t26 o q)

-- a step after an operand of type cu, at the word q at i, in the part y a b of row r; s: the row of the part around it
def t228 (t u : Buf) (r s i q cu y a b : UInt64) (o : Buf) : Buf × Buf :=
  let h := bget u (s + 5);
  let e := bget u (s + 6);
  let e1 := if e == 0 then 10 else e;
  let z := bsize u;
  let j := i + 1;
  if y == 2 then
    let o1 := t208 16777216 t u (bget u (cu + 8)) (bget u (cu + 9)) a 0 (t26 (if b == 1 then t26 o 7 else o) 13);
    let k := if b == 2 then t311 u cu else 0;
    (t210 (t205 u h a 0 cu) s z e1 0 (if q == 13 then (if k == 0 then j else 0) else 0), o1)
  else if y == 3 then (t210 (t205 (t205 u h a 0 10) z b 0 10) s (z + 4) e1 0 (if q == 13 then j else 0), t26 o 13)
  else if (if q == 33 then y else if q == 34 then y - 1 else 0) == 4 then
    (t209 u s (y + 1) (if y == 4 then 0 else cu) 0 0 e (bget u (s + 7)) j, t26 o q)
  else if y == 4 then t323 t u r h cu q j o
  else if y < 8 then
    if q == 7 then t212 u s cu (if y == 7 then j else 0) (if y == 7 then t222 u r s (t26 o 7) else t26 o 7)
    else (t210 u r h 10 0 (if y == 7 then (if q == 15 then (if cu < 48 then (if bget u (r + 6) < 11 then j else 0) else 0) else 0) else 0), t26 o q)
  else if y == 12 then
    let p := bget u (r + 4);
    if (if q == 110 then (if p == 0 then k1 else t276 p cu) else 0) == 0 then (t26 u 0, o)
    else if bget t j == 34 then (t209 u s 6 cu 0 0 e (bget u (s + 7)) (j + 1), t26 o 34)
    else t318 t u s a j b cu o
  else t226 t u s i q y a b (bget u (r + 4)) (t222 u r s o)

-- a body ends at the word q (the end of the text included, bget = 0)
def t229 (t : Buf) (i q : UInt64) : UInt64 :=
  if i < bsize t then (if q == 18 then 1 else if q == 1 then 1 else if q == 105 then 1 else if q == 107 then 1 else 0) else 1

-- the loop over an expression: it ends at the last word (0: reject)
def t230 : Nat → Buf → Buf → Buf → Buf × Buf
  | 0, t, u, o => (t26 u 0, o)
  | n + 1, t, u, o =>
    let r := bsize u - 10;
    let i := bget u (r + 9);
    let q := bget t i;
    let y := bget u (r + 1);
    let a := bget u (r + 2);
    let c := bget u (r + 8);
    let s := bget u r;
    if i == 0 then (t26 u 0, o)
    else if 16777216 < r then (t26 u 0, o)
    else if (if c == 0 then 0 else if t225 q == 1 then 0 else if y == 1 then t229 t i q else 0) == 1 then (u, o)
    else
      let (u1, o1) := if c == 0 then t224 t u r i (t0 t i) o
        else if t225 q == 1 then
          (t210 u r (bget u (r + 5)) 10 0 (if c == 10 then (if bget u (r + 6) < 11 then i + 1 else 0) else 0), t26 o q)
        else if y == 6 then (t210 u s (bget u (s + 5)) (bget u (s + 6)) a (if t276 a c == 1 then i else 0), o)
        else t228 t u r s i q c y a (bget u (r + 3)) o;
      t230 n t u1 o1

-- the names `a b …` from i on become fields of type c
def t234 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i => if bget t i == 14 then if t0 t i == 0 then i else t234 n t (t0 t i) else i
def t235 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, j, c, u => u
  | n + 1, t, i, j, c, u => if i < j then t235 n t (t0 t i) j c (t26 (t26 u (i + 1)) c) else u

-- the groups `( a b : T )` from i on as field rows: the position after them (0: reject)
def t236 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → UInt64 × Buf × Buf
  | 0, t, h, i, u, o => (0, u, o)
  | n + 1, t, h, i, u, o =>
    if bget t i == 6 then
      let j := t234 16777216 t (i + 1);
      let (r, c) := t232 t u h (j + 1);
      if (if bget t j == 8 then (if r == 0 then 0 else bget t r) else 0) == 7 then
        let o1 := t26 (t233 t u (j + 1) r c (t6 16777216 t i (j + 1) o)) 7;
        t236 n t h (r + 1) (t235 16777216 t (i + 1) j c u) o1
      else (0, u, o)
    else (i, u, o)

-- `T → … → R` from i on as field rows without a name: the position after it (0: reject)
def t237 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → UInt64 × Buf × Buf
  | 0, t, h, i, u, o => (0, u, o)
  | n + 1, t, h, i, u, o =>
    let (r, c) := t232 t u h i;
    if r == 0 then (0, u, o)
    else
      let o1 := t233 t u i r c o;
      if bget t r == 17 then t237 n t h (r + 1) (t26 (t26 u 0) c) (t26 o1 17) else (r, t26 (t26 u 0) c, o1)

-- `, a , b =>` from i on as field rows of the types of the rows [a, b): the position after it (0: reject)
def t238 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, i, a, b, u => (0, u)
  | n + 1, t, i, a, b, u =>
    if bget t i == 19 then (if a == b then (i + 1, u) else (0, u))
    else if (if bget t i == 15 then (if a < b then bget t (i + 1) else 0) else 0) == 14 then
      let c := bget u (a + 1);
      t238 n t (t0 t (i + 1)) (a + 2) b (t26 (t26 u (i + 2)) c)
    else (0, u)

-- the field rows [a, b) become locals, split into their fields; then the body from i on, of type c
def t239 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf × Buf
  | 0, t, h, a, b, c, i, u, o => (t26 u 0, o)
  | n + 1, t, h, a, b, c, i, u, o =>
    if a < b then
      let x := bget u a;
      let v := bget u (a + 1);
      if t211 t u h x == 1 then
        let z := bsize u;
        let o1 := t208 16777216 t u (bget u (v + 8)) (bget u (v + 9)) x 0 o;
        t239 n t z (a + 2) b c i (t205 u h x 0 v) o1
      else (t26 u 0, o)
    else t230 16777216 t (t26 (t26 (t26 (t26 (t26 (t26 (t205 u 0 1 0 0) 0) h) c) 0) 0) i) o

-- `a , b ,` from i on as field rows of the types of the rows from a on, before b: the position after them, the next row
def t159 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → UInt64 × UInt64 × Buf
  | 0, t, i, a, b, u => (i, a, u)
  | n + 1, t, i, a, b, u =>
    let j := t0 t i;
    if (if a < b then if bget t i == 14 then if j == 0 then 0 else bget t j else 0 else 0) == 15 then
      let c := bget u (a + 1);
      t159 n t (j + 1) (a + 2) b (t26 (t26 u (i + 1)) c)
    else (i, a, u)

-- a clause at i with parameters of the types of the rows [a, b) and the result type v; z = 1: `| … n + 1 …`, else `| … 0 …`
def t241 (t : Buf) (h i z a b v : UInt64) (u o : Buf) : Buf × Buf :=
  let f := bsize u;
  let (e, y) := t159 16777216 t (i + 1) a b u;
  let (a1, u0) := y;
  let j := t0 t e;
  let w := if z == 1 then j + 1 else e;
  let (q, u1) := t238 16777216 t (w + 9) (a1 + 2) b u0;
  let k := if bget t i == 18 then if j == 0 then 0 else if (if z == 1 then bget t j else 10) == 10 then
      if bget t e == (if z == 1 then 14 else 5) then if bget t w == 5 then
      if (bget t (w + 1) ^^^ z) ||| bget t (w + 2) ||| bget t (w + 3) ||| bget t (w + 4) ||| bget t (w + 5) ||| bget t (w + 6) |||
        bget t (w + 7) ||| bget t (w + 8) == 0 then q else 0 else 0 else 0 else 0 else 0;
  let u2 := if z == 1 then t26 (t26 u1 (e + 1)) 10 else u1;
  t239 16777216 t h f (bsize u2) v k u2 (t6 16777216 t i q o)

-- Lean refuses a field with the name at i (`TypSpec.badFld`; by the first 5 characters, so a few more names are refused)
def t245 (t : Buf) (i : UInt64) : UInt64 :=
  let v := t258 5 t i 0;
  if v == 28011 then 1 else if v == 427155223109 then 1 else if v == 7497059 then 1 else if v == 491327278958 then 1 else if v == 426836714867 then 1
  else if v == 427155223113 then 1 else if v == 474313092974 then 1 else if v == 409958185573 then 1 else if v == 478457782644 then 1 else 0

-- the type of a field at i: the position after it (0: reject), its row
def t278 (t u : Buf) (h i : UInt64) : UInt64 × UInt64 :=
  let k := bget t i;
  if (if k == 14 then 1 else if k == 121 then 1 else 0) == 1 then t232 t u h i else if k == 35 then (i + 1, k0 + 47) else if k == 36 then (i + 1, k0 + 27)
  else if k == 37 then (if bget t (i + 1) == 38 then i + 2 else 0, k0 + 37) else if k == 4 then (i + 1, k0 + 37) else (if k == 3 then i + 1 else 0, k0 + 10)

-- the fields `x : T` from i on as field rows, the first of them at a: the position after them (0: reject)
def t246 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, h, i, a, u => (0, u)
  | n + 1, t, h, i, a, u =>
    let j := t0 t i;
    if (if bget t i == 14 then bget t j else 0) == 8 then
      let (r, c) := t278 t u h (j + 1);
      let z := if r == 0 then 0 else if t245 t (i + 1) == 1 then 0
        else if t203 16777216 t u (i + 1) a (bsize u) == 0 then t211 t u h (i + 1) else 0;
      if z == 1 then t246 n t h r a (t26 (t26 u (i + 1)) c) else (0, u)
    else (i, u)

-- the types (z = 0: `×` between them) or the values (z = 1: `,`) of the fields [a, b)
def t247 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, z, u => u
  | n + 1, t, a, b, z, u =>
    if a < b then
      let c := bget u (a + 1) + 6 + z;
      let u1 := t244 16777216 t (bget u c) (bget u (c + 1)) (bget u a) u;
      t247 n t (a + 2) b z (if a + 2 < b then t26 u1 (16 - z) else u1)
    else u

-- the name `H` (j = 0) or `H.$…$` with j dollar signs
def t248 (j : UInt64) (u : Buf) : Buf :=
  if j == 0 then t26 (t26 u 256) 0 else t26 (t52 16777216 j (t26 (t26 (t26 u 256) 1) 46)) 0
-- the field at x of `H`
def t243 (t : Buf) (x : UInt64) (u : Buf) : Buf := t26 (t204 t x (t26 u 256)) 0

-- the `let`s that split `t248 j` into the fields [a, b)
def t249 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, j, u => u
  | n + 1, t, a, b, j, u =>
    let x := bget u a;
    let y := bget u (a + 2);
    if a + 2 < b then
      let u1 := t26 (t243 t x (t26 (t26 u 2) 6)) 15;
      let u2 := t26 (t248 j (t26 (t26 (if a + 4 == b then t243 t y u1 else t248 (j + 1) u1) 7) 9)) 13;
      if a + 4 == b then u2 else t249 n t (a + 2) b (j + 1) u2
    else t26 (t248 j (t26 (t243 t x (t26 u 2)) 9)) 13

-- the splits of the fields [a, b) that are structures
def t250 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, u => u
  | n + 1, t, a, b, u =>
    if a < b then
      let c := bget u (a + 1);
      t250 n t (a + 2) b (t244 16777216 t (bget u (c + 8)) (bget u (c + 9)) (bget u a) u)
    else u

-- the templates and the row of the type of kind k at x with the fields [a, b) and the constructors z
def t252 (t : Buf) (h x a b k : UInt64) (z u : Buf) : Buf :=
  let u1 := t26 (t247 16777216 t a b 0 (t26 u 6)) 7;
  let p := bsize u1;
  let u2 := t26 (t247 16777216 t a b 1 (t26 u1 6)) 7;
  let q := bsize u2;
  let u3 := t250 16777216 t a b (t249 16777216 t a b 0 u2);
  let r := bsize u3;
  let u4 := t6 16777216 z 2 (bsize z) u3;
  let s := bsize u4;
  t26 (t26 (t26 (t205 (t205 (t26 (t26 u4 h) x) 2 s (if k == 0 then a else a + 2) b) b p q r) r) s) k

-- the fields `a c@1 b c@2 …` from i on: the position after them (0: reject); as field rows of type c
def t378 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, u, h, i => 0
  | n + 1, t, u, h, i =>
    let j := t0 t i;
    if bget t i == 14 then (if (if bget t j == 14 then (if t201 16777216 t (j + 1) == 0 then 0 else t211 t u h (i + 1)) else 0) == 1 then t378 n t u h (t0 t j) else 0) else i
def t379 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, j, c, u => u
  | n + 1, t, i, j, c, u =>
    if i < j then
      let m := t0 t i;
      t379 n t (t0 t m) j c (t26 (t26 u (m + 1)) c)
    else u
-- the groups `( a c@1 b c@2 : T ) …` from i on as field rows: the position after them (0: reject)
def t380 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 × Buf
  | 0, t, h, i, u => (0, u)
  | n + 1, t, h, i, u =>
    if bget t i == 6 then
      let j := t378 16777216 t u h (i + 1);
      let (r, c) := t278 t u h (j + 1);
      if (if bget t j == 8 then (if r == 0 then 0 else if c == 27 then 0 else if c == 37 then 0 else if c == 47 then 0 else bget t r) else 0) == 7 then
        t380 n t h (r + 1) (t379 16777216 t (i + 1) j c u)
      else (0, u)
    else (i, u)
-- the constructors from i on: the position after them (0: reject), their field rows after u, their rows after z
def t310 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → UInt64 × Buf × Buf
  | 0, t, h, i, u, z => (0, u, z)
  | n + 1, t, h, i, u, z =>
    if bget t i == 14 then
      if (if t245 t (i + 1) == 1 then 0 else if t203 16777216 t z (i + 1) 2 (bsize z) == 0 then t201 16777216 t (i + 1) else 0) == 1 then
        let (j, u1) := t380 16777216 t h (t0 t i) u;
        if j == 0 then (0, u1, z) else t310 n t h j u1 (t26 (t26 z (i + 1)) (bsize u1))
      else (0, u, z)
    else (i, u, z)
-- the row of the enum of kind k at x with the constructors z: the templates of the plain types, no fields
def t321 (h x k : UInt64) (z u : Buf) : Buf :=
  let b := bsize u;
  let u1 := t6 16777216 z 2 (bsize z) u;
  let s := bsize u1;
  t26 (t26 (t26 (t205 (t205 (t26 (t26 u1 h) x) 2 s b b) 1 2 4 4) b) s) k

-- `let x : T := let …` (also after `(`s) occurs from i on, for the type c: then it needs `@:T`
def t386 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, u, h, c, i => 0
  | n + 1, t, u, h, c, i =>
    if i < bsize t then
      let j := t0 t i;
      let (r, d) := if bget t i == 8 then t232 t u h j else (k0, k0);
      if j == 0 then 0
      else if (if r == 0 then 0 else if d == c then (if bget t r == 9 then bget t (t324 16777216 t (r + 1)) else 0) else 0) == 2 then 1
      else t386 n t u h c j
    else 0
-- its def, if it is needed
def t387 (t u : Buf) (c i : UInt64) (o : Buf) : Buf :=
  if t386 16777216 t u c c i == 0 then o
  else
    let a := bget u (c + 6);
    let b := bget u (c + 7);
    let o1 := t260 6 281487996099590 (t385 t u c (t26 o 1));
    t260 5 13019388937 (t6 16777216 u a b (t260 2 4103 (t6 16777216 u a b o1)))

-- the row of `Option` of the type c, after h; its names are those of `DotSpec.OPT` at the start of the text
def t388 (t : Buf) (h c : UInt64) (u : Buf) : Buf :=
  let a := bsize u;
  t252 t h 3 a (a + 4) 2 (t205 (t26 (t26 bnew 0) 0) 10 (a + 2) 20 (a + 4)) (t205 u 3 10 35 c)

-- the type c is declared, the text goes on at i: the row of its `Option` and the defs `@:T`
def t389 (t : Buf) (c i : UInt64) (u o : Buf) : Buf × Buf :=
  let o1 := if 2 < t311 u c then o else t387 t u c i o;
  if (if 16777216 < bsize u then 0 else bget u 0) == 1 then
    let u1 := t388 t c c u;
    (u1, t387 t u1 (bsize u1 - 13) i o1)
  else (u, o1)

-- the fuel loop at i, `j` after its name: the rows (the last word: the position after it, 0: reject), the text, the new h
def t261 (t : Buf) (h i j : UInt64) (u o : Buf) : Buf × Buf × UInt64 :=
  let a := bsize u;
  let (r, z) := t237 16777216 t h (j + 1) u (t6 16777216 t i (j + 1) o);
  let (u1, o1) := z;
  let b := bsize u1 - 2;
  let v := bget u1 (b + 1);
  let (u2, o2) := t241 t h r 0 a b v u1 o1;
  let d := bsize u2;
  let r2 := bget u2 (d - 1);
  let (u3, o3) := t241 t d r2 1 a b v (t26 (t26 (t205 u2 h (i + 2) 1 v) a) b) o2;
  (u3, o3, d)

-- any other def at i: the rows, the text, the new h, the position after it (0: reject)
def t262 (t : Buf) (h i j : UInt64) (u o : Buf) : Buf × Buf × UInt64 × UInt64 :=
  let a := bsize u;
  let (r, z) := t236 16777216 t h j u (t6 16777216 t i j o);
  let (u1, o1) := z;
  let b := bsize u1;
  let (s, v) := t232 t u1 h (r + 1);
  let o3 := t26 (t233 t u1 (r + 1) s v (t26 o1 8)) 9;
  let (u2, o2) := t239 16777216 t h a b v (if bget t r == 8 then (if bget t s == 9 then s + 1 else 0) else 0) u1 o3;
  let d := bsize u2;
  let r2 := bget u2 (d - 1);
  (t26 (t26 (t205 u2 h (i + 2) 1 v) a) b, o2, d, r2)

-- the declarations from i on (0: reject); `y0`: the empty list
def t253 : Nat → Buf → Buf → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, t, y0, h, i, u, o => bnew
  | n + 1, t, y0, h, i, u, o =>
    let q := bget t i;
    let j := t0 t (i + 1);
    let a := bsize u;
    if i == 0 then bnew
    else if i < bsize t then
      if (if bget t (i + 1) == 14 then if j == 0 then 0 else if 16777216 < a then 0
        else if t202 16777216 t u (i + 2) h == 0 then t201 16777216 t (i + 2) else 0 else 0) == 0 then bnew
      else if q == 105 then
        let (r, u1) := t246 16777216 t h (j + 1) a u;
        let b := bsize u1;
        let e := if b == a + 2 then (if bget u1 (a + 1) == 37 then 0 else r) else r;
        let k := if bget t j == 106 then if j4 t (i + 2) == 1 then 0
          else if j9 (j1 16777216 t (i + 2) 0) == 1 then 0 else if a == b then 0 else e else 0;
        let u2 := t252 t h (i + 2) a b 0 y0 u1;
        let (u3, o3) := t389 t (bsize u2 - 13) k u2 o;
        t253 n t y0 (bsize u3 - 13) k u3 o3
      else if q == 107 then
        let (r, y) := t310 16777216 t h (j + 1) (t26 (t26 u (i + 2)) 10) (t26 (t26 bnew 0) 0);
        let (u1, z) := y;
        let b := bsize u1;
        let w := bget t j;
        let k := if (if w == 106 then k1 else if w == 116 then 1 else if w == 118 then 1 else 0) == 1 then if j4 t (i + 2) == 1 then 0
          else if j9 (j1 16777216 t (i + 2) 0) == 1 then 0 else if bsize z == 2 then 0 else if 490 < bsize z then 0 else r else 0;
        let u2 := if b == a + 2 then t321 h (i + 2) (if w == 106 then 3 else 4) z u1 else t252 t h (i + 2) a b 1 z u1;
        let (u3, o3) := t389 t (bsize u2 - 13) k u2 o;
        t253 n t y0 (bsize u3 - 13) k u3 o3
      else if q == 1 then
        let (g, c) := t232 t u h (j + 1);
        if (if bget t j == 8 then bget t g else 0) == 17 then
          let (u1, z) := t261 t h i j u o;
          let (o1, d) := z;
          t253 n t y0 d (bget u1 (bsize u1 - 1)) u1 o1
        else
          let (u1, z) := t262 t h i j u o;
          let (o1, y) := z;
          let (d, r) := y;
          t253 n t y0 d r u1 o1
      else bnew
    else o

-- nothing for this stage: no word of it, no name with a dot (0: there is something, or a malformed token)
def t254 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if t0 t i == 0 then 0 else if 99 < bget t i then 0
      else if (if bget t i == 14 then t201 16777216 t (i + 1) else 1) == 1 then t254 n t (t0 t i) else 0
    else 1

-- the name token of m words with the character x, for m = 6 after an `@`, occurs: `@` (4, 64), `&` (4, 38), `@b` (6, 98), `@l` (6, 108)
def t256 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, i, m, x => 0
  | n + 1, t, i, m, x =>
    if i < bsize t then
      let j := t0 t i;
      if j == 0 then 0
      else if (if j == i + m then (if bget t i == 14 then (if (if m == 4 then 64 else bget t (i + 2)) == 64 then bget t (i + m - 2) else 0) else 0) else 0) == x then 1
      else t256 n t j m x
    else 0

-- the rows of the plain types: 10, `Buf` 27, `List UInt8` 37, each after its templates, `Nat` 47, before them; at 4 three field rows for the arguments of the primitives
def t259 (g : UInt64) : Buf := t260 4 67126844 (t260 7 1082908522505068041 (t260 7 1859056315914 (t260 7 181446425337409047 (t260 7 379006744684925440 (t260 7 17597296017664 (t260 7 648659358976316426 (t260 7 180460644446240778 (t260 6 687194898435 (t26 bnew g)))))))))

-- the identity with the name c is not needed (1): it is in the text t before this stage, or not in the text o after it
def t391 (t o : Buf) (c : UInt64) : UInt64 := if t256 16777216 t 0 4 c == 1 then 1 else if t256 16777216 o 0 4 c == 1 then 0 else 1

-- the defs of `@`, `&`, `@b`, `@l`; the first two not if a, d is 1, the others if b, c is
def t277 (a d b c : UInt64) (e : Buf) : Buf :=
  let o := t136 (t136 e a 64 3) d 38 35;
  let p := if b == 1 then t26 (t260 7 1747432803081916423 (t260 7 648799834337451014 (t260 7 3448145774386177 o))) 0 else o;
  if c == 1 then t260 2 99 (t260 7 18507873097351694 (t260 7 162375890477784079 (t260 7 3448139064804361 (t260 7 685849515832920592 (t260 7 54324683524545542 (t260 7 3799989495274497 p))))))
  else p

-- the types stage
def t255 (t : Buf) : Buf :=
  if t254 16777216 t 0 == 1 then t
  else
    let z := t6 16777216 t 0 (bsize t) (t26 bnew 0);
    let g := t390 16777216 t t366 0 0;
    let u := t259 g;
    let u1 := if g == 1 then t388 z 0 10 u else u;
    let h := if g == 1 then bsize u1 - 13 else 0;
    let i := if g == 1 then k1 + 50 else 1;
    let o := t253 16777216 z bnew h i u1 (if g == 1 then t387 z u1 h i bnew else bnew);
    let r := t6 16777216 o 0 (bsize o) (t277 (t391 t o 64) (t391 t o 38) (t256 16777216 o 0 6 98) (t256 16777216 o 0 6 108) bnew);
    if (if bsize t < 16777215 then bsize r else 16777216) < 16777216 then r else bnew

/-- the first word after the scope lines (`t392`), the constant texts `i22`, the propositional spellings `t138`, the desugaring `t92`, the ascription stage `t137`, then the def-name check `j10` (NameC.lean), then the types, then `Bytes` (`i0`, Byt.lean).  A stage before the types is one
more call: `i0 (t255 (… a))` -/
def t10 (y : Buf) : Buf :=
  if t392 (bget y (i14 16777216 y 0 - 1)) == 1 then
    let a := t137 (t92 (t138 16777216 (i22 y) 0 0 0));
    if j10 a == 1 then i0 (t255 a) else bnew
  else bnew

end C

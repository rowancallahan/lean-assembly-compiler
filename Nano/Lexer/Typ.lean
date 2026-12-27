/- Nano/Lexer/Typ: the TYPES stage `t255` (specification: `TypSpec.tyDs`, Nano/Lexer/TypSpec.lean; Testing/notes/
STRUCT_NATIVE.md), in nano source.  Token words in, token words out, or the EMPTY Buf: reject.
A name is the position of its characters `(1 b)* 0` in `t`.  TABLES, only appended to (rows of words):
* `s` structures: name, first field row, number of fields, and in `g` from / to: type, value, split; first code in `c` (10)
* `f` fields: name, type code, value in `g` from / to (4);  `g`: the templates (256: the hole)
* `d` defs: name, first parameter code in `c`, their number, result code (4);  `c`: type codes, first `1 1 1` (primitives)
WORKING STACKS: `e` the locals, name and code (2), `en` of them; `k` the open parts, `kn` of them (7 words: tag, a, b, p, and the
saved expected type, `en` and `l`).  Tags: 1 body, 2 `let x :=` (a), 3 `let (x, y) :=` (a, b), 4 condition, 5 `then`,
6 `else` (a: the type of the `then` branch), 7 `(`, 8 arguments (a: the next code, b: how many, p: 2 * result, + 1 for `P.mk`),
9 `⟨` and 10 `{` (a: type, b: field), 11 `{ p with` (a: type, b: field, p: the name).
A STEP (`t224` where an operand must come, `t228` after one) returns: the next position (0: reject), a tag, a, b, p, the
expected type, `l`, the output.  Tag 0: an operand of type `a` is complete; else the part to open (`t224`) or to put in the
place of the innermost one (`t228`); 12, 13: a `let` value is complete.  `t230` is the loop; `m` = 1: an operand of
type `cu` is complete and has not been compared with the expected type yet. -/
import Nano.Lexer.Dsg
set_option linter.unusedVariables false
namespace C

-- the piece of a name at i is the whole name at b: the position after it (its closing 0 or its dot), else 0
def t200 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, b => 0
  | n + 1, t, i, b =>
    if bget t b == 0 then (if bget t i == 0 then i else if bget t (i + 1) == 46 then i else 0)
    else if bget t i == 0 then 0
    else if bget t (i + 1) == bget t (b + 1) then t200 n t (i + 2) (b + 2) else 0

-- no dot in the name at i
def t201 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i => if bget t i == 0 then 1 else if bget t (i + 1) == 46 then 0 else t201 n t (i + 2)

-- the innermost local, of the first en, named by the piece at i: its number + 1, or 0
def t202 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, e, i, en => 0
  | n + 1, t, e, i, en =>
    if en == 0 then 0 else if t200 16777216 t i (bget e (en * 2 - 2)) == 0 then t202 n t e i (en - 1) else en

-- the row j or later, up to m, of w words in b that is named by the piece at i: its number + 1, or 0
def t203 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, b, w, i, j, m => 0
  | n + 1, t, b, w, i, j, m =>
    if j < m then if t200 16777216 t i (bget b (j * w)) == 0 then t203 n t b w i (j + 1) m else j + 1 else 0

-- the code of the structure whose name is the whole name at i, or 0
def t204 (t s : Buf) (sn i : UInt64) : UInt64 :=
  let j := t203 16777216 t s 10 i 0 sn;
  if t201 16777216 t i == 0 then 0 else if j == 0 then 0 else j + 1

-- the row + 1 in f of field i (its piece) of the structure of code c, or 0
def t205 (t s f : Buf) (c i : UInt64) : UInt64 :=
  if c < 2 then 0 else
  let r := bget s (c * 10 - 19);
  t203 16777216 t f 4 i r (r + bget s (c * 10 - 18))

-- the type of the path that goes on at i (a closing 0 or a dot) from type c, or 0
def t206 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64
  | 0, t, s, f, c, i => 0
  | n + 1, t, s, f, c, i =>
    if bget t i == 0 then c else
    let r := t205 t s f c (i + 2);
    if r == 0 then 0 else t206 n t s f (bget f (r * 4 - 3)) (t200 16777216 t (i + 2) (bget f (r * 4 - 4)))

-- the characters of the name at i, without the closing 0
def t207 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => o
  | n + 1, t, i, o => if bget t i == 0 then o else t207 n t (i + 2) (bpush (bpush o (bget t i)) (bget t (i + 1)))

-- the template g[a, b) with the name at i in its holes
def t208 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, g, a, b, i, o => o
  | n + 1, t, g, a, b, i, o =>
    if a < b then t208 n t g (a + 1) b i (if bget g a == 256 then t207 16777216 t i (bpush o 14) else bpush o (bget g a)) else o

-- a part of the expression on the stack
def t209 (k : Buf) (kn a0 a1 a2 a3 a4 a5 a6 : UInt64) : Buf :=
  let q := kn * 7;
  t18 (t18 (t18 (t18 (t18 (t18 (t18 k q a0) (q + 1) a1) (q + 2) a2) (q + 3) a3) (q + 4) a4) (q + 5) a5) (q + 6) a6

-- a local
def t210 (e : Buf) (en x c : UInt64) : Buf := t18 (t18 e (en * 2) x) (en * 2 + 1) c

-- a def, a parameter or a let may bind the name at i
def t211 (t s : Buf) (sn i : UInt64) : UInt64 :=
  if t201 16777216 t i == 0 then 0 else if t203 16777216 t s 10 i 0 sn == 0 then 1 else 0

-- the values of the fields of rows [a, b) of the variable at i, a `,` after (z = 0) or before (z = 1) each
def t212 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, f, g, a, b, i, z, o => o
  | n + 1, t, f, g, a, b, i, z, o =>
    if a < b then
      let o1 := t208 16777216 t g (bget f (a * 4 + 2)) (bget f (a * 4 + 3)) i (if z == 1 then bpush o 15 else o);
      t212 n t f g (a + 1) b i z (if z == 1 then o1 else bpush o1 15)
    else o

-- the row + 1 of the field in `x :=` at i, or 0
def t213 (t s f : Buf) (c i : UInt64) : UInt64 :=
  if bget t i == 14 then
    let j := t0 t i;
    if j == 0 then 0 else if bget t j == 9 then if t201 16777216 t (i + 1) == 0 then 0 else t205 t s f c (i + 1) else 0
  else 0

-- reject (the push only makes `o` an owned buffer for the ownership check)
def t214 (o : Buf) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf := (0, 0, 0, 0, 0, 0, 0, bpush o 0)

-- `let` at i
def t215 (t s : Buf) (sn i : UInt64) (o : Buf) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  if bget t (i + 1) == 6 then
    let x := t0 t (i + 2);
    let y := t0 t (x + 1);
    if bget t (i + 2) == 14 then if x == 0 then t214 o else if bget t x == 15 then if bget t (x + 1) == 14 then
      if y == 0 then t214 o else if bget t y == 7 then if bget t (y + 1) == 9 then
        if t211 t s sn (i + 3) == 0 then t214 o else if t211 t s sn (x + 2) == 0 then t214 o
        else (y + 2, 3, i + 3, x + 2, 0, 1, 1, t6 16777216 t i (y + 2) o)
      else t214 o else t214 o
    else t214 o else t214 o else t214 o
  else if bget t (i + 1) == 14 then
    let x := t0 t (i + 1);
    if x == 0 then t214 o else if t211 t s sn (i + 2) == 0 then t214 o
    else if bget t x == 9 then (x + 1, 2, i + 2, 0, 0, 0, 1, t6 16777216 t i (x + 1) o)
    else if bget t x == 8 then if bget t (x + 1) == 14 then
      let y := t0 t (x + 1);
      let c := t204 t s sn (x + 2);
      if y == 0 then t214 o else if c == 0 then t214 o
      else if bget t y == 9 then (y + 1, 2, i + 2, 0, 0, c, 1, bpush (t6 16777216 t i x o) 9) else t214 o
    else t214 o else t214 o
  else t214 o

-- the type of the name at i if it starts with a local, else 0; 1 more, so that 1 is: a local, but no such field
def t216 (t s f e : Buf) (en i : UInt64) : UInt64 :=
  let l := t202 16777216 t e i en;
  if l == 0 then 0 else t206 16777216 t s f (bget e (l * 2 - 1)) (t200 16777216 t i (bget e (l * 2 - 2))) + 1

-- `(` at i; w: the expected type, cl: `l`
def t217 (t s f g e : Buf) (en i w cl : UInt64) (o : Buf) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  let q := bget t (i + 1);
  if q == 84 then
    if w < 2 then t214 o else (i + 2, 9, w, 0, 0, bget f (bget s (w * 10 - 19) * 4 + 1), cl, bpush o 6)
  else if q == 82 then
    let r := t213 t s f w (i + 2);
    if r == 0 then t214 o else if r == bget s (w * 10 - 19) + 1 then
      (t0 t (i + 2) + 1, 10, w, 0, 0, bget f (r * 4 - 3), cl, bpush o 6)
    else t214 o
  else if q == 86 then
    if bget t (i + 2) == 14 then
      let j := t0 t (i + 2);
      let c := t216 t s f e en (i + 3) - 1;
      if j == 0 then t214 o else if 1000000 < c then t214 o else if c < 2 then t214 o
      else if w == c then
        let r := t213 t s f c j;
        let a := bget s (c * 10 - 19);
        if r == 0 then t214 o else
        (t0 t j + 1, 11, c, r - 1 - a, i + 3, bget f (r * 4 - 3), cl, t212 16777216 t f g a (r - 1) (i + 3) 0 (bpush o 6))
      else t214 o
    else t214 o
  else (i + 1, 7, 0, 0, 0, w, cl, bpush o 6)

-- `.mk` at i
def t218 (t : Buf) (i : UInt64) : UInt64 :=
  if bget t i == 1 then if bget t (i + 1) == 46 then if bget t (i + 2) == 1 then if bget t (i + 3) == 109 then
  if bget t (i + 4) == 1 then if bget t (i + 5) == 107 then if bget t (i + 6) == 0 then 1
  else 0 else 0 else 0 else 0 else 0 else 0 else 0

-- the name of a def, or `P.mk`, from i to j; ia: an argument is expected
def t219 (t s d : Buf) (sn dn i j ia cl : UInt64) (o : Buf) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  if t201 16777216 t (i + 1) == 1 then
    let r := t203 16777216 t d 4 (i + 1) 0 dn;
    if r == 0 then t214 o
    else if bget d (r * 4 - 2) == 0 then (j, 0, bget d (r * 4 - 1), 0, 0, 0, 0, t6 16777216 t i j o)
    else if ia == 1 then t214 o
    else (j, 8, bget d (r * 4 - 3), bget d (r * 4 - 2), bget d (r * 4 - 1) * 2, 0, 0, t6 16777216 t i j o)
  else
    let r := t203 16777216 t s 10 (i + 1) 0 sn;
    if r == 0 then t214 o else if ia == 1 then t214 o
    else if t218 t (t200 16777216 t (i + 1) (bget s (r * 10 - 10))) == 1 then
      (j, 8, bget s (r * 10 - 1), bget s (r * 10 - 8), (r + 1) * 2 + 1, 0, cl, bpush o 6)
    else t214 o

-- a name from i to j
def t220 (t s f g d e : Buf) (sn dn en i j ia cl : UInt64) (o : Buf) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  let c := t216 t s f e en (i + 1);
  if c == 0 then t219 t s d sn dn i j ia cl o
  else if c == 1 then t214 o
  else if c == 2 then (j, 0, 1, 0, 0, 0, 0, t6 16777216 t i j o)
  else (j, 0, c - 1, 0, 0, 0, 0, t208 16777216 t g (bget s ((c - 1) * 10 - 15)) (bget s ((c - 1) * 10 - 14)) (i + 1) o)

-- the number of arguments of the primitive q, 9: it is none
def t221 (q : UInt64) : UInt64 :=
  if q == 43 then 0 else if q == 39 then 1 else if q == 41 then 1 else if q == 44 then 1 else if q == 46 then 3
  else if q < 40 then 9 else if q < 48 then 2 else 9

-- `( UID` and `)` around the number at i
def t222 (t : Buf) (i j z : UInt64) (o : Buf) : Buf :=
  if z == 1 then bpush (t6 16777216 t i j (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 6) 14) 1) 36) 1) 117) 0)) 7
  else t6 16777216 t i j o

-- a binary operator
def t225 (q : UInt64) : UInt64 :=
  if q == 10 then 1 else if q == 11 then 1 else if q == 12 then 1 else if q == 22 then 1 else if q == 24 then 1
  else if q == 25 then 1 else if q < 26 then 0 else if q < 30 then 1 else 0

-- a step where an operand must come, at the token from i to j; z: a number that is not in an operator is wrapped
def t224 (t s f g d e : Buf) (sn dn en i j w ia cl z : UInt64) (o : Buf) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  let q := bget t i;
  if q == 2 then (if ia == 1 then t214 o else t215 t s sn i o)
  else if q == 32 then (if ia == 1 then t214 o else (j, 4, 0, 0, 0, 1, 0, bpush o 32))
  else if q == 6 then t217 t s f g e en i w cl o
  else if q == 5 then (j, 0, 1, 0, 0, 0, 0, t222 t i j (if t225 (bget t j) == 1 then 0 else z) o)
  else if q == 30 then (if bget t j == 31 then (j + 1, 0, 1, 0, 0, 0, 0, bpush (bpush o 30) 31) else t214 o)
  else if q == 14 then t220 t s f g d e sn dn en i j ia cl o
  else
    let n := t221 q;
    if n == 9 then t214 o else if n == 0 then (j, 0, 1, 0, 0, 0, 0, bpush o q)
    else if ia == 1 then t214 o else (j, 8, 0, n, 2, 0, 0, bpush o q)

-- after field b of `⟨ ⟩` (y = 9) or `{ }` (y = 10) of type a
def t226 (t s f : Buf) (i q y a b l0 : UInt64) (o : Buf) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  let r := bget s (a * 10 - 19) + b + 1;
  if b + 1 < bget s (a * 10 - 18) then
    if q == 15 then
      if y == 9 then (i + 1, 9, a, b + 1, 0, bget f (r * 4 + 1), l0, bpush o 15)
      else if t213 t s f a (i + 1) == r + 1 then (t0 t (i + 1) + 1, 10, a, b + 1, 0, bget f (r * 4 + 1), l0, bpush o 15)
      else t214 o
    else t214 o
  else if q == (if y == 9 then 85 else 83) then if bget t (i + 1) == 7 then (i + 2, 0, a, 0, 0, 0, 0, bpush o 7) else t214 o
  else t214 o

-- after field b of `{ p with }` of type a
def t227 (t s f g : Buf) (i q a b p l0 : UInt64) (o : Buf) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  let v := bget s (a * 10 - 19);
  if q == 15 then
    let r := t213 t s f a (i + 1);
    if r == 0 then t214 o else if v + b + 1 < r then
      (t0 t (i + 1) + 1, 11, a, r - 1 - v, p, bget f (r * 4 - 3), l0, t212 16777216 t f g (v + b + 1) (r - 1) p 0 (bpush o 15))
    else t214 o
  else if q == 83 then if bget t (i + 1) == 7 then
    (i + 2, 0, a, 0, 0, 0, 0, bpush (t212 16777216 t f g (v + b + 1) (v + bget s (a * 10 - 18)) p 1 o) 7)
  else t214 o else t214 o

-- a step after an operand of type cu, at the word q at i; y a b p: the innermost part; e0 l0: what it saved
def t228 (t s f g : Buf) (i q cu ex cl y a b p e0 l0 : UInt64) (o : Buf) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Buf :=
  if y == 2 then
    if q == 13 then (i + 1, 12, a, 0, 0, if e0 == 0 then 1 else e0, l0, if cu < 2 then bpush o 13
      else t208 16777216 t g (bget s (cu * 10 - 13)) (bget s (cu * 10 - 12)) a (bpush o 13)) else t214 o
  else if y == 3 then (if q == 13 then (i + 1, 13, a, b, 0, if e0 == 0 then 1 else e0, l0, bpush o 13) else t214 o)
  else if y == 4 then
    if q == 23 then (i + 1, 4, 0, 0, 0, ex, cl, bpush o 23) else if q == 20 then (i + 1, 4, 0, 0, 0, ex, cl, bpush o 20)
    else if q == 33 then (i + 1, 5, 0, 0, 0, e0, l0, bpush o 33) else t214 o
  else if y == 5 then (if q == 34 then (i + 1, 6, cu, 0, 0, e0, l0, bpush o 34) else t214 o)
  else if y == 7 then
    if q == 7 then (i + 1, 0, cu, 0, 0, 0, 0, bpush o 7)
    else if q == 15 then if cu == 1 then if ex < 2 then (i + 1, 7, 0, 0, 0, 1, cl, bpush o 15) else t214 o else t214 o else t214 o
  else if y == 9 then t226 t s f i q 9 a b l0 o
  else if y == 10 then t226 t s f i q 10 a b l0 o
  else if y == 11 then t227 t s f g i q a b p l0 o
  else t214 o

-- a body ends at the word q (the end of the text included, bget = 0)
def t229 (t : Buf) (i q : UInt64) : UInt64 :=
  if i < bsize t then (if q == 18 then 1 else if q == 1 then 1 else if q == 87 then 1 else 0) else 1

-- the loop over an expression: the position where it ends (0: reject)
def t230 : Nat → Buf → Buf → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → Buf → Buf → Buf → UInt64 × Buf × Buf × Buf
  | 0, t, s, f, g, d, c, sn, dn, i, m, ex, cu, cl, en, kn, e, k, o => (0, e, k, o)
  | n + 1, t, s, f, g, d, c, sn, dn, i, m, ex, cu, cl, en, kn, e, k, o =>
    let q := bget t i;
    let h := kn * 7 - 7;
    let y := bget k h;
    let a := bget k (h + 1);
    let b := bget k (h + 2);
    let p := bget k (h + 3);
    let e0 := bget k (h + 4);
    let n0 := bget k (h + 5);
    let l0 := bget k (h + 6);
    let w := if y == 8 then bget c a else ex;
    if m == 1 then
      if (if w == 0 then cu else w) == cu then
        if y == 8 then
          if b == 1 then
            let r := p >>> 1;
            if (if e0 == 0 then r else e0) == r then
              t230 n t s f g d c sn dn i 0 e0 r l0 n0 (kn - 1) e k (if p &&& 1 == 1 then bpush o 7 else o)
            else (0, e, k, o)
          else t230 n t s f g d c sn dn i 0 ex 0 cl en kn e (bset (bset k (h + 1) (a + 1)) (h + 2) (b - 1))
            (if p &&& 1 == 1 then bpush o 15 else o)
        else t230 n t s f g d c sn dn i 0 ex cu cl en kn e k o
      else (0, e, k, o)
    else if cu == 0 then
      if i < bsize t then
        let j := t0 t i;
        if j == 0 then (0, e, k, o) else
        let z := if cl == 0 then 0 else if y == 8 then p &&& 1 else if y == 9 then 1 else if y == 10 then 1 else if y == 11 then 1 else 0;
        let (j1, r1) := t224 t s f g d e sn dn en i j w (if y == 8 then 1 else 0) cl z o;
        let (y1, r2) := r1; let (a1, r3) := r2; let (b1, r4) := r3; let (p1, r5) := r4; let (x1, r6) := r5; let (l1, o1) := r6;
        if j1 == 0 then (0, e, k, o1)
        else if y1 == 0 then t230 n t s f g d c sn dn j1 1 ex a1 cl en kn e k o1
        else t230 n t s f g d c sn dn j1 0 x1 0 l1 en (kn + 1) e (t209 k kn y1 a1 b1 p1 ex en cl) o1
      else (0, e, k, o)
    else if t225 q == 1 then
      if cu == 1 then if ex < 2 then t230 n t s f g d c sn dn (i + 1) 0 1 0 cl en kn e k (bpush o q) else (0, e, k, o) else (0, e, k, o)
    else if y == 6 then
      if a == cu then t230 n t s f g d c sn dn i 0 e0 cu l0 n0 (kn - 1) e k o else (0, e, k, o)
    else if t229 t i q == 1 then (if y == 1 then (if kn == 1 then (i, e, k, o) else (0, e, k, o)) else (0, e, k, o))
    else
      let (j1, r1) := t228 t s f g i q cu ex cl y a b p e0 l0 o;
      let (y1, r2) := r1; let (a1, r3) := r2; let (b1, r4) := r3; let (p1, r5) := r4; let (x1, r6) := r5; let (l1, o1) := r6;
      if j1 == 0 then (0, e, k, o1)
      else if y1 == 0 then t230 n t s f g d c sn dn j1 1 e0 a1 l0 n0 (kn - 1) e k o1
      else if y1 == 12 then t230 n t s f g d c sn dn j1 0 x1 0 l1 (n0 + 1) (kn - 1) (t210 e n0 a1 cu) k o1
      else if y1 == 13 then t230 n t s f g d c sn dn j1 0 x1 0 l1 (n0 + 2) (kn - 1) (t210 (t210 e n0 a1 1) (n0 + 1) b1 1) k o1
      else t230 n t s f g d c sn dn j1 0 x1 0 l1 n0 kn e (t209 k (kn - 1) y1 a1 b1 p1 e0 n0 l0) o1

-- the words of a type without a structure, from i: the position after them
def t231 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, u => i
  | n + 1, t, i, u =>
    let q := bget t i;
    if q == 7 then (if u == 0 then i else t231 n t (i + 1) (u - 1))
    else if q == 6 then t231 n t (i + 1) (u + 1)
    else if q == 3 then t231 n t (i + 1) u else if q == 16 then t231 n t (i + 1) u
    else if q < 35 then i else if q < 39 then t231 n t (i + 1) u else i

-- a type at i: the position after it (0: reject), its code
def t232 (t s : Buf) (sn i : UInt64) : UInt64 × UInt64 :=
  if bget t i == 14 then
    let c := t204 t s sn (i + 1);
    if c == 0 then (0, 0) else (t0 t i, c)
  else
    let j := t231 16777216 t i 0;
    if j == i then (0, 0) else (j, 1)

-- the words of the type of code c at [i, j)
def t233 (t s g : Buf) (i j c : UInt64) (o : Buf) : Buf :=
  if c < 2 then t6 16777216 t i j o else t6 16777216 g (bget s (c * 10 - 17)) (bget s (c * 10 - 16)) o

-- the position after the names from i on
def t234 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => i
  | n + 1, t, i => if bget t i == 14 then if t0 t i == 0 then i else t234 n t (t0 t i) else i

-- the names in [i, j) become locals of type v, their codes go to c: the number of locals (0: a name that may not be bound)
def t235 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64 × Buf × Buf
  | 0, t, s, sn, i, j, v, en, e, c => (0, e, c)
  | n + 1, t, s, sn, i, j, v, en, e, c =>
    if i < j then
      if t211 t s sn (i + 1) == 0 then (0, e, c)
      else t235 n t s sn (t0 t i) j v (en + 1) (t210 e en (i + 1) v) (bpush c v)
    else (en + 1, e, c)

-- the groups `( a b : T )` from i on: the position after them (0: reject), the number of locals
def t236 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → UInt64 × UInt64 × Buf × Buf × Buf
  | 0, t, s, g, sn, i, en, e, c, o => (0, 0, e, c, o)
  | n + 1, t, s, g, sn, i, en, e, c, o =>
    if bget t i == 6 then
      let j := t234 16777216 t (i + 1);
      let (r, v) := t232 t s sn (j + 1);
      if bget t j == 8 then if r == 0 then (0, 0, e, c, o) else if bget t r == 7 then
        let (m, z) := t235 16777216 t s sn (i + 1) j v en e c;
        let (e1, c1) := z;
        if m == 0 then (0, 0, e1, c1, o)
        else t236 n t s g sn (r + 1) (m - 1) e1 c1 (bpush (t233 t s g (j + 1) r v (t6 16777216 t i (j + 1) o)) 7)
      else (0, 0, e, c, o) else (0, 0, e, c, o)
    else (i, en, e, c, o)

-- `T → … → R` from i on: the position after it (0: reject), the number of types; the codes go to c
def t237 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64 × UInt64 × Buf × Buf
  | 0, t, s, g, sn, i, m, c, o => (0, 0, c, o)
  | n + 1, t, s, g, sn, i, m, c, o =>
    let (r, v) := t232 t s sn i;
    if r == 0 then (0, 0, c, o)
    else if bget t r == 17 then t237 n t s g sn (r + 1) (m + 1) (bpush c v) (bpush (t233 t s g i r v o) 17)
    else (r, m + 1, bpush c v, t233 t s g i r v o)

-- `, a , b =>` from i on; the names become locals of the types c[a, b): the position after it (0: reject), the number of locals
def t238 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 × UInt64 × Buf
  | 0, t, s, c, sn, i, a, b, en, e => (0, 0, e)
  | n + 1, t, s, c, sn, i, a, b, en, e =>
    if bget t i == 19 then (if a == b then (i + 1, en, e) else (0, 0, e))
    else if bget t i == 15 then if bget t (i + 1) == 14 then
      let j := t0 t (i + 1);
      if a < b then if j == 0 then (0, 0, e) else if t211 t s sn (i + 2) == 0 then (0, 0, e)
        else t238 n t s c sn j (a + 1) b (en + 1) (t210 e en (i + 2) (bget c a))
      else (0, 0, e)
    else (0, 0, e) else (0, 0, e)

-- the locals from number j up to en are split into their fields
def t239 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, s, g, e, j, en, o => o
  | n + 1, t, s, g, e, j, en, o =>
    if j < en then
      let v := bget e (j * 2 + 1);
      t239 n t s g e (j + 1) en (if v < 2 then o
        else t208 16777216 t g (bget s (v * 10 - 13)) (bget s (v * 10 - 12)) (bget e (j * 2)) o)
    else o

-- a body from i on, of type v, with en locals
def t240 (t s f g d c : Buf) (sn dn i v en : UInt64) (e k o : Buf) : UInt64 × Buf × Buf × Buf :=
  let o1 := t239 16777216 t s g e 0 en o;
  t230 16777216 t s f g d c sn dn i 0 v 0 0 en 1 e (t209 k 0 1 0 0 0 0 0 0) o1

-- a clause at i with the states c[a, b) and the result type v; h = 1: `| n + 1 …`, else `| 0 …`
def t241 (t s f g d c : Buf) (sn dn i h a b v : UInt64) (e k o : Buf) : UInt64 × Buf × Buf × Buf :=
  let j := t0 t (i + 1);
  let w := if h == 1 then (if bget t j == 10 then j + 1 else 0) else i + 1;
  let r := w + 9;
  if bget t i == 18 then if j == 0 then (0, e, k, o)
  else if w == 0 then (0, e, k, o)
  else if bget t (i + 1) == (if h == 1 then 14 else 5) then if bget t w == 5 then if bget t (w + 1) == h then
    if bget t (w + 2) ||| bget t (w + 3) ||| bget t (w + 4) ||| bget t (w + 5) ||| bget t (w + 6) ||| bget t (w + 7) ||| bget t (w + 8) == 0 then
      let (q, z) := t238 16777216 t s c sn r a b 0 e;
      let (m, e1) := z;
      if q == 0 then (0, e1, k, o)
      else
        let o1 := t6 16777216 t i q o;
        if h == 1 then
          if t211 t s sn (i + 2) == 0 then (0, e1, k, o1)
          else t240 t s f g d c sn dn q v (m + 1) (t210 e1 m (i + 2) 1) k o1
        else t240 t s f g d c sn dn q v m e1 k o1
    else (0, e, k, o)
  else (0, e, k, o) else (0, e, k, o) else (0, e, k, o) else (0, e, k, o)

-- g[a, b) again at the end of g; with the field at x in place of the hole
def t242 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, a, b, g => g
  | n + 1, a, b, g => if a < b then t242 n (a + 1) b (bpush g (bget g a)) else g

-- the hole, a dot and the characters of the name at x
def t243 (t : Buf) (x : UInt64) (g : Buf) : Buf := t207 16777216 t x (bpush (bpush (bpush g 256) 1) 46)

def t244 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, a, b, x, g => g
  | n + 1, t, a, b, x, g =>
    if a < b then t244 n t (a + 1) b x (if bget g a == 256 then t243 t x g else bpush g (bget g a)) else g

-- the first n characters of the name at i, packed
def t258 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, a => a
  | n + 1, t, i, a => if bget t i == 1 then t258 n t (i + 2) (a * 256 + bget t (i + 1)) else a

-- Lean refuses a field with the name at i (`TypSpec.badFld`; by the first 5 characters, so a few more names are refused)
def t245 (t : Buf) (i : UInt64) : UInt64 :=
  let v := t258 5 t i 0;
  if v == 28011 then 1 else if v == 7497059 then 1 else if v == 491327278958 then 1 else if v == 426836714867 then 1
  else if v == 427155223113 then 1 else if v == 474313092974 then 1 else if v == 409958185573 then 1 else 0

-- the fields `x : T` from i on: the position after them (0: reject), the number of rows of f; a0: the first row
def t246 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64 × UInt64 × Buf × Buf
  | 0, t, s, sn, i, a0, fn, f, g => (0, 0, f, g)
  | n + 1, t, s, sn, i, a0, fn, f, g =>
    let j := t0 t i;
    if (if bget t i == 14 then (if j == 0 then 0 else bget t j) else 0) == 8 then
      let v := if bget t (j + 1) == 3 then 1 else if bget t (j + 1) == 14 then t204 t s sn (j + 2) else 0;
      let r := if bget t (j + 1) == 3 then j + 2 else t0 t (j + 1);
      if v == 0 then (0, 0, f, g) else if t245 t (i + 1) == 1 then (0, 0, f, g) else if t201 16777216 t (i + 1) == 0 then (0, 0, f, g)
      else if t203 16777216 t f 4 (i + 1) a0 fn == 0 then
        let q := bsize g;
        let g1 := if v < 2 then bpush (t243 t (i + 1) g) 0
          else t244 16777216 t (bget s (v * 10 - 15)) (bget s (v * 10 - 14)) (i + 1) g;
        t246 n t s sn r a0 (fn + 1) (bpush (bpush (bpush (bpush f (i + 1)) v) q) (bsize g1)) g1
      else (0, 0, f, g)
    else (i, fn, f, g)

-- the types (z = 0: `×` between them) or the values (z = 1: `,`) of the fields of rows [a, b)
def t247 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, s, f, a, b, z, g => g
  | n + 1, s, f, a, b, z, g =>
    if a < b then
      let v := bget f (a * 4 + 1);
      let g1 := if z == 1 then t242 16777216 (bget f (a * 4 + 2)) (bget f (a * 4 + 3)) g
        else if v < 2 then bpush g 3 else t242 16777216 (bget s (v * 10 - 17)) (bget s (v * 10 - 16)) g;
      t247 n s f (a + 1) b z (if a + 1 < b then bpush g1 (if z == 1 then 15 else 16) else g1)
    else g

-- the name `H` (j = 0) or `H.$…$` with j dollar signs
def t248 (j : UInt64) (g : Buf) : Buf :=
  if j == 0 then bpush (bpush g 256) 0 else bpush (t52 16777216 j (bpush (bpush (bpush g 256) 1) 46)) 0

-- the `let`s that split `t248 j` into the fields of rows [a, b)
def t249 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, f, a, b, j, g => g
  | n + 1, t, f, a, b, j, g =>
    if a + 1 < b then
      let g1 := bpush (bpush (t243 t (bget f (a * 4)) (bpush (bpush g 2) 6)) 0) 15;
      if a + 2 == b then bpush (t248 j (bpush (bpush (bpush (t243 t (bget f (a * 4 + 4)) g1) 0) 7) 9)) 13
      else t249 n t f (a + 1) b (j + 1) (bpush (t248 j (bpush (bpush (t248 (j + 1) g1) 7) 9)) 13)
    else bpush (t248 j (bpush (bpush (t243 t (bget f (a * 4)) (bpush g 2)) 0) 9)) 13

-- the splits of the fields of rows [a, b) that are structures
def t250 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, s, f, a, b, g => g
  | n + 1, t, s, f, a, b, g =>
    if a < b then
      let v := bget f (a * 4 + 1);
      t250 n t s f (a + 1) b (if v < 2 then g else t244 16777216 t (bget s (v * 10 - 13)) (bget s (v * 10 - 12)) (bget f (a * 4)) g)
    else g

-- the codes of the fields of rows [a, b)
def t251 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, f, a, b, c => c
  | n + 1, f, a, b, c => if a < b then t251 n f (a + 1) b (bpush c (bget f (a * 4 + 1))) else c

-- the rows of the structure at x with the fields of rows [a, b): the row of s, the templates, the codes
def t252 (t s f : Buf) (x a b : UInt64) (g c : Buf) : Buf × Buf × Buf :=
  let q0 := bsize g;
  let g1 := bpush (t247 16777216 s f a b 0 (bpush g 6)) 7;
  let q1 := bsize g1;
  let g2 := bpush (t247 16777216 s f a b 1 (bpush g1 6)) 7;
  let q2 := bsize g2;
  let g3 := t250 16777216 t s f a b (t249 16777216 t f a b 0 g2);
  let q3 := bsize g3;
  (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s x) a) (b - a)) q0) q1) q1) q2) q2) q3) (bsize c),
    g3, t251 16777216 f a b c)

-- the declarations from i on
def t253 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Buf → Buf → Buf → Buf → Buf → Buf
  | 0, t, i, sn, fn, dn, s, f, g, d, c, e, k, o => bnew
  | n + 1, t, i, sn, fn, dn, s, f, g, d, c, e, k, o =>
    if i < bsize t then
      let q := bget t i;
      let j := t0 t (i + 1);
      if bget t (i + 1) == 14 then if j == 0 then bnew
      else if t211 t s sn (i + 2) == 0 then bnew
      else if t203 16777216 t d 4 (i + 2) 0 dn == 0 then
        if q == 87 then
          if bget t j == 88 then
            if j4 t (i + 2) == 1 then bnew else if j9 (j1 16777216 t (i + 2) 0) == 1 then bnew else
            let (r, z) := t246 16777216 t s sn (j + 1) fn fn f g;
            let (m, z1) := z;
            let (f1, g1) := z1;
            if r == 0 then bnew else if m == fn then bnew else
            let (s1, z2) := t252 t s f1 (i + 2) fn m g1 c;
            let (g2, c1) := z2;
            t253 n t r (sn + 1) m dn s1 f1 g2 d c1 e k o
          else bnew
        else if q == 1 then
          if (if bget t j == 8 then (if bget t (j + 1) == 35 then bget t (j + 2) else 0) else 0) == 17 then
            let a := bsize c;
            let (r, z) := t237 16777216 t s g sn (j + 3) 0 (bpush c 1) (t6 16777216 t i (j + 3) o);
            let (m, z1) := z;
            let (c1, o1) := z1;
            if r == 0 then bnew else
            let v := bget c1 (a + m);
            let (r1, z2) := t241 t s f g d c1 sn dn r 0 (a + 1) (a + m) v e k o1;
            let (e2, z3) := z2;
            let (k2, o2) := z3;
            if r1 == 0 then bnew else
            let d1 := bpush (bpush (bpush (bpush d (i + 2)) a) m) v;
            let (r2, z4) := t241 t s f g d1 c1 sn (dn + 1) r1 1 (a + 1) (a + m) v e2 k2 o2;
            let (e3, z5) := z4;
            let (k3, o3) := z5;
            if r2 == 0 then bnew else t253 n t r2 sn fn (dn + 1) s f g d1 c1 e3 k3 o3
          else
            let a := bsize c;
            let (r, z) := t236 16777216 t s g sn j 0 e c (t6 16777216 t i j o);
            let (m, z1) := z;
            let (e1, z2) := z1;
            let (c1, o1) := z2;
            let (r1, v) := t232 t s sn (r + 1);
            if r == 0 then bnew else if bget t r == 8 then if r1 == 0 then bnew else if bget t r1 == 9 then
              let (r2, z3) := t240 t s f g d c1 sn dn (r1 + 1) v m e1 k (bpush (t233 t s g (r + 1) r1 v (bpush o1 8)) 9);
              let (e3, z5) := z3;
              let (k3, o3) := z5;
              if r2 == 0 then bnew
              else t253 n t r2 sn fn (dn + 1) s f g (bpush (bpush (bpush (bpush d (i + 2)) a) m) v) c1 e3 k3 o3
            else bnew else bnew
        else bnew
      else bnew else bnew
    else o

-- nothing for this stage: no word of it, no name with a dot (0: there is something, or a malformed token)
def t254 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      if t0 t i == 0 then 0 else if 81 < bget t i then 0
      else if (if bget t i == 14 then t201 16777216 t (i + 1) else 1) == 1 then t254 n t (t0 t i) else 0
    else 1

-- `UID` occurs
def t256 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      let j := t0 t i;
      if j == 0 then 0
      else if (if j == i + 6 then (if bget t i == 14 then (if bget t (i + 2) == 36 then bget t (i + 4) else 0) else 0) else 0) == 117 then 1
      else t256 n t j
    else 0

-- `def UID ( # : UInt64 ) : UInt64 := #`
def t257 (o : Buf) : Buf :=
  bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 1) 14) 1) 36) 1) 117) 0) 6) 14) 1) 35) 0) 8) 3) 7) 8) 3) 9) 14) 1) 35) 0

-- the types stage
def t255 (t : Buf) : Buf :=
  if t254 16777216 t 0 == 1 then t
  else
    let o := t253 16777216 t 0 0 0 0 bnew bnew bnew bnew (bpush (bpush (bpush bnew 1) 1) 1) bnew bnew bnew;
    let r := if t256 16777216 o 0 == 1 then t6 16777216 o 0 (bsize o) (t257 bnew) else o;
    if bsize r < 16777216 then r else bnew

end C

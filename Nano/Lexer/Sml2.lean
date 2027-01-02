/- Nano/Lexer/Sml2: the code of the small forms, part 2 (specification: `SmlSpec.body`): `let (a, b, c) := E; S` and `let c := a < b; S`.  Testing/notes/ARRAYS.md, step 1.
An empty result: rejected.  The value `E` has such forms, too; so `t519` keeps a stack in the buffer `s`, which only grows: an entry is the place of the entry below, the end of the
region that is being read, and the place of the second name of the pattern in front of it (0: a comparison). -/
import Nano.Lexer.Sml
set_option linter.unusedVariables false
namespace C

-- `SmlSpec.tup` at i: the place behind the `)` of `a, b, c)`, c names are in front; 0: no such pattern, or fewer than three names
def t513 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, i, c => 0
  | n + 1, t, e, i, c =>
    if (if i < e then bget t i else 0) == 14 then
      let j := t0 t i;
      let k := if j < e then bget t j else 0;
      if k == 15 then t513 n t e (j + 1) (c + 1)
      else if (if k == 7 then (if c < 2 then 0 else 1) else 0) == 1 then j + 1 else 0
    else 0
-- the name [x, y) is one of the names from i on
def t514 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, x, y, i => 1
  | n + 1, t, x, y, i =>
    let j := t0 t i;
    if t150 t i j x y == 1 then 1 else if bget t j == 15 then t514 n t x y (j + 1) else 0
-- `SmlSpec.dist`: the names from i on are different
def t515 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    let j := t0 t i;
    if bget t j == 15 then
      if (if t4 t i j == 1 then 0 else t514 16777216 t i j (j + 1)) == 0 then t515 n t (j + 1) else 0
    else 1
-- `SmlSpec.lets` for the names from i on
def t516 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => o
  | n + 1, t, i, o =>
    let j := t0 t i;
    let l := t0 t (j + 1);
    let q := t26 (t6 16777216 t i j (t26 (t26 o 2) 6)) 15;
    if bget t l == 15 then t516 n t (j + 1) (t26 (t260 6 8040322695694 (t26 (t260 7 126108829889069582 q) 9)) 13)
    else t26 (t260 6 8040322695694 (t26 (t26 (t6 16777216 t (j + 1) l q) 7) 9)) 13
-- `SmlSpec.occ` from i to e: 1 a `let`, 2 an `if` or a `match`, 4 a comparison, 8 `&&` or `||` outside parentheses
def t517 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, i, d, f => 1
  | n + 1, t, e, i, d, f =>
    if i < e then
      let j := t0 t i;
      let k := if d == 0 then bget t i else 0;
      t517 n t e j (t502 (bget t i) d) (f ||| (
        if k == 2 then 1
        else if (if k == 32 then k1 else if k == 72 then k1 else if k == 73 then k1 else if k == 14 then t2 t i j else 0) == 1 then 2
        else if (if k == 20 then k1 else if k == 60 then k1 else if k == 61 then k1 else if k == 62 then k1 else if k == 77 then k1 else if k == 78 then k1 else if k == 79 then k1 else if k == 83 then 1 else 0) == 1 then 4
        else if (if k == 64 then k1 else if k == 65 then 1 else 0) == 1 then 8 else 0))
    else f
-- `SmlSpec.only` for the name [x, y), from i to e; p: the word in front
def t518 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, x, y, p, i => 0
  | n + 1, t, e, x, y, p, i =>
    if i < e then
      let j := t0 t i;
      let k := if j < e then bget t j else 0;
      if (if t150 t i j x y == 1 then
            (if (if p == 32 then k1 else if p == 64 then k1 else if p == 65 then k1 else if p == 66 then 1 else 0) == 1 then
              (if k == 33 then k1 else if k == 64 then k1 else if k == 65 then k1 else if k == 13 then 1 else 0)
            else if p == 2 then (if k == 9 then 1 else 0) else 0)
          else 1) == 1 then t518 n t e x y (bget t i) j
      else 0
    else 1
-- `SmlSpec.body` from i on, k: the top entry of s
def t519 : Nat → Buf → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, s, k, o => bnew
  | n + 1, t, i, s, k, o =>
    let r := bget s (k + 1);
    if i < r then
      let j := t0 t i;
      if bget t i == 2 then
        if (if j < r then bget t j else 0) == 6 then
          let q := t513 16777216 t r (j + 1) 0;
          if (if q == 0 then 0 else if q < r then bget t q else 0) == 9 then
            let z := t501 16777216 t r 13 13 (q + 1) 0;
            if (if (if z < r then bget t z else 0) == 13 then (if t517 16777216 t z (q + 1) 0 0 &&& 1 == 0 then t515 16777216 t (j + 1) else 0) else 0) == 1 then
              let a := t0 t (j + 1);
              t519 n t (q + 1) (t26 (t26 (t26 s k) z) (a + 1)) (bsize s) (t26 (t260 7 126108829889069582 (t6 16777216 t i (a + 1) o)) 9)
            else bnew
          else t519 n t (j + 1) s k (t6 16777216 t i (j + 1) o)
        else
          let a := if j < r then t0 t j else r;
          if (if a < r then bget t a else 0) == 9 then
            let z := t501 16777216 t r 13 13 (a + 1) 0;
            if (if bget t j == 14 then t517 16777216 t z (a + 1) 0 0 else 0) == 4 then
              if (if (if z < r then bget t z else 0) == 13 then t518 16777216 t r j a 0 z else 0) == 1 then
                t519 n t (a + 1) (t26 (t26 (t26 s k) z) 0) (bsize s) (t260 3 2417160 (t6 16777216 t i a o))
              else bnew
            else t519 n t (a + 1) s k (t6 16777216 t i (a + 1) o)
          else t519 n t j s k (t26 o 2)
      else t519 n t j s k (t6 16777216 t i j o)
    else if k == 0 then o
    else
      let p := bget s (k + 2);
      t519 n t (i + 1) s (bget s k) (if p == 0 then t26 o 13 else t516 16777216 t p (t26 o 13))
end C

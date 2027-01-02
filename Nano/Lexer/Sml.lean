/- Nano/Lexer/Sml: the code of the small forms (specification: `SmlSpec.sml`).  Testing/notes/ARRAYS.md, step 1.  An empty result: rejected. -/
import Nano.Lexer.Dsg
set_option linter.unusedVariables false
namespace C

-- `SmlSpec.amp`, the tokens from i to e: `@&` only behind `:` and `→` (k = 1)
def t500 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, k, o => bnew
  | n + 1, t, e, i, k, o =>
    if i < e then
      let j := t0 t i;
      if bget t i == 67 then (if k == 1 then t500 n t e j 0 o else bnew)
      else t500 n t e j (if bget t i == 8 then 1 else if bget t i == 17 then 1 else 0) (t6 16777216 t i j o)
    else o

-- the depth behind the token k
def t502 (k d : UInt64) : UInt64 :=
  if k == 6 then d + 1 else if k == 30 then d + 1 else if (if k == 7 then k1 else if k == 31 then 1 else 0) == 1 then (if d == 0 then 0 else d - 1) else d
-- `SmlSpec.upTo`: the first token c1, c2 or `)` outside parentheses (d open) from i on, or e
def t501 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, c1, c2, i, d => e
  | n + 1, t, e, c1, c2, i, d =>
    if i < e then
      if (if d == 0 then (if bget t i == c1 then k1 else if bget t i == c2 then k1 else if bget t i == 7 then 1 else 0) else 0) == 1 then i
      else t501 n t e c1 c2 (t0 t i) (t502 (bget t i) d)
    else e

/-! `SmlSpec.defn`: parameters in front of the `:` of a def with equations -/
-- the end of the names at i
def t503 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, e, i => i
  | n + 1, t, e, i => if (if i < e then bget t i else 0) == 14 then t503 n t e (t0 t i) else i
-- `SmlSpec.grp` at i: where the `:` and the `)` of `( a b : T )` are (0: no group)
def t504 (t : Buf) (e i : UInt64) : UInt64 × UInt64 :=
  let p := if (if i < e then bget t i else 0) == 6 then t503 16777216 t e (i + 1) else 0;
  if (if p == 0 then 0 else if p == i + 1 then 0 else if p < e then bget t p else 0) == 8 then
    let q := t501 16777216 t e 7 7 (p + 1) 0;
    if (if q == p + 1 then 0 else if q < e then bget t q else 0) == 7 then (p, q) else (0, 0)
  else (0, 0)
-- `T →` for each name in [i, p); T: [a, b)
def t505 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, p, a, b, o => o
  | n + 1, t, i, p, a, b, o => if i < p then t505 n t (t0 t i) p a b (t26 (t6 16777216 t a b o) 17) else o
-- `SmlSpec.arrows` of [i, e)
def t506 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, o => o
  | n + 1, t, e, i, o =>
    let (p, q) := t504 t e i;
    if (if p == 0 then 0 else if q + 1 < e then bget t (q + 1) else 0) == 17 then t506 n t e (q + 2) (t505 16777216 t (i + 1) p (p + 1) q o)
    else
      let u := t501 16777216 t e 17 17 i 0;
      if (if u < e then bget t u else 0) == 17 then t506 n t e (u + 1) (t26 (t6 16777216 t i u o) 17) else t6 16777216 t i e o
-- the end of the groups at i
def t507 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, e, i => i
  | n + 1, t, e, i =>
    let (p, q) := t504 t e i;
    if p == 0 then i else t507 n t e (q + 1)
-- `T →` for each name of the groups in [i, u)
def t508 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, u, o => o
  | n + 1, t, e, i, u, o =>
    if i < u then
      let (p, q) := t504 t e i;
      t508 n t e (q + 1) u (t505 16777216 t (i + 1) p (p + 1) q o)
    else o
-- `a ,` for each name in [i, p), and for each name of the groups in [i, u)
def t509 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, p, o => o
  | n + 1, t, i, p, o => if i < p then t509 n t (t0 t i) p (t26 (t6 16777216 t i (t0 t i) o) 15) else o
def t510 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, u, o => o
  | n + 1, t, e, i, u, o =>
    if i < u then
      let (p, q) := t504 t e i;
      t510 n t e (q + 1) u (t509 16777216 t (i + 1) p o)
    else o
-- `SmlSpec.clauses` from i on: the names of the groups in [a, u) in front of every clause's patterns (m = 1: in a pattern)
def t511 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, a, u, i, m, d, o => o
  | n + 1, t, e, a, u, i, m, d, o =>
    if i < e then
      let j := t0 t i;
      let k := if d == 0 then bget t i else 0;
      if k == 18 then t511 n t e a u j 1 d (t510 16777216 t e a u (t26 o 18))
      else if k == 19 then t511 n t e a u j 0 d (t26 o 19)
      else if (if k == 14 then (if m == 0 then t2 t i j else 0) else 0) == 1 then t6 16777216 t i e o
      else t511 n t e a u j m (t502 (bget t i) d) (t6 16777216 t i j o)
    else o
-- `SmlSpec.defn` of [i, e), its name at i.  Empty: too long
def t512 (t : Buf) (e i : UInt64) (o : Buf) : Buf :=
  let j := if i < e then t0 t i else e;
  let u := t507 16777216 t e j;
  if (if u < e then bget t u else 0) == 8 then
    let b := t501 16777216 t e 18 9 (u + 1) 0;
    let s := t506 16777216 t b (u + 1) bnew;
    if bsize s < 16777216 then
      if (if (if b < e then bget t b else 0) == 18 then (if j == u then 0 else t157 16777216 s 0 1) else 0) == 1 then
        t511 16777216 t e j u b 0 0 (t6 16777216 s 0 (bsize s) (t508 16777216 t e j u (t26 (t6 16777216 t i j o) 8)))
      else t6 16777216 t b e (t6 16777216 s 0 (bsize s) (t6 16777216 t i (u + 1) o))
    else bnew
  else t6 16777216 t i e o

/-! (specification: `SmlSpec.body`): `let (a, b, c) := E; S` and `let c := a < b; S`.  Testing/notes/ARRAYS.md, step 1.
The value `E` has such forms, too; so `t519` keeps a stack in the buffer `s`, which only grows: an entry is the place of the entry below, the end of the
region that is being read, and the place of the second name of the pattern in front of it (0: a comparison). -/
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
              let y := bsize s;
              t519 n t (q + 1) (t26 (t26 (t26 s k) z) (a + 1)) y (t26 (t260 7 126108829889069582 (t6 16777216 t i (a + 1) o)) 9)
            else bnew
          else t519 n t (j + 1) s k (t6 16777216 t i (j + 1) o)
        else
          let a := if j < r then t0 t j else r;
          if (if a < r then bget t a else 0) == 9 then
            let z := t501 16777216 t r 13 13 (a + 1) 0;
            if (if bget t j == 14 then t517 16777216 t z (a + 1) 0 0 else 0) == 4 then
              if (if (if z < r then bget t z else 0) == 13 then t518 16777216 t r j a 0 z else 0) == 1 then
                let y := bsize s;
                t519 n t (a + 1) (t26 (t26 (t26 s k) z) 0) y (t260 3 2417160 (t6 16777216 t i a o))
              else bnew
            else t519 n t (a + 1) s k (t6 16777216 t i (a + 1) o)
          else t519 n t j s k (t26 o 2)
      else t519 n t j s k (t6 16777216 t i j o)
    else if k == 0 then o
    else
      let p := bget s (k + 2);
      let b := bget s k;
      t519 n t (i + 1) s b (if p == 0 then t26 o 13 else t516 16777216 t p (t26 o 13))

/-! (specification: `SmlSpec.mm`): `min k (E)` is `(let %h := E; min k %h)`, the same for `max` and for the first operand (`%g`).
An operand can have such a `min` in it, too: a stack as in `t519`, its entries have five words: the place of the entry below,
the end of the operand that is being read, the places of `min`, of the second operand, and behind the second operand. -/
-- `SmlSpec.opnd` at i: the place behind the operand, 0: none
def t520 (t : Buf) (r i : UInt64) : UInt64 :=
  let k := if i < r then bget t i else 0;
  if k == 6 then
    let q := t501 16777216 t r 8 15 (i + 1) 0;
    if (if q == i + 1 then 0 else if q < r then bget t q else 0) == 7 then
      if (if q + 1 < r then bget t (q + 1) else 0) == 55 then 0 else q + 1
    else 0
  else if (if k == 14 then k1 else if k == 5 then 1 else 0) == 1 then t0 t i else 0
-- `SmlSpec.argPos`, p: the first word of the token in front (0: none)
def t521 (p : UInt64) : UInt64 :=
  if p == 7 then 1 else if p == 31 then 1 else if p == 14 then 1 else if p == 5 then 1 else if p < 39 then 0 else if p < 48 then 1 else 0
-- `min x y )` for the `min` at i, its second operand at u
def t522 (t : Buf) (i u : UInt64) (o : Buf) : Buf :=
  let j := t0 t i;
  let q := t6 16777216 t i j o;
  let q := if bget t j == 6 then t280 103 q else t6 16777216 t j u q;
  t26 (if bget t u == 6 then t280 104 q else t6 16777216 t u (t0 t u) q) 7
-- `let n :=` for an operand: n is `%g` (k = 103) or `%h` (104)
def t523 (k : UInt64) (o : Buf) : Buf := t26 (t280 k (t26 o 2)) 9
-- `SmlSpec.mm` from i on, p: the first word of the token in front, k: the top entry of s
def t524 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, i, p, s, k, o => bnew
  | n + 1, t, i, p, s, k, o =>
    let r := bget s (k + 1);
    if i < r then
      let j := t0 t i;
      let m := if t521 p == 1 then 0 else t100 t i j;
      let u := if (if m == 186488 then k1 else if m == 186990 then 1 else 0) == 1 then t520 t r j else 0;
      let e := if u == 0 then 0 else t520 t r u;
      if (if e == 0 then 0 else if bget t j == 6 then k1 else if bget t u == 6 then 1 else 0) == 1 then
        let f := if bget t j == 6 then k1 else 0;
        let y := bsize s;
        t524 n t (if f == 1 then j + 1 else u + 1) 9 (t26 (t26 (t26 (t26 (t26 s k) (if f == 1 then u - 1 else e - 1)) i) u) e) y (t523 (if f == 1 then 103 else 104) (t26 o 6))
      else t524 n t j (bget t i) s k (t6 16777216 t i j o)
    else if k == 0 then o
    else
      let a := bget s (k + 2);
      let u := bget s (k + 3);
      let e := bget s (k + 4);
      let b := bget s k;
      let y := bsize s;
      if (if i < u then bget t u else 0) == 6 then
        t524 n t (u + 1) 9 (t26 (t26 (t26 (t26 (t26 s b) (e - 1)) a) u) e) y (t523 104 (t26 o 13))
      else t524 n t e 7 s b (t522 t a u (t26 o 13))

/-! (specification: `SmlSpec.ty`, `tys`, `strs`, `tups`, `nomT`): tuple types with an enum, a structure, `Bool` or `Option` in them.
Everything stands in one buffer `w`, which only grows, so after a type that is none the old table is still there.  In it are
* the words of the types read so far; the element that is being read is [c, end);
* the table: the entry at `h` has six words: the place of the entry before (0: none), its number (from 1 on), where `A` begins and ends, where `B` begins and ends;
* the stack: an entry has three words: 1 `(` or 2 `×`, the place of the entry below, where the element in front of it begins (it ends at the entry). -/
-- the number of the pair ([a, b), [c, d)) in the table, 0: not there
def t525 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, w, h, a, b, c, d => 0
  | n + 1, w, h, a, b, c, d =>
    if h == 0 then 0
    else if (if t150 w (bget w (h + 2)) (bget w (h + 3)) a b == 1 then t150 w (bget w (h + 4)) (bget w (h + 5)) c d else 0) == 1 then bget w (h + 1)
    else t525 n w (bget w h) a b c d
-- `SmlSpec.tn`: the name of structure j (from 1 on)
def t526 : Nat → UInt64 → Buf → Buf
  | 0, j, o => o
  | n + 1, j, o => if j == 0 then o else t526 n (j - 1) (t26 (t26 o 1) 112)
def t527 (j : UInt64) (o : Buf) : Buf := t26 (t526 16777216 j (t26 (t26 (t26 o 14) 1) 37)) 0
-- the words [a, b) of w once more at its end
def t529 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, a, b, w => w
  | n + 1, a, b, w => if a < b then (let v := bget w a; t529 n (a + 1) b (t26 w v)) else w
-- 1: at i stands the name `Option`
def t538 (t : Buf) (e i : UInt64) : UInt64 := if (if i < e then bget t i else 0) == 14 then t284 6 t (i + 1) 121424789663823 else 0
-- `SmlSpec.ty` from i on; m = 0: a part of a type must stand here, 1: behind a part.  The last word is the place behind the type, in front of it the table and the place of the words; or it is 0: no type
def t528 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf
  | 0, t, e, i, w, h, k, c, m => bnew
  | n + 1, t, e, i, w, h, k, c, m =>
    let z := bsize w;
    if z < 16777216 then
      let a := if i < e then bget t i else 0;
      if m == 0 then
        let j := if i < e then t0 t i else i;
        if a == 6 then t528 n t e j (t26 (t26 (t26 w 1) k) c) h z (z + 3) 0
        else if a == 37 then (if (if j < e then bget t j else 0) == 38 then t528 n t e (j + 1) (t26 (t26 w 37) 38) h k c 1 else t26 w 0)
        else if t538 t e i == 1 then
          if (if (if j < e then bget t j else 0) == 37 then 1 else t538 t e j) == 1 then t26 w 0 else t528 n t e j (t6 16777216 t i j w) h k c 0
        else if (if a == 14 then k1 else if a == 3 then k1 else if a == 4 then k1 else if a == 35 then k1 else if a == 36 then k1 else if a == 38 then k1 else if a == 135 then k1 else if a == 113 then 1 else 0) == 1 then
          t528 n t e j (t6 16777216 t i j w) h k c 1
        else t26 w 0
      else if a == 16 then t528 n t e (i + 1) (t26 (t26 (t26 w 2) k) c) h z (z + 3) 0
      else if k == 0 then t26 (t26 (t26 w h) c) i
      else
        let p := bget w (k + 1);
        let b := bget w (k + 2);
        if bget w k == 2 then
          let q := t525 16777216 w h b k c z;
          if q == 0 then
            let g := if h == 0 then 1 else bget w (h + 1) + 1;
            t528 n t e i (t527 g (t26 (t26 (t26 (t26 (t26 (t26 w h) g) b) k) c) z)) z p (z + 6) 1
          else t528 n t e i (t527 q w) h p z 1
        else if a == 7 then
          if (if b == k then k1 else if t0 w c == z then 1 else 0) == 1 then t528 n t e (i + 1) (t529 16777216 c z (t529 16777216 b k w)) h p z 1
          else t528 n t e (i + 1) (t26 (t529 16777216 c z (t26 (t529 16777216 b k w) 6)) 7) h p z 1
        else t26 w 0
    else bnew
-- `SmlSpec.tys` of [i, e): the words, and the buffer w with its table h (an empty w: too long)
def t530 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf × Buf × UInt64
  | 0, t, e, i, w, h, o => (bnew, bnew, 0)
  | n + 1, t, e, i, w, h, o =>
    if i < e then
      let j := t0 t i;
      let o := t6 16777216 t i j o;
      if (if bget t i == 8 then k1 else if bget t i == 17 then 1 else 0) == 1 then
        let x := t528 16777216 t e j w h 0 (bsize w) 0;
        let z := bsize x;
        if (if z < 16777216 then z else 0) == 0 then (bnew, bnew, 0)
        else
          let q := bget x (z - 1);
          if q == 0 then t530 n t e j x h o
          else
            let g := bget x (z - 3);
            let o := t6 16777216 x (bget x (z - 2)) (z - 3) o;
            t530 n t e q x g o
      else t530 n t e j w h o
    else (o, w, h)
-- the next `def`, `structure` or `inductive` from i on
def t531 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, e, i => e
  | n + 1, t, e, i => if i < e then (if (if bget t i == 1 then k1 else if bget t i == 105 then k1 else if bget t i == 107 then 1 else 0) == 1 then i else t531 n t e (t0 t i)) else e
-- the entry with the number j
def t532 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, w, h, j => 0
  | n + 1, w, h, j => if h == 0 then 0 else if bget w (h + 1) == j then h else t532 n w (bget w h) j
-- `SmlSpec.strs` from number j on
def t533 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, w, h, j, o => o
  | n + 1, w, h, j, o =>
    let p := t532 16777216 w h j;
    if p == 0 then o
    else
      let o := t26 (t260 6 8315200602638 (t26 (t527 j (t26 o 105)) 106)) 8;
      let o := t26 (t260 6 8383920079374 (t6 16777216 w (bget w (p + 2)) (bget w (p + 3)) o)) 8;
      t533 n w h (j + 1) (t6 16777216 w (bget w (p + 4)) (bget w (p + 5)) o)
-- `SmlSpec.tups` from i on
def t534 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, e, i, w, h, o => bnew
  | n + 1, t, e, i, w, h, o =>
    if i < e then
      let j := t0 t i;
      let u := t531 16777216 t e j;
      let g := if h == 0 then 1 else bget w (h + 1) + 1;
      let (d, r) := t530 16777216 t u j w h bnew;
      let (w, q) := r;
      if (if bsize w == 0 then 0 else if bsize w < 16777216 then (if bsize d < 16777216 then (if bsize o < 16777216 then 1 else 0) else 0) else 0) == 1 then
        let o1 := t6 16777216 d 0 (bsize d) (t6 16777216 t i j (t533 16777216 w q g o));
        t534 n t e u w q o1
      else bnew
    else o
-- one of the words [i, e) is `Bool` or a name that is no number of a pair
def t535 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, w, e, i => 1
  | n + 1, w, e, i =>
    if i < e then
      if bget w i == 113 then 1
      else if (if bget w i == 14 then (if bget w (i + 1) == 1 then (if bget w (i + 2) == 37 then 0 else 1) else 1) else 0) == 1 then 1
      else t535 n w e (t0 w i)
    else 0
def t536 : Nat → Buf → UInt64 → UInt64
  | 0, w, h => 0
  | n + 1, w, h =>
    if h == 0 then 0
    else if t535 16777216 w (bget w (h + 3)) (bget w (h + 2)) == 1 then 1
    else if t535 16777216 w (bget w (h + 5)) (bget w (h + 4)) == 1 then 1
    else t536 n w (bget w h)
-- the text with the structures for its tuple types, if it needs them (then 1): `if nomT t then tups .. else t`.  Empty: too long
def t537 (t : Buf) : Buf × UInt64 :=
  let e := bsize t;
  let (d, r) := t530 16777216 t e 0 (bpush bnew 0) 0 bnew;
  let (w, h) := r;
  if (if bsize w < 16777216 then bsize w else 0) == 0 then (bnew, 0)
  else if t536 16777216 w h == 1 then (t534 16777216 t e 0 (bpush bnew 0) 0 bnew, 1)
  else (t6 16777216 t 0 e bnew, 0)

/-! the pairs of a text with such types (specification: `SmlSpec.prs`).  The stack is in the buffer `s`, which only grows; an entry has three words: the place of the entry below; 0 an open
bracket, 1 a `let (..) :=` whose value is being read, 2 the bottom; how many `}` stand for the `)`, or the place of the first name -/
-- 1 an opening bracket, 2 a closing one
def t546 (k : UInt64) : UInt64 :=
  if k == 6 then k1 else if k == 30 then k1 else if k == 100 then k1 else if k == 102 then k1
  else if k == 7 then 2 else if k == 31 then 2 else if k == 101 then 2 else if k == 103 then 2 else 0
-- `SmlSpec.comma` from i to e, d brackets open
def t547 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, i, d => 0
  | n + 1, t, e, i, d =>
    if i < e then
      let k := bget t i;
      let c := t546 k;
      if c == 1 then t547 n t e (t0 t i) (d + 1)
      else if c == 2 then (if d == 0 then 0 else t547 n t e (t0 t i) (d - 1))
      else if (if d == 0 then k else 0) == 15 then 1
      else t547 n t e (t0 t i) d
    else 0
-- `SmlSpec.parts` of the names from i on
def t548 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, i, o => o
  | n + 1, t, i, o =>
    let j := t0 t i;
    let q := t6 16777216 t i j (t26 o 2);
    if bget t j == 15 then
      t548 n t (j + 1) (t260 7 234195564543345198 (t260 7 22095859357588489 (t260 7 4081460848106498 (t260 7 234195495823868462 (t260 7 22095859357588489 q)))))
    else t26 (t260 7 4081460848106505 q) 13
def t549 : Nat → UInt64 → Buf → Buf
  | 0, k, o => o
  | n + 1, k, o => if k == 0 then o else t549 n (k - 1) (t26 o 101)
-- `{ %y :=`
def t550 (o : Buf) : Buf := t26 (t260 7 4257382708550756 o) 9
def t551 (s : Buf) (k g p : UInt64) : Buf := t26 (t26 (t26 s k) g) p
-- `SmlSpec.prs` from i on, k: the top entry of s
def t552 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, t, e, i, s, k, o => bnew
  | n + 1, t, e, i, s, k, o =>
    let g := bget s (k + 1);
    if i < e then
      let j := t0 t i;
      let q := bget t i;
      let a := bget s k;
      let p := bget s (k + 2);
      let c := t546 q;
      let y := bsize s;
      let b := if j < e then bget t j else 0;
      if q == 6 then
        (if t547 16777216 t e j 0 == 1 then t552 n t e j (t551 s k 0 1) y (t550 o) else t552 n t e j (t551 s k 0 0) y (t26 o 6))
      else if c == 1 then t552 n t e j (t551 s k 0 0) y (t26 o q)
      else if c == 2 then
        (if g == 0 then (if p == 0 then t552 n t e j s a (t26 o q) else if q == 7 then t552 n t e j s a (t549 16777216 p o) else bnew) else bnew)
      else if q == 15 then
        if (if g == 0 then p else 0) == 0 then t552 n t e j s k (t26 o 15)
        else if t547 16777216 t e j 0 == 1 then t552 n t e j (t551 s a 0 (p + 1)) y (t550 (t26 (t260 7 4292567080639503 o) 9))
        else t552 n t e j s k (t26 (t260 7 4292567080639503 o) 9)
      else if q == 13 then (if g == 1 then t552 n t e j s a (t548 16777216 t p (t26 o 13)) else t552 n t e j s k (t26 o 13))
      else if q == 2 then
        if g == 1 then bnew
        else if b == 6 then
          let z := t513 16777216 t e (j + 1) 1;
          if (if (if z == 0 then 0 else if z < e then bget t z else 0) == 9 then t515 16777216 t (j + 1) else 0) == 1 then
            if (if t513 16777216 t e (j + 1) 0 == 0 then (if (if z + 1 < e then bget t (z + 1) else 0) == 6 then t547 16777216 t e (z + 2) 0 else 0) else 0) == 1 then
              t552 n t e (z + 2) (t551 s k 0 0) y (t6 16777216 t i (z + 2) o)
            else t552 n t e (z + 1) (t551 s k 1 (j + 1)) y (t26 (t260 7 4081460848106498 o) 9)
          else bnew
        else t552 n t e j s k (t26 o 2)
      else if q == 18 then
        let z := if b == 6 then t513 16777216 t e (j + 1) 1 else 0;
        if (if z == 0 then 0 else if z < e then bget t z else 0) == 19 then
          (if t515 16777216 t (j + 1) == 1 then t552 n t e (z + 1) s k (t548 16777216 t (j + 1) (t26 (t260 7 4081460848106514 o) 19)) else bnew)
        else t552 n t e j s k (t26 o 18)
      else t552 n t e j s k (t6 16777216 t i j o)
    else if g == 2 then o else bnew

/-! the whole stage: `SmlSpec.go`, `SmlSpec.sml` -/
-- the size of a buffer, 0: too long
def t539 (t : Buf) : UInt64 := if bsize t < 16777216 then bsize t else 0
-- a declaration: `min` and `max`, then the lets
def t540 (d o : Buf) : Buf := if t539 d == 0 then bnew else t519 16777216 d 0 (bpush (bpush (bpush bnew 0) (bsize d)) 0) 0 o
def t541 (d o : Buf) : Buf :=
  if t539 d == 0 then bnew
  else t540 (t524 16777216 d 0 0 (bpush (bpush (bpush (bpush (bpush bnew 0) (bsize d)) 0) 0) 0) 0 bnew) o
-- `SmlSpec.go` from i on
def t542 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, e, i, o => bnew
  | n + 1, t, e, i, o =>
    if i < e then
      let j := t0 t i;
      let u := t531 16777216 t e j;
      let o1 := t541 (if bget t i == 1 then t512 t u j bnew else t6 16777216 t j u bnew) (t6 16777216 t i j o);
      if bsize o1 == 0 then bnew else t542 n t e u o1
    else o
def t543 (t : Buf) : Buf := if t539 t == 0 then bnew else t542 16777216 t (bsize t) 0 bnew
def t553 (t : Buf) : Buf := if t539 t == 0 then bnew else t552 16777216 t (bsize t) 0 (t551 bnew 0 2 0) 0 bnew
def t544 (t : Buf) : Buf :=
  if t539 t == 0 then bnew
  else
    let (d, z) := t537 t;
    let o := t543 d;
    if z == 1 then t553 o else o

/-! most texts have none of these forms: one look at every token (`SmlSpec.tst`, with the state `SmlSpec.St`; `e` and `d` are one word q, 0 for no `e`, else d + 1) -/
-- the next `l`, `g` and q at the token k
def t554 (k l : UInt64) : UInt64 :=
  if k == 2 then 1 else if l == 0 then 0
  else if l == 1 then (if k == 6 then 2 else if k == 14 then 6 else 0)
  else if l == 2 then (if k == 14 then 3 else 0)
  else if l == 3 then (if k == 15 then 4 else 0)
  else if l == 4 then (if k == 14 then 5 else 0) else 0
def t555 (k g : UInt64) : UInt64 := if k == 1 then 1 else if g == 1 then 2 else if g == 2 then (if k == 6 then 3 else 0) else g
def t556 (t : Buf) (i j k l q : UInt64) : UInt64 :=
  if k == 1 then 0 else if k == 2 then 0
  else if (if l == 6 then k else 0) == 9 then 1
  else if q == 0 then 0
  else if (if q == 1 then (if k == 13 then k1 else if k == 7 then k1 else if k == 32 then k1 else if k == 72 then k1 else if k == 73 then k1 else if k == 64 then k1 else if k == 65 then k1
    else if k == 14 then t2 t i j else 0) else 0) == 1 then 0
  else t502 k (q - 1) + 1
-- the next `p`
def t559 (k p : UInt64) : UInt64 :=
  if k == 1 then 0 else if p < 2 then (if (if p == 1 then k else 0) == 14 then 2 else if k == 6 then 1 else 0) else if k == 7 then 3 else 2
-- a comparison
def t557 (k : UInt64) : UInt64 :=
  if k == 20 then k1 else if k == 60 then k1 else if k == 61 then k1 else if k == 62 then k1 else if k == 77 then k1 else if k == 78 then k1 else if k == 79 then k1 else if k == 83 then 1 else 0
-- 1: no small form from i to e
def t558 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, e, i, b, g, p, l, q => 0
  | n + 1, t, e, i, b, g, p, l, q =>
    if i < e then
      let k := bget t i;
      let j := t0 t i;
      let m := if k == 14 then (if b == 1 then 0 else t100 t i j) else 0;
      if (if k == 14 then (if b == 1 then k1 else if m == 186488 then k1 else if m == 186990 then 1 else 0) else if k == 113 then b else if k == 67 then 1 else 0) == 1 then 0
      else if (if k == 18 then (if g == 3 then k1 else 0) else if k == 17 then (if p == 3 then k1 else 0) else if k == 15 then (if l == 5 then 1 else 0) else 0) == 1 then 0
      else if (if q == 0 then 0 else if k == 1 then k1 else if q == 1 then t557 k else if k == 2 then 1 else 0) == 1 then 0
      else t558 n t e j (if k == 8 then k1 else if k == 17 then k1 else if k == 16 then 1 else if k == 6 then b else 0) (t555 k g) (t559 k p) (t554 k l) (t556 t i j k l q)
    else 1
-- **the small forms** (`SmlSpec.sml`)
def t545 (t : Buf) : Buf :=
  if t558 16777216 t (bsize t) 0 0 0 0 0 0 == 1 then t
  else
    let o := t544 (t500 16777216 t (bsize t) 0 0 bnew);
    if t539 o == 0 then bnew else o
end C

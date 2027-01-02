/- Nano/Lexer/Sml4: the code of the small forms, part 4 (specification: `SmlSpec.ty`, `tys`, `strs`, `tups`, `nomT`): tuple types with an enum, a structure, `Bool` or `Option` in them.
Testing/notes/ARRAYS.md, step 1.  Everything stands in one buffer `w`, which only grows, so after a type that is none the old table is still there.  In it are
* the words of the types read so far; the element that is being read is [c, end);
* the table: the entry at `h` has six words: the place of the entry before (0: none), its number (from 1 on), where `A` begins and ends, where `B` begins and ends;
* the stack: an entry has three words: 1 `(` or 2 `×`, the place of the entry below, where the element in front of it begins (it ends at the entry). -/
import Nano.Lexer.Sml
set_option linter.unusedVariables false
namespace C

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
        else if (if a == 14 then k1 else if a == 3 then k1 else if a == 4 then k1 else if a == 35 then k1 else if a == 36 then k1 else if a == 38 then k1 else if a == 96 then k1 else if a == 113 then 1 else 0) == 1 then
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
      let (d, w, q) := t530 16777216 t u j w h bnew;
      if (if bsize w == 0 then 0 else if bsize w < 16777216 then (if bsize d < 16777216 then (if bsize o < 16777216 then 1 else 0) else 0) else 0) == 1 then t534 n t e u w q (t6 16777216 d 0 (bsize d) (t6 16777216 t i j (t533 16777216 w q g o)))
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
-- the text with the structures for its tuple types, if it needs them: `if nomT t then tups .. else t`.  Empty: too long
def t537 (t : Buf) : Buf :=
  let e := bsize t;
  let (d, w, h) := t530 16777216 t e 0 (bpush bnew 0) 0 bnew;
  if (if bsize w < 16777216 then bsize w else 0) == 0 then bnew
  else if t536 16777216 w h == 1 then t534 16777216 t e 0 (bpush bnew 0) 0 bnew
  else t6 16777216 t 0 e bnew
end C

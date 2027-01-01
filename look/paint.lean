-- SPDX-License-Identifier: GPL-2.0-only
-- paint: one row of cells as pixels, 4 bytes each: blue, green, red, 0. An ordinary program: it knows nothing of the disk or the screen.
-- Input: 0 cells in the row (2 bytes, high one first), 2 width and 3 height of a cell, 4 scale (1 or 2: each pixel twice in both directions), 5 look: 0 dark, 1 light, 2 contrast, 6 mode
-- Mode 0: at 7 the font: letters 32 to 126 one after the other, each line by line, a byte of coverage per pixel; behind it the cells: letter, kind. Mode 1: a plain rectangle: at 7 its width, at 9 its height (2 bytes each), at 11 the kind whose ground it has.
-- Kinds, chosen only by the system: 0 output, 1 typed, 2 prompt, 3 status, 4 `stopped`, 5 the reason behind it, 6 title line, 7 cursor. A letter or a kind that is none: nothing comes out, and who asked sees that.
-- stdin: yes
-- Solarized is Ethan Schoonover's palette (MIT)
def dark (k : UInt64) : UInt64 := if k == 0 then 0x839496 else if k == 1 then 0x93A1A1 else if k == 2 then 0x268BD2 else if k == 3 then 0xB58900 else if k == 4 then 0xDC322F else if k == 5 then 0x93A1A1 else if k == 6 then 0x93A1A1 else 0x002B36
def light (k : UInt64) : UInt64 := if k == 0 then 0x657B83 else if k == 1 then 0x586E75 else if k == 2 then 0x268BD2 else if k == 3 then 0xB58900 else if k == 4 then 0xDC322F else if k == 5 then 0x586E75 else if k == 6 then 0x586E75 else 0xFDF6E3
def high (k : UInt64) : UInt64 := if k == 0 then 0xF2F2F2 else if k == 1 then 0xFFFFFF else if k == 2 then 0x6CB6FF else if k == 3 then 0xFFD75F else if k == 4 then 0xFF7B72 else if k == 5 then 0xFFFFFF else if k == 6 then 0xFFFFFF else 0x0A0A0A
def ink (l k : UInt64) : UInt64 := if l == 0 then dark k else if l == 1 then light k else high k
def ground (l k : UInt64) : UInt64 := if l == 0 then (if k == 6 then 0x073642 else if k == 7 then 0x93A1A1 else 0x002B36) else if l == 1 then (if k == 6 then 0xEEE8D5 else if k == 7 then 0x586E75 else 0xFDF6E3) else (if k == 6 then 0x303030 else if k == 7 then 0xF2F2F2 else 0x0A0A0A)
-- one colour of the two, a of 255 parts of the ink; * 32897 >>> 23 is / 255
def mix (f g a : UInt64) : UInt64 := ((f * a + g * (255 - a)) * 32897) >>> 23
def dot (x : List UInt8) (f g a : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o (mix (f &&& 255) (g &&& 255) a)) (mix ((f >>> 8) &&& 255) ((g >>> 8) &&& 255) a)) (mix (f >>> 16) (g >>> 16) a)) 0
def twice (x : List UInt8) (f g a : UInt64) (o : List UInt8) : List UInt8 := if rd x 4 == 2 then dot x f g a (dot x f g a o) else dot x f g a o
-- the pixels from q up to e of a line of a letter
def span : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, f, g, q, e, o => o
  | n + 1, x, f, g, q, e, o => if q < e then span n x f g (q + 1) e (twice x f g (rd x q) o) else o
-- line y of the cell at i
def cell (x : List UInt8) (i y : UInt64) (o : List UInt8) : List UInt8 :=
  let k := rd x (i + 1);
  let q := 7 + ((rd x i - 32) * rd x 3 + y) * rd x 2;
  span 64 x (ink (rd x 5) k) (ground (rd x 5) k) q (q + rd x 2) o
def row : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, y, o => o
  | n + 1, x, i, e, y, o => if i < e then row n x (i + 2) e y (cell x i y o) else o
-- line y of the letters, as often as the scale says
def down (x : List UInt8) (i e y : UInt64) (o : List UInt8) : List UInt8 :=
  if rd x 4 == 2 then row 1024 x i e y (row 1024 x i e y o) else row 1024 x i e y o
def rows : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, y, o => o
  | n + 1, x, i, e, y, o => if y < rd x 3 then rows n x i e (y + 1) (down x i e y o) else o
def good : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 0
  | n + 1, x, i, e => if i < e then (if 32 ≤ rd x i && rd x i ≤ 126 && rd x (i + 1) ≤ 7 then good n x (i + 2) e else 0) else 1
def plain : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, g, k, o => o
  | n + 1, x, g, k, o => if 0 < k then plain n x g (k - 1) (dot x g g 0 o) else o
def m (x : List UInt8) : List UInt8 :=
  if rd x 6 == 1 then plain 524288 x (ground (rd x 5) (rd x 11)) ((rd x 7 * 256 + rd x 8) * (rd x 9 * 256 + rd x 10)) [] else
  let i := 7 + 95 * rd x 2 * rd x 3;
  let e := i + 2 * (rd x 0 * 256 + rd x 1);
  if rd x 6 != 0 || rd x 4 < 1 || 2 < rd x 4 || 2 < rd x 5 || len x != e || good 1024 x i e != 1 then [] else
  rows 64 x i e 0 []

-- SPDX-License-Identifier: GPL-2.0-only
-- pixels: some lines of the picture of rows of cells. A new version of nano's Testing/programs/drivers/nano/screen.lean, see CREDITS.md
-- Input: cells in a row, width and height of a cell; the first line and how many (2 bytes each, high one first); the font: letters 32 to 126, a byte for each pixel, line by line: how much of it is covered; the cells, two bytes each: letter, look
-- Output: the pixels, 4 bytes each: blue, green, red, 0
-- stdin: yes
-- one colour, a of 255 parts of it: for these numbers * 32897 >>> 23 is / 255
def part (c a : UInt64) : UInt64 := (c * a * 32897) >>> 23
def dot (x : List UInt8) (r g b : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o b) g) r) 0
-- line y of a letter: the coverage from q up to e; k is 2 for the dim ones
def ink : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, q, e, o => o
  | n + 1, x, k, q, e, o =>
    if q < e then
      let a := rd x q;
      ink n x k (q + 1) e (if k == 2 then dot x (part 90 a) (part 140 a) (part 200 a) o else dot x a a a o)
    else o
-- pixels p up to rd x 1 of a cell without a letter; k: 0 nothing, 3 to 8 the bars
def bar : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, y, p, o => o
  | n + 1, x, k, y, p, o =>
    if p < rd x 1 then bar n x k y (p + 1) (
      if k == 3 && p < 5 then dot x 0 220 0 o else
      if k == 7 && p < 5 then dot x 80 150 255 o else
      if k == 8 && p < 5 && y % 4 < 2 then dot x 0 220 0 o else
      if k == 4 && p < 2 then dot x 150 150 150 o else
      if k == 5 && p < 5 && y % 4 < 2 then dot x 255 60 60 o else
      if k == 6 && p < 5 && y % 12 < 6 then dot x 240 200 0 o else dot x 0 0 0 o)
    else o
-- line y of the cell at i
def cell (x : List UInt8) (i y : UInt64) (o : List UInt8) : List UInt8 :=
  let k := rd x (i + 1);
  let q := 7 + ((rd x i - 32) * rd x 2 + y) * rd x 1;
  if k == 1 || k == 2 then ink 256 x k q (q + rd x 1) o else bar 256 x k y 0 o
def line : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, y, o => o
  | n + 1, x, i, e, y, o => if i < e then line n x (i + 2) e y (cell x i y o) else o
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, y, e, o => o
  | n + 1, x, y, e, o =>
    if y < e then
      let i := 7 + 95 * rd x 1 * rd x 2 + y / rd x 2 * (2 * rd x 0);
      go n x (y + 1) e (line 256 x i (i + 2 * rd x 0) (y % rd x 2) o)
    else o
def m (x : List UInt8) : List UInt8 :=
  let y := rd x 3 * 256 + rd x 4;
  go 65536 x y (y + rd x 5 * 256 + rd x 6) []

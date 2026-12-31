-- SPDX-License-Identifier: GPL-2.0-only
-- desk: what the machine does next, as nano/drive.lean does it for the trusted screen: records for the base, 16 bytes each, three numbers a b c and a fourth: 1 copy c bytes from a to b, 2 write the 8 bytes b c to a, 3 run program a on b bytes, 5 wait for a key or the clock, 6 + 256 * z draw c lines of z bytes from a on, from line b on, 7 stop
-- The input of all three programs is the beginning of the base's memory. 0: 1 if the last program gave up; 8: the length of its output; 24: the key; 32: 1 if it was the clock, 40: then the time (16 bytes); 56: what this program does next
--   64: the screen: width, height, pixels from line to line, 1 if blue comes first, 4 bytes each; 96: for `paint`, the first line and how many; 128: the state, see step.lean
--   512: where the large font is, where the table of files, how many files, where all this ends, 4 bytes each; 528: the small font; the rest
-- stdin: yes
-- lib: tree
def w4 (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
def rcd (x : List UInt8) (k a b c : UInt64) (o : List UInt8) : List UInt8 := w4 x k (w4 x c (w4 x b (w4 x a o)))
-- draw lines y to e - 1, at most 100 at a time
def lines : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, y, e, o => o
  | n + 1, x, y, e, o =>
    if y < e then
      let c := if e - y < 100 then e - y else 100;
      lines n x (y + c) e (rcd x (6 + 1024 * l4 x 64) 0x200000 y c (rcd x 3 1 (l4 x 524) 0 (rcd x 2 96 y c o)))
    else o
-- the lines of the digits of a clock whose pane has h lines from y on: `clock` in paint.lean, behind 2 lines of frame, the title, 2 more, and with 2 behind it
def digits (x : List UInt8) (y h : UInt64) (o : List UInt8) : List UInt8 :=
  let g := rd x 529 + 4;
  if h < g + 2 then o else
  let k := 3 * rd x (l4 x 512 + 1);
  let t := mid x k (h - g - 2);
  lines 9 x (y + g + t) (y + g + t + (if k < h - g - 2 then k else h - g - 2)) o
-- those of all clocks in the tree at p, whose rectangle has h lines from y on
def clocks : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, y, h, o => o
  | n + 1, x, p, y, h, o =>
    if rd x p == 0 then (if kind x p == 1 then digits x y h o else o) else
    let q := skip 31 x (p + 4);
    if rd x p == 1 then clocks n x q y h (clocks n x (p + 4) y h o) else clocks n x q (y + h / 2) (h - h / 2) (clocks n x (p + 4) y (h / 2) o)
-- wait; then `step`, and this program again
def wait (x : List UInt8) (o : List UInt8) : List UInt8 :=
  rcd x 3 2 (l4 x 524) 0 (rcd x 1 0x1200000 0 16 (rcd x 1 0x200000 128 160 (rcd x 3 0 (l4 x 524) 0 (rcd x 1 0x1200000 0 56 (rcd x 5 0 0 0 o)))))
def m (x : List UInt8) : List UInt8 :=
  let f := rd x 56;
  if f == 0 then rcd x 3 2 528 0 (rcd x 2 56 1 0 (rcd x 1 0x1340000 512 16 (rcd x 1 0x1300000 64 16 []))) else
  if f == 1 then
    if l4 x 64 < 80 || 5000 < l4 x 64 || l4 x 68 < 80 || 65535 < l4 x 68 || 1 < l4 x 76 || 1048576 < l4 x 524 then rcd x 7 0 0 0 [] else
    -- a clock, beside it a picture and a text below that: 1  0 1  2  0 2  0 3
    let o := rcd x 2 176 0x300 0 (rcd x 2 168 2 0x200 (rcd x 2 160 1 0x100 (rcd x 1 0x1340000 512 (l4 x 524 - 512) (rcd x 2 56 2 0 []))));
    rcd x 3 2 (l4 x 524) 0 o
  else if f == 2 then rcd x 3 2 (l4 x 524) 0 (rcd x 2 56 3 0 (lines 700 x 0 (l4 x 68) [])) else
  if f == 3 then wait x (rcd x 2 56 4 0 []) else
  if rd x 0 != 0 || l4 x 8 != 160 then rcd x 7 0 0 0 [] else
  wait x (if rd x 32 == 1 then clocks 31 x 160 0 (l4 x 68) [] else lines 700 x 0 (l4 x 68) [])

-- SPDX-License-Identifier: GPL-2.0-only
-- paint: some lines of the picture of a state. Every pane is a function that says one pixel's colour; only `row` puts pixels, so a pane cannot reach beyond its rectangle
-- Input: see desk.lean; the first line and how many at 96, 4 bytes each, low one first
-- Output: the pixels, 4 bytes each
-- stdin: yes
-- lib: tree
/- ---- letters. f: where the font stands: width, height, then 95 letters, a byte for each pixel -/
def ink (x : List UInt8) (f c i y : UInt64) : UInt64 := if 32 ≤ c && c < 127 then rd x (f + 2 + ((c - 32) * rd x (f + 1) + y) * rd x f + i) else 0
/- ---- what a line of a pane is. k: 0 nothing; 1 letters from a to b, line s of them, c their colour: 1 for each of blue, 256, 65536; 5 the same, moved to the left: a red < stands in front. If they do not fit into the e pixels of the line, a red > stands where they are cut; 2 a picture: a its line, b its width, s how large a pixel, c where it begins; 3 the time and 4 the date, a: line s of them, c where they begin -/
def digit (n : UInt64) : UInt64 := 48 + n % 10
-- letter j of the time, 8 of them; before the first tick the month is 0
def tim (x : List UInt8) (j : UInt64) : UInt64 :=
  if j == 2 || j == 5 then 58 else
  if rd x 130 == 0 then 45 else
  let n := rd x (132 + j / 3);
  if j % 3 == 0 then digit (n / 10) else digit n
-- letter j of the date, 10 of them
def dat (x : List UInt8) (j : UInt64) : UInt64 :=
  if j == 4 || j == 7 || rd x 130 == 0 then 45 else
  let y := l2 x 128;
  if j < 4 then digit (if j == 0 then y / 1000 else if j == 1 then y / 100 else if j == 2 then y / 10 else y) else
  let n := if j < 7 then rd x 130 else rd x 131;
  if j == 5 || j == 8 then digit (n / 10) else digit n
-- the colour of pixel i in it: the panes. What they say is a number, and only its low 24 bits are used
def pix (x : List UInt8) (k a b s c e i : UInt64) : UInt64 :=
  if k == 1 || k == 5 then
    let w := rd x 528;
    let q := a + i / w;
    if k == 5 && i < w then ink x 528 60 i s * 65536 else
    if a + e / w < b && e / w ≤ i / w + 1 then (if i / w + 1 == e / w || e < w then ink x 528 62 (i % w) s * 65536 else 0) else
    if q < b then ink x 528 (rd x q) (i % w) s * c else 0
  else if i < c then 0
  else if k == 2 then
    let q := (i - c) / s;
    if q < b then rd x (a + 3 * q) * 65536 + rd x (a + 3 * q + 1) * 256 + rd x (a + 3 * q + 2) else 0
  else if k == 3 then
    let w := 2 * rd x a;
    let j := (i - c) / w;
    if j < 8 then ink x a (tim x j) ((i - c) % w / 2) s * 65792 else 0
  else if k == 4 then
    let w := rd x a;
    let j := (i - c) / w;
    if j < 10 then ink x a (dat x j) ((i - c) % w) s * 65793 else 0
  else 0
/- ---- the manager: only here are pixels put -/
def dot (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 :=
  if rd x 76 == 0 then put (put (put (put o (c >>> 16)) (c >>> 8)) c) 0 else put (put (put (put o c) (c >>> 8)) (c >>> 16)) 0
def fill : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, e, o => o
  | n + 1, x, c, e, o => if 0 < e then fill n x c (e - 1) (dot x c o) else o
def span : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, a, b, s, c, i, e, o => o
  | n + 1, x, k, a, b, s, c, i, e, o => if i < e then span n x k a b s c (i + 1) e (dot x (pix x k a b s c e i) o) else o
/- ---- the panes: line y of h, w pixels wide -/
-- behind the number at p; the number
def past : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if 48 ≤ rd x p && rd x p < 58 then past n x (p + 1) else p
def num : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, r => r
  | n + 1, x, p, r => if 48 ≤ rd x p && rd x p < 58 then num n x (p + 1) (r * 10 + rd x p - 48) else r
-- a picture: P6, width, height, 255, each with one byte behind it, then 3 bytes for a pixel
def ppm (x : List UInt8) (d s w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let p := past 5 x (d + 3) + 1;
  let b := num 5 x (d + 3) 0;
  let c := num 5 x p 0;
  let t := mid x (c * s) h;
  if rd x d == 80 && rd x (d + 1) == 54 && t ≤ y && (y - t) / s < c then span 65536 x 2 (past 5 x p + 5 + 3 * b * ((y - t) / s)) b s (mid x (b * s) w) 0 w o else fill 65536 x 0 w o
def clock (x : List UInt8) (w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let a := l4 x 512;
  let g := rd x (a + 1);
  let t := mid x (3 * g) h;
  if t ≤ y && y < t + 2 * g then span 65536 x 3 a 0 ((y - t) / 2) (mid x (16 * rd x a) w) 0 w o else
  if t ≤ y && y < t + 3 * g then span 65536 x 4 a 0 (y - t - 2 * g) (mid x (10 * rd x a) w) 0 w o else fill 65536 x 0 w o
def text (x : List UInt8) (d s w y : UInt64) (o : List UInt8) : List UInt8 :=
  let g := rd x 529;
  let j := s % 4096 + y / g;
  if j < l4 x d then span 65536 x (if s < 4096 then 1 else 5) (l4 x (d + 4 + 4 * j) + s / 4096 * 40) (l4 x (d + 8 + 4 * j) - 1) (y % g) 65793 0 w o else fill 65536 x 0 w o
def names (x : List UInt8) (s w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let g := rd x 529;
  let c := h / g;
  let j := y / g + (if s < c then 0 else s + 1 - c) + 1;
  let q := ent x j;
  if j < l4 x 520 then span 65536 x 1 (l4 x (q + 4)) (l4 x (q + 4) + l4 x (q + 8)) (y % g) (if j == s + 1 then 65792 else 65793) 0 w o else fill 65536 x 0 w o
/- ---- the frame. c: its colour, p: the pane -/
def inside (x : List UInt8) (c p w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let g := rd x 529;
  let q := ent x (rd x (p + 1));
  if y < g then span 65536 x 1 (l4 x (q + 4)) (l4 x (q + 4) + l4 x (q + 8)) y 65793 0 w o else
  if y < g + 2 then fill 65536 x c w o else
  let k := l4 x q;
  let s := l2 x (p + 2);
  if k == 0 then names x s w (h - g - 2) (y - g - 2) o else
  if k == 1 then clock x w (h - g - 2) (y - g - 2) o else
  if k == 2 then ppm x (l4 x (q + 12)) (s + 1) w (h - g - 2) (y - g - 2) o else text x (l4 x (q + 12)) s w (y - g - 2) o
def leaf (x : List UInt8) (c p w h y : UInt64) (o : List UInt8) : List UInt8 :=
  if w < 5 || y < 2 || h ≤ y + 2 then fill 65536 x c w o else fill 2 x c 2 (inside x c p (w - 4) (h - 4) (y - 2) (fill 2 x c 2 o))
-- line y of the tree at p in a rectangle of w x h; t: the pane with the focus
def row : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, p, w, h, y, o => o
  | n + 1, x, t, p, w, h, y, o =>
    if rd x p == 0 then leaf x (if p == t then 0x40A0FF else 0x303840) p w h y o else
    let q := skip 31 x (p + 4);
    if rd x p == 1 then row n x t q (w - w / 2) h y (row n x t (p + 4) (w / 2) h y o)
    else if y < h / 2 then row n x t (p + 4) w (h / 2) y o else row n x t q w (h - h / 2) (y - h / 2) o
def rows : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, y, e, o => o
  | n + 1, x, t, y, e, o => if y < e then rows n x t (y + 1) e (row 31 x t 160 (l4 x 64) (l4 x 68) y o) else o
def m (x : List UInt8) : List UInt8 := rows 100 x (spot 31 x 160 (rd x 144)) (l4 x 96) (l4 x 96 + l4 x 100) []

-- SPDX-License-Identifier: GPL-2.0-only
-- paint: some lines of the picture of a state. Every pane is a function that says one pixel's colour; only `row` puts pixels, so a pane cannot reach beyond its rectangle
-- Input: see desk.lean; the first line and how many at 96, 4 bytes each, low one first
-- Output: the pixels, 4 bytes each
-- stdin: yes
-- lib: tree
/- ---- letters. f: where the font stands: width, height, then 95 letters, a byte for each pixel -/
def ink (x : List UInt8) (f c i y : UInt64) : UInt64 := if 32 ≤ c && c < 127 then rd x (f + 2 + ((c - 32) * rd x (f + 1) + y) * rd x f + i) else 0
/- ---- what a line of a pane is. k: 0 nothing; 1 letters from a to b, line s of them, c their colour: 1 for each of blue, 256, 65536; if they do not fit into the e pixels of the line, a red > stands where they are cut; 2 a picture: a its line, b its width, s how large a pixel, c where it begins; 3 the time and 4 the date, a: line s of them, c where they begin -/
def digit (n : UInt64) : UInt64 := 48 + n % 10
-- 1 if the time can be one, as UEFI says it; before the first tick, and if the firmware's clock failed, all is 0
def sane (x : List UInt8) : UInt64 :=
  let y := l2 x 128;
  if 1900 ≤ y && y ≤ 9999 && 1 ≤ rd x 130 && rd x 130 ≤ 12 && 1 ≤ rd x 131 && rd x 131 ≤ 31 && rd x 132 < 24 && rd x 133 < 60 && rd x 134 < 60 then 1 else 0
-- letter j of the time, 8 of them
def tim (x : List UInt8) (j : UInt64) : UInt64 :=
  if j == 2 || j == 5 then 58 else
  if sane x == 0 then 45 else
  let n := rd x (132 + j / 3);
  if j % 3 == 0 then digit (n / 10) else digit n
-- letter j of the date, 10 of them
def dat (x : List UInt8) (j : UInt64) : UInt64 :=
  if j == 4 || j == 7 || sane x == 0 then 45 else
  let y := l2 x 128;
  if j < 4 then digit (if j == 0 then y / 1000 else if j == 1 then y / 100 else if j == 2 then y / 10 else y) else
  let n := if j < 7 then rd x 130 else rd x 131;
  if j == 5 || j == 8 then digit (n / 10) else digit n
-- the colour of pixel i in it: the panes. What they say is a number, and only its low 24 bits are used
def pix (x : List UInt8) (k a b s c e i : UInt64) : UInt64 :=
  if k == 1 then
    let w := rd x 528;
    let q := a + i / w;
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
-- a picture: P6, width, height, 255, each with one byte behind it, then 3 bytes for a pixel. Where it is cut at the right or below, the edge is red
def ppm (x : List UInt8) (d s w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let p := past 5 x (d + 3) + 1;
  let b := num 5 x (d + 3) 0;
  let c := num 5 x p 0;
  let t := mid x (c * s) h;
  let v := if w < b * s && 2 ≤ w then w - 2 else w;
  if rd x d == 80 && rd x (d + 1) == 54 && h < c * s && h < y + 3 then fill 65536 x 16711680 w o else
  if rd x d == 80 && rd x (d + 1) == 54 && t ≤ y && (y - t) / s < c then fill 2 x 16711680 (w - v) (span 65536 x 2 (past 5 x p + 5 + 3 * b * ((y - t) / s)) b s (mid x (b * s) w) 0 v o) else fill 65536 x 0 w o
def clock (x : List UInt8) (w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let a := l4 x 512;
  let g := rd x (a + 1);
  let t := mid x (3 * g) h;
  if t ≤ y && y < t + 2 * g then span 65536 x 3 a 0 ((y - t) / 2) (mid x (16 * rd x a) w) 0 w o else
  if t ≤ y && y < t + 3 * g then span 65536 x 4 a 0 (y - t - 2 * g) (mid x (10 * rd x a) w) 0 w o else fill 65536 x 0 w o
/- ---- a text, byte by byte as it is in the file, with the marks of the trusted screen (`marks` in ../../spec/Session.lean): a letter for a visible byte; in another colour ---> for a tab, . for a space at the end of a line, \r, \x1b; % behind a last line without its newline
   q: the byte, j: which of its cells, p: the cell of the line at which it begins. t: the end of the line, z: where the spaces at its end begin -/
def wide (x : List UInt8) (t q p : UInt64) : UInt64 :=
  let b := rd x q;
  if q == t then 1 else if b == 9 then 8 - p % 8 else if 32 ≤ b && b < 127 then 1 else if b == 13 then 2 else 4
def hexa (n : UInt64) : UInt64 := if n < 10 then 48 + n else 87 + n
-- the letter in the cell; 256 more if it is a mark
def sign (x : List UInt8) (t z q j p : UInt64) : UInt64 :=
  let b := rd x q;
  if q == t then 293 else
  if b == 9 then (if j == 7 - p % 8 then 318 else 301) else
  if 32 ≤ b && b < 127 then (if b == 32 && z ≤ q then 302 else b) else
  if j == 0 then 348 else if b == 13 then 370 else if j == 1 then 376 else if j == 2 then 256 + hexa (b / 16) else 256 + hexa (b % 16)
def trail : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, a, z => z
  | n + 1, x, a, z => if a < z then (if rd x (z - 1) == 32 then trail n x a (z - 1) else z) else z
-- line y of a letter: white; a mark: blue-green; 512 more: red
def stamp : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, y, i, o => o
  | n + 1, x, c, y, i, o => if i < rd x 528 then stamp n x c y (i + 1) (dot x (ink x 528 (c % 256) i y * (if c < 256 then 65793 else if c < 512 then 257 else 65536)) o) else o
-- the cells up to c1, those before c0 are not drawn. e: behind the last byte, or behind the %; l: the cell for the red <
def cells : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, z, e, y, c0, c1, l, q, j, p, o => o
  | n + 1, x, t, z, e, y, c0, c1, l, q, j, p, o =>
    let c := p + j;
    if c < c1 then
      let k := if q < e then wide x t q p else 1;
      let s := if c == l then 572 else if c + 1 == c1 && (q + 1 < e || (q < e && j + 1 < k)) then 574 else if q < e then sign x t z q j p else 32;
      let r := if c < c0 then o else stamp 256 x s y 0 o;
      if j + 1 < k then cells n x t z e y c0 c1 l q (j + 1) p r else cells n x t z e y c0 c1 l (if q < e then q + 1 else q) 0 (p + k) r
    else o
-- d: how many lines, where each begins, and one more; f: the end of the file. Only whole lines
def text (x : List UInt8) (d f s w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let g := rd x 529;
  let i := s % 4096 + y / g;
  if g * (y / g + 1) ≤ h && i < l4 x d then
    let a := l4 x (d + 4 + 4 * i);
    let t := l4 x (d + 8 + 4 * i) - 1;
    let e := if t == f then t + 1 else t;
    let c := s / 4096 * 40;
    let n := w / rd x 528;
    fill 65536 x 0 (w - n * rd x 528) (cells 66200 x t (trail (len' x) x a t) e (y % g) c (c + n) (if 0 < c && a < e then c else 4294967295) a 0 0 o)
  else fill 65536 x 0 w o
def names (x : List UInt8) (s w h y : UInt64) (o : List UInt8) : List UInt8 :=
  let g := rd x 529;
  let c := h / g;
  let j := y / g + (if s < c then 0 else s + 1 - c) + 1;
  let q := ent x j;
  if g * (y / g + 1) ≤ h && j < l4 x 520 then span 65536 x 1 (l4 x (q + 4)) (l4 x (q + 4) + l4 x (q + 8)) (y % g) (if j == s + 1 then 65792 else 65793) 0 w o else fill 65536 x 0 w o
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
  if k == 2 then ppm x (l4 x (q + 12)) (s + 1) w (h - g - 2) (y - g - 2) o else text x (l4 x (q + 12)) (l4 x (q + 12) + l4 x (q + 16)) s w (h - g - 2) (y - g - 2) o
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

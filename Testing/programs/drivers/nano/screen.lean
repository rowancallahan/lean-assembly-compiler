-- screen: some lines of the picture of a text. Input: columns, rows, width and height of a letter's cell (a byte each); the first line and how many (2 bytes each, high one first); 16 colours for letters and one behind them (3 bytes each);
-- the font: 256 letters, a byte of coverage for each pixel, 0 to 255, line by line; then the text, for each letter its byte and its colour. Output: the pixels, line by line, 3 bytes of colour and a 0.
-- stdin: yes
-- channel j of colour k mixed with the one behind: a of 255 parts. For these numbers * 32897 >>> 23 is / 255, and much faster
def mx (x : List UInt8) (k a j : UInt64) : UInt64 := ((rd x (56 + j) * (255 - a) + rd x (8 + k * 3 + j) * a) * 32897) >>> 23
-- all mixtures, i = k * 256 + a; three channels in one number
def mix : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, t => t
  | n + 1, x, i, t =>
    let k := i >>> 8;
    let a := i &&& 255;
    mix n x (i + 1) (bpush t (mx x k a 0 + mx x k a 1 * 256 + mx x k a 2 * 65536))
-- the rows of the text, each as (place of its first letter) * 256 + its length; s: start of this row, l: its length so far
def rows : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, c, s, l, b => bpush b (s * 256 + l)
  | n + 1, x, c, s, l, b =>
    if s + 2 * l < len x then
      if rd x (s + 2 * l) == 10 then rows n x c (s + 2 * l + 2) 0 (bpush b (s * 256 + l))
      else if l == c then rows n x c (s + 2 * l) 1 (bpush b (s * 256 + l))
      else rows n x c s (l + 1) b
    else bpush b (s * 256 + l)
def dot (x : List UInt8) (o : List UInt8) (a : UInt64) : List UInt8 := put (put (put (put o a) (a >>> 8)) (a >>> 16)) 0
-- one line of a letter: the coverage from q up to e, in the colour that begins at k in t
def ink : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, k, q, e, o => o
  | n + 1, x, t, k, q, e, o => if q < e then ink n x t k (q + 1) e (dot x o (bget t (k + rd x q))) else o
def bare : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, a, q, o => o
  | n + 1, x, a, q, o => if q < rd x 2 then bare n x a (q + 1) (dot x o a) else o
-- line y of the cell at column c, in a row of l letters at s; g: the font begins there
def one (x : List UInt8) (t : Buf) (s l y c : UInt64) (o : List UInt8) : List UInt8 :=
  if c < l then
    let q := 59 + (rd x (s + 2 * c) * rd x 3 + y) * rd x 2;
    ink 256 x t ((rd x (s + 2 * c + 1) &&& 15) * 256) q (q + rd x 2) o
  else bare 256 x (bget t 0) 0 o
def line : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, s, l, y, c, o => o
  | n + 1, x, t, s, l, y, c, o => if c < rd x 0 then line n x t s l y (c + 1) (one x t s l y c o) else o
-- the lines k up to e of the screen; h: the first row that is shown
def go : Nat → List UInt8 → Buf → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, b, k, h, e, o => o
  | n + 1, x, t, b, k, h, e, o =>
    if k < e then
      let a := if h + k / rd x 3 < bsize b then bget b (h + k / rd x 3) else 0;
      go n x t b (k + 1) h e (line 256 x t (a / 256) (a % 256) (k % rd x 3) 0 o)
    else o
def m (x : List UInt8) : List UInt8 :=
  let b := rows (len' x) x (rd x 0) (59 + 256 * rd x 2 * rd x 3) 0 bnew;
  let y := rd x 4 * 256 + rd x 5;
  go 65536 x (mix 4096 x 0 bnew) b y (if rd x 1 < bsize b then bsize b - rd x 1 else 0) (y + rd x 6 * 256 + rd x 7) []

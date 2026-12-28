-- screen: a picture of a text. Input: columns, rows (a byte each), the font (256 letters of 16 bytes), the text. Output: rows * 16 lines of `columns` bytes, a pixel per bit, the left one highest.
-- the rows of the text, each as (place of its first byte) * 256 + its length; s: start of this row, i: here
def rows : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, c, s, i, b => bpush b (s * 256 + (i - s))
  | n + 1, x, c, s, i, b =>
    if i < len x then
      if rd x i == 10 then rows n x c (i + 1) (i + 1) (bpush b (s * 256 + (i - s)))
      else if i - s == c then rows n x c i (i + 1) (bpush b (s * 256 + (i - s)))
      else rows n x c s (i + 1) b
    else bpush b (s * 256 + (i - s))
-- line y (0 to 15) of a row of l letters at s, from column c up to w
def line : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, l, y, w, c, o => o
  | n + 1, x, s, l, y, w, c, o => if c < w then line n x s l y w (c + 1) (put o (if c < l then rd x (2 + rd x (s + c) * 16 + y) else 0)) else o
-- all lines k up to e; t: the first row that is shown
def go : Nat → List UInt8 → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, t, e, k, o => o
  | n + 1, x, b, t, e, k, o =>
    if k < e then
      let a := if t + k / 16 < bsize b then bget b (t + k / 16) else 0;
      go n x b t e (k + 1) (line 256 x (a / 256) (a % 256) (k % 16) (rd x 0) 0 o)
    else o
def m (x : List UInt8) : List UInt8 :=
  let b := rows (len' x) x (rd x 0) 4098 4098 bnew;
  go 4096 x b (if rd x 1 < bsize b then bsize b - rd x 1 else 0) (rd x 1 * 16) 0 []

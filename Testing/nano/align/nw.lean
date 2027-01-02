-- nw: Needleman-Wunsch global alignment score, match +2, mismatch -1, gap -2 (Int as UInt64 two's complement).
-- ONE Buf holds two DP rows (row i at offset (i &&& 1) * (e + 1)), updated in place with bset; i0 runs twice because its
-- fuel len' x is < 2 (e + 1). (nw_rows.lean uses a Buf per row: out of work memory near 64 rows.)
-- Input: byte 0 = la, then a (la bytes), then b (the rest). Output: the result, 8 bytes little-endian (two's complement).
-- example: "GATTACA" vs "GCATGCU" -> 2
-- input  (hex): 07 47 41 54 54 41 43 41 47 43 41 54 47 43 55
-- expect (hex): 02 00 00 00 00 00 00 00
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def n2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then b else a
def i0 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, e, r => r
  | n + 1, j, e, r => if e < j then r else i0 n (j + 1) e (bpush r (0 - 2 * j))
def r1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, c, j, e, o, u, w, b => b
  | n + 1, x, c, j, e, o, u, w, b =>
    if e < j then b else
    let s : UInt64 := if rd x (o + j) == c then 2 else 0 - 1;
    r1 n x c (j + 1) e o u w (bset b (w + j) (x2 (x2 (bget b (u + j) - 2) (bget b (w + j - 1) - 2)) (bget b (u + j - 1) + s)))
def r2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, a, e, b => b
  | n + 1, x, i, a, e, b =>
    if a < i then b else
    r2 n x (i + 1) a e (r1 (len' x) x (rd x i) 1 e a (((i - 1) &&& 1) * (e + 1)) ((i &&& 1) * (e + 1))
      (bset b ((i &&& 1) * (e + 1)) (0 - 2 * i)))
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  let a := rd x 0;
  let e := len x - 1 - a;
  if len x < a + 1 then [] else
  g 8 x (bget (r2 (len' x) x 1 a e (i0 (len' x) 0 e (i0 (len' x) 0 e bnew))) ((a &&& 1) * (e + 1) + e)) []
-- case (hex): 00
-- case (hex): 00 41 43 47
-- case (hex): 03 41 43 47
-- case (hex): 04 41 43 47 54 54 47 43 41
-- case (hex): 0a 41 41 41 41 43 43 43 43 47 47 54 54 54 54 47 47 47 41 41 41

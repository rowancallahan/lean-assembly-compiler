-- ed: Levenshtein edit distance (unit costs).
-- ONE Buf holds two DP rows (row i at offset (i &&& 1) * (e + 1)), updated in place with bset; i0 runs twice because its
-- fuel len' x is < 2 (e + 1). (ed_rows.lean uses a Buf per row: out of work memory near 64 rows.)
-- Input: byte 0 = la, then a (la bytes), then b (the rest). Output: the result, 8 bytes little-endian (two's complement).
-- example: la=6 "kitten" "sitting" -> 3
-- input  (hex): 06 6b 69 74 74 65 6e 73 69 74 74 69 6e 67
-- expect (hex): 03 00 00 00 00 00 00 00
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def n2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then b else a
def i0 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, e, r => r
  | n + 1, j, e, r => if e < j then r else i0 n (j + 1) e (bpush r (j))
def r1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, c, j, e, o, u, w, b => b
  | n + 1, x, c, j, e, o, u, w, b =>
    if e < j then b else
    let s : UInt64 := if rd x (o + j) == c then 0 else 1;
    r1 n x c (j + 1) e o u w (bset b (w + j) (n2 (n2 (bget b (u + j) + 1) (bget b (w + j - 1) + 1)) (bget b (u + j - 1) + s)))
def r2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, a, e, b => b
  | n + 1, x, i, a, e, b =>
    if a < i then b else
    r2 n x (i + 1) a e (r1 (len' x) x (rd x i) 1 e a (((i - 1) &&& 1) * (e + 1)) ((i &&& 1) * (e + 1))
      (bset b ((i &&& 1) * (e + 1)) (i)))
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  let a := rd x 0;
  let e := len x - 1 - a;
  if len x < a + 1 then [] else
  g 8 x (bget (r2 (len' x) x 1 a e (i0 (len' x) 0 e (i0 (len' x) 0 e bnew))) ((a &&& 1) * (e + 1) + e)) []
-- case (hex): 00
-- case (hex): 00 61 62 63
-- case (hex): 03 61 62 63
-- case (hex): 04 41 43 47 54 54 47 43 41
-- case (hex): 05 68 65 6c 6c 6f 79 65 6c 6c 6f 77

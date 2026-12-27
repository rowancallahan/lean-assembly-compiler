-- nw_rows: Needleman-Wunsch global alignment score, match +2, mismatch -1, gap -2. Scores are Int, encoded as UInt64
-- two's complement (wrapping + and -); the signed compare adds h = 2^63 (= flips the top bit; `^^^` is not in the parser) and compares unsigned.
-- Input as in ed.lean. Output: the score, 8 bytes little-endian two's complement.
-- example: "GATTACA" vs "GCATGCU" -> 2 with these costs
-- input  (hex): 07 47 41 54 54 41 43 41 47 43 41 54 47 43 55
-- expect (hex): 02 00 00 00 00 00 00 00
def h : UInt64 := 9223372036854775808
def x2 (a b : UInt64) : UInt64 := if b + h < a + h then a else b
def x3 (a b c : UInt64) : UInt64 := x2 (x2 a b) c
def i0 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, e, r => r
  | n + 1, j, e, r => if e < j then r else i0 n (j + 1) e (bpush r (0 - 2 * j))
def r1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, x, c, j, e, o, p, q => q
  | n + 1, x, c, j, e, o, p, q =>
    if e < j then q else
    let s : UInt64 := if rd x (o + j) == c then 2 else 0 - 1;
    r1 n x c (j + 1) e o p (bpush q (x3 (bget p j - 2) (bget q (j - 1) - 2) (bget p (j - 1) + s)))
def r2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, a, e, p => p
  | n + 1, x, i, a, e, p =>
    if a < i then p else r2 n x (i + 1) a e (r1 (len' x) x (rd x i) 1 e a p (bpush bnew (0 - 2 * i)))
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  let a := rd x 0;
  let e := len x - 1 - a;
  if len x < a + 1 then [] else g 8 x (bget (r2 (len' x) x 1 a e (i0 (len' x) 0 e bnew)) e) []
-- case (hex): 00
-- case (hex): 00 41 43 47
-- case (hex): 03 41 43 47
-- case (hex): 04 41 43 47 54 54 47 43 41
-- case (hex): 0a 41 41 41 41 43 43 43 43 47 47 54 54 54 54 47 47 47 41 41 41

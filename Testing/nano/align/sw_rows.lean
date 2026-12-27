-- sw_rows: Smith-Waterman (one Buf per DP row: fails near 64 rows, see sw.lean) local alignment score, match +2, mismatch -1, gap -2, cells clamped at 0. Every cell is >= 0,
-- but the candidates (p - 2, ...) can be negative, so the max still needs the signed compare of nw.lean.
-- The best cell is carried through the loops as a third value next to the row (pair result).
-- Input as in ed.lean. Output: the best score, 8 bytes little-endian.
-- example: "TGTTACGG" vs "GGTTGACTA" -> 8 (checked with ref.py)
-- input  (hex): 08 54 47 54 54 41 43 47 47 47 47 54 54 47 41 43 54 41
-- expect (hex): 08 00 00 00 00 00 00 00
def h : UInt64 := 9223372036854775808
def x2 (a b : UInt64) : UInt64 := if b + h < a + h then a else b
def x4 (a b c d : UInt64) : UInt64 := x2 (x2 a b) (x2 c d)
def i0 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, e, r => r
  | n + 1, j, e, r => if e < j then r else i0 n (j + 1) e (bpush r 0)
def r1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64 → Buf × UInt64
  | 0, x, c, j, e, o, p, q, t => (q, t)
  | n + 1, x, c, j, e, o, p, q, t =>
    if e < j then (q, t) else
    let s : UInt64 := if rd x (o + j) == c then 2 else 0 - 1;
    let v := x4 0 (bget p j - 2) (bget q (j - 1) - 2) (bget p (j - 1) + s);
    r1 n x c (j + 1) e o p (bpush q v) (if t < v then v else t)
def r2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → UInt64
  | 0, x, i, a, e, p, t => t
  | n + 1, x, i, a, e, p, t =>
    if a < i then t else
    let (q, u) := r1 (len' x) x (rd x i) 1 e a p (bpush bnew 0) t;
    r2 n x (i + 1) a e q u
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  let a := rd x 0;
  let e := len x - 1 - a;
  if len x < a + 1 then [] else g 8 x (r2 (len' x) x 1 a e (i0 (len' x) 0 e bnew) 0) []
-- case (hex): 00
-- case (hex): 00 41 43 47
-- case (hex): 03 41 43 47
-- case (hex): 04 41 43 47 54 54 47 43 41
-- case (hex): 0a 41 41 41 41 43 43 43 43 47 47 54 54 54 54 47 47 47 41 41 41

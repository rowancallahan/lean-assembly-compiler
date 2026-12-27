-- sw: Smith-Waterman local alignment score, match +2, mismatch -1, gap -2, cells clamped at 0; ONE Buf holds two DP
-- rows (row i at offset (i &&& 1) * (e + 1)), updated in place with bset. i0 runs twice: its fuel len' x is < 2 (e + 1). (sw_rows.lean allocates a Buf per row and
-- runs out of work memory near 64 rows: each bnew reserves a fixed block that is never freed.)
-- Signed max: x2 compares a + 2^63, b + 2^63 (flips the top bit); Gen (A2') emits one `blt` for this idiom.
-- Input as in ed.lean. Output: the best score, 8 bytes little-endian.
-- example: "TGTTACGG" vs "GGTTGACTA" -> 8 (checked with ref.py)
-- input  (hex): 08 54 47 54 54 41 43 47 47 47 47 54 54 47 41 43 54 41
-- expect (hex): 08 00 00 00 00 00 00 00
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def x4 (a b c d : UInt64) : UInt64 := x2 (x2 a b) (x2 c d)
def i0 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, e, r => r
  | n + 1, j, e, r => if e < j then r else i0 n (j + 1) e (bpush r 0)
def r1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, x, c, j, e, o, u, w, b, t => (b, t)
  | n + 1, x, c, j, e, o, u, w, b, t =>
    if e < j then (b, t) else
    let s : UInt64 := if rd x (o + j) == c then 2 else 0 - 1;
    let v := x4 0 (bget b (u + j) - 2) (bget b (w + j - 1) - 2) (bget b (u + j - 1) + s);
    r1 n x c (j + 1) e o u w (bset b (w + j) v) (if t < v then v else t)
def r2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → UInt64
  | 0, x, i, a, e, b, t => t
  | n + 1, x, i, a, e, b, t =>
    if a < i then t else
    let (q, u) := r1 (len' x) x (rd x i) 1 e a (((i - 1) &&& 1) * (e + 1)) ((i &&& 1) * (e + 1)) b t;
    r2 n x (i + 1) a e q u
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  let a := rd x 0;
  let e := len x - 1 - a;
  if len x < a + 1 then [] else g 8 x (r2 (len' x) x 1 a e (i0 (len' x) 0 e (i0 (len' x) 0 e bnew)) 0) []
-- case (hex): 00
-- case (hex): 00 41 43 47
-- case (hex): 03 41 43 47
-- case (hex): 04 41 43 47 54 54 47 43 41
-- case (hex): 0a 41 41 41 41 43 43 43 43 47 47 54 54 54 54 47 47 47 41 41 41

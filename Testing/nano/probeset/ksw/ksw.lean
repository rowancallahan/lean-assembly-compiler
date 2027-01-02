-- ksw: port of lean-align `MapSpec.bandEnd` (Aligner/kernels/mapper_band/MapperBandKernel.lean:190), the banded affine
-- (Gotoh, 3 states) score-only kernel, at the default scoring sc = (match 0, mismatch -4, gapOpen -6, gapExtend -2),
-- threshold T = -12, band B = 3 (`bandOf_default`), window end e = |b|. See Testing/notes/KSW_PORT.md.
-- ONE Buf of 21 words = the three rows N (0..6), X (7..13), Y (14..20), updated in place as in bandRow. Int = two's
-- complement UInt64; signed compares by the 2^63 bias.
-- Input as in ed.lean: byte 0 = la, then a = read (la bytes), then b = genome segment (the rest).
-- Output: none -> one word 0; some A -> word 1 then A[0..6]; words are 8 bytes little-endian (two's complement).
-- example: "ACGT" vs "ACGT" -> some #[-12, -10, -8, 0, -8, -10, -12]  (= lean-align's bandEnd; entry k = window length 4 + k - 3)
-- input  (hex): 04 41 43 47 54 41 43 47 54
-- expect (hex): 01 00 00 00 00 00 00 00 f4 ff ff ff ff ff ff ff f6 ff ff ff ff ff ff ff f8 ff ff ff ff ff ff ff 00 00 00 00 00 00 00 00 f8 ff ff ff ff ff ff ff f6 ff ff ff ff ff ff ff f4 ff ff ff ff ff ff ff
-- (in a subfolder so that ../run.sh, whose ref.py has no ksw entry, does not pick it up; run ./ksw_run.sh)
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def sl (a t : UInt64) : UInt64 := if a + 9223372036854775808 < t + 9223372036854775808 then 1 else 0
def i0 : Nat → Buf → Buf
  | 0, r => r
  | f + 1, r => i0 f (bpush r (0 - 13))
def rw : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, x, n, e, i, k, b, a => (b, a)
  | f + 1, x, n, e, i, k, b, a =>
    if 6 < k then (b, a) else
    if e + i + 3 < n + k then rw f x n e i (k + 1) b a else
    if n + k < i + 3 then rw f x n e i (k + 1) b a else
    let p := e + i + 3 - n - k;
    let xx := if k == 0 then 0 - 13 else bget b (6 + k);
    let yy := if k + 1 < 7 then bget b (15 + k) else 0 - 13;
    let d := (if rd x (1 + i) == rd x (1 + n + p) then 0 else 0 - 4) + bget b k;
    let v := if i == n then (if p == e then 0 else xx - 8) else if p == e then yy - 8 else x2 (x2 d (xx - 8)) (yy - 8);
    let w := if i == n then (if p == e then 0 else xx - 2) else if p == e then yy - 8 else x2 (x2 d (xx - 2)) (yy - 8);
    let y := if i == n then (if p == e then 0 else xx - 8) else if p == e then yy - 2 else x2 (x2 d (xx - 8)) (yy - 2);
    let c := if sl v (0 - 12) == 0 then 1 else if sl w (0 - 6) == 0 then 1 else if sl y (0 - 6) == 0 then 1 else a;
    rw f x n e i (k + 1) (bset (bset (bset b k v) (7 + k) w) (14 + k) y) c
def rs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf × UInt64
  | 0, x, n, e, i, b => (b, 0)
  | f + 1, x, n, e, i, b =>
    let (q, a) := rw 8 x n e i 0 b 0;
    if a == 0 then (q, 0) else if i == 0 then (q, 1) else rs f x n e (i - 1) q
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | f + 1, x, v, o => g f x (v >>> 8) (put o v)
def o7 : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, x, b, k, o => o
  | f + 1, x, b, k, o => if 6 < k then o else o7 f x b (k + 1) (g 8 x (bget b k) o)
def m (x : List UInt8) : List UInt8 :=
  let n := rd x 0;
  let e := len x - 1 - n;
  if len x < n + 1 then [] else
  let (q, a) := rs (len' x) x n e n (i0 21 bnew);
  if a == 0 then g 8 x 0 [] else o7 8 x q 0 (g 8 x 1 [])

-- calc: the math library's differential-test driver (prepend Nano/Lib/Math.lean; math_diff.py does).
-- input: op (1 byte), then a, b, c (8 bytes each, little-endian; missing bytes read as 0).
-- output: the result as 8 bytes, little-endian.  ops: 1 umin, 2 umax, 3 uabsdiff, 4 upow a b, 5 ugcd, 6 usqrt a,
-- 7 umulmod a b c, 8 upowmod a b c, 9 upopcount a, 10 uclz a, 11 ulog2 a; any other op: 0.
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def q1 (k a b c : UInt64) : UInt64 :=
  if k == 1 then umin a b else if k == 2 then umax a b else if k == 3 then uabsdiff a b else
  if k == 4 then upow a b else if k == 5 then ugcd a b else if k == 6 then usqrt a else
  if k == 7 then umulmod a b c else if k == 8 then upowmod a b c else if k == 9 then upopcount a else
  if k == 10 then uclz a else if k == 11 then ulog2 a else 0
def m (x : List UInt8) : List UInt8 := w8 8 x (q1 (rd x 0) (r8 8 x 8 0) (r8 8 x 16 0) (r8 8 x 24 0)) []

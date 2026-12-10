-- isqrt: Nat.sqrt of a 64-bit number (8 bytes little-endian), as 8 bytes. Uses Nano/Lib/Math.lean.
-- example: sqrt(2^64 - 1) = 2^32 - 1
-- input  (hex): ff ff ff ff ff ff ff ff
-- expect (hex): ff ff ff ff 00 00 00 00
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def m (x : List UInt8) : List UInt8 := w8 8 x (usqrt (r8 8 x 7 0)) []

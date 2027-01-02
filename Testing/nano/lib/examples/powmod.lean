-- powmod: a ^ e % m for 64-bit a, e, m (8 bytes each, little-endian), as 8 bytes; no overflow. Uses Nano/Lib/Math.lean.
-- example: 2 ^ (2^61 - 2) % (2^61 - 1) = 1 (Fermat, 2^61 - 1 is prime)
-- input  (hex): 02 00 00 00 00 00 00 00 fe ff ff ff ff ff ff 1f ff ff ff ff ff ff ff 1f
-- expect (hex): 01 00 00 00 00 00 00 00
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def m (x : List UInt8) : List UInt8 := w8 8 x (upowmod (r8 8 x 7 0) (r8 8 x 15 0) (r8 8 x 23 0)) []

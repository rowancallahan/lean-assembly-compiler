-- gcd: Nat.gcd of two 64-bit numbers (8 bytes each, little-endian), as 8 bytes little-endian. Uses Nano/Lib/Math.lean.
-- example: gcd(2^40 * 3 * 7, 2^35 * 3 * 5) = 2^35 * 3 = 0x18_0000_0000
-- input  (hex): 00 00 00 00 00 15 00 00 00 00 00 00 78 00 00 00
-- expect (hex): 00 00 00 00 18 00 00 00
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def m (x : List UInt8) : List UInt8 := w8 8 x (ugcd (r8 8 x 7 0) (r8 8 x 15 0)) []

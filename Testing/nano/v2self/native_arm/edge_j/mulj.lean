-- mulj: a * b mod 2^64 as 8 bytes, lowest first; a = input bytes 0..7, b = bytes 8..15 (big-endian, 0 past the end).
-- Input of divrem_j.py, which patches the one `mul` word to divu / remu.
def r : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r n x (i + 1) ((a <<< 8) + rd x i)
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := g 8 x (r 8 x 0 0 * r 8 x 8 0) []

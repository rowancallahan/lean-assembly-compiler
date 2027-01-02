-- bits: popcount, count of leading zeros and log2 of a 64-bit number (8 bytes little-endian), one byte each.
-- Uses Nano/Lib/Math.lean.  example: 0x0000_0100_0000_00f0 -> popcount 5, clz 23, log2 40
-- input  (hex): f0 00 00 00 00 01 00 00
-- expect (hex): 05 17 28
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def m (x : List UInt8) : List UInt8 :=
  let v := r8 8 x 7 0;
  put (put (put [] (upopcount v)) (uclz v)) (ulog2 v)

-- fibrec: F(k) mod 2^64 by NON-TAIL recursion (G5), k = the first input byte (0 on empty input), capped at 25, as 8 bytes, lowest byte first.
-- r recurses twice per step; its fuel 30 exceeds k, so the zero arm is never reached.  g writes the 8 bytes of v.
-- example: 0a (k = 10) -> 37 00 00 00 00 00 00 00   (F(10) = 55 = 0x37)
-- input  (hex): 0a
-- expect (hex): 37 00 00 00 00 00 00 00
def r : Nat → UInt64 → UInt64
  | 0, a => 0
  | n + 1, a => if a < 2 then a else r n (a - 1) + r n (a - 2)
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := let k := rd x 0; g 8 x (r 30 (if k < 25 then k else 25)) []

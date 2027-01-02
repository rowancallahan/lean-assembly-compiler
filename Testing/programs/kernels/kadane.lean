-- kadane: Maximum subarray sum (Kadane) of signed bytes; 8 bytes LE two's complement, empty input gives no output.
-- wanted: #8 Int (sign extension and the 2^63-bias signed `max` by hand); #12 Int8
-- case (hex):  -> 
-- case (hex): 05 -> 05 00 00 00 00 00 00 00
-- case (hex): fb -> fb ff ff ff ff ff ff ff
-- case (hex): fe 01 fd 04 ff 02 01 fb 04 -> 06 00 00 00 00 00 00 00
-- case (hex): 80 80 ff 81 -> ff ff ff ff ff ff ff ff
-- case (hex): 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f 7f -> d4 94 00 00 00 00 00 00
-- case (hex): 01 02 f6 03 04 -> 07 00 00 00 00 00 00 00
def sx (b : UInt64) : UInt64 := if b < 128 then b else b - 256
def smax (a b : UInt64) : UInt64 := if a + 0x8000000000000000 < b + 0x8000000000000000 then b else a
def kd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, c, b => b
  | n + 1, x, i, c, b =>
    if i < len x then
      let t := smax (sx (rd x i)) (c + sx (rd x i));
      kd n x (i + 1) t (smax b t)
    else b
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  if len x == 0 then [] else w8 8 x (kd (len' x) x 1 (sx (rd x 0)) (sx (rd x 0))) []

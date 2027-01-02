-- hamming: Hamming distance in bits between the two halves of the input (an odd last byte is ignored); 8 bytes LE.
-- lib: math
-- wanted: none
-- case (hex):  -> 00 00 00 00 00 00 00 00
-- case (hex): 61 62 -> 02 00 00 00 00 00 00 00
-- case (hex): 6b 61 72 6f 6c 69 6e 6b 61 74 68 72 69 6e -> 09 00 00 00 00 00 00 00
-- case (hex): 00 ff ff 00 -> 10 00 00 00 00 00 00 00
-- case (hex): ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 -> 40 01 00 00 00 00 00 00
-- case (hex): 61 62 63 -> 02 00 00 00 00 00 00 00
def hm : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, h, a => a
  | n + 1, x, i, h, a => if i < h then hm n x (i + 1) h (a + upopcount (rd x i ^^^ rd x (i + h))) else a
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (hm (len' x) x 0 (len x / 2) 0) []

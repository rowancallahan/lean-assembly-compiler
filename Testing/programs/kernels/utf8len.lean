-- utf8len: Number of UTF-8 code points (bytes that are not 10xxxxxx continuation bytes), 8 bytes LE.
-- wanted: #3 `!=`
-- case (hex):  -> 00 00 00 00 00 00 00 00
-- case (hex): 61 62 63 -> 03 00 00 00 00 00 00 00
-- case (hex): 68 c3 a9 6c 6c 6f 20 77 c3 b6 72 6c 64 -> 0b 00 00 00 00 00 00 00
-- case (hex): e6 97 a5 e6 9c ac e8 aa 9e -> 03 00 00 00 00 00 00 00
-- case (hex): f0 9f 98 80 20 6f 6b -> 04 00 00 00 00 00 00 00
-- case (hex): 80 bf c0 -> 01 00 00 00 00 00 00 00
def cp : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if (rd x i &&& 0xC0) == 0x80 then cp n x (i + 1) a else cp n x (i + 1) (a + 1)
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (cp (len' x) x 0 0) []

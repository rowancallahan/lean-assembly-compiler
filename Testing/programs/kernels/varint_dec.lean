-- varint_dec: LEB128 varint decoding: each varint becomes 8 bytes LE (an unfinished last varint is dropped).
-- wanted: #20 variable shift (`acc ||| (b &&& 127) <<< sh`: a multiplier `s = 128^k` is carried instead of the shift count)
-- case (hex):  -> 
-- case (hex): 00 -> 00 00 00 00 00 00 00 00
-- case (hex): 7f 80 01 -> 7f 00 00 00 00 00 00 00 80 00 00 00 00 00 00 00
-- case (hex): e5 8e 26 -> 65 87 09 00 00 00 00 00
-- case (hex): ff ff ff ff ff ff ff ff ff 01 -> ff ff ff ff ff ff ff ff
-- case (hex): 01 80 -> 01 00 00 00 00 00 00 00
-- case (hex): ac 02 96 01 -> 2c 01 00 00 00 00 00 00 96 00 00 00 00 00 00 00
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def vd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, a, s, o => o
  | n + 1, x, i, a, s, o =>
    if rd x i < 128 then vd n x (i + 1) 0 1 (w8 8 x (a + rd x i * s) o)
    else vd n x (i + 1) (a + (rd x i - 128) * s) (s * 128) o
def m (x : List UInt8) : List UInt8 := vd (len' x) x 0 0 1 []

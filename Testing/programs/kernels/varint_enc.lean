-- varint_enc: LEB128 varint encoding of each complete 8-byte LE word of the input.
-- wanted: #3 `<=`
-- case (hex):  -> 
-- case (hex): 00 00 00 00 00 00 00 00 -> 00
-- case (hex): 7f 00 00 00 00 00 00 00 80 00 00 00 00 00 00 00 -> 7f 80 01
-- case (hex): 65 87 09 00 00 00 00 00 -> e5 8e 26
-- case (hex): ff ff ff ff ff ff ff ff -> ff ff ff ff ff ff ff ff ff 01
-- case (hex): 2c 01 00 00 00 00 00 00 01 02 -> ac 02
-- case (hex): 01 00 00 00 00 00 00 00 00 00 00 00 00 00 00 80 00 00 00 00 08 00 00 00 -> 01 80 80 80 80 80 80 80 80 80 01 80 80 80 80 80 01
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def ve : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => if v < 128 then put o v else ve n x (v >>> 7) (put o ((v &&& 127) ||| 128))
def all : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if i + 8 < len x + 1 then all n x (i + 8) (ve 10 x (r8 8 x (i + 7) 0) o) else o
def m (x : List UInt8) : List UInt8 := all (len' x) x 0 []

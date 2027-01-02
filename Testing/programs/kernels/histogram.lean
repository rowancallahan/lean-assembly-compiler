-- histogram: Byte histogram in a 256-word Buf: (byte, count mod 256) for every byte that occurs, ascending.
-- wanted: #7 `Array.mkArray 256 0` (a fill loop)
-- case (hex):  -> 
-- case (hex): 68 65 6c 6c 6f 20 77 6f 72 6c 64 -> 20 01 64 01 65 01 68 01 6c 03 6f 02 72 01 77 01
-- case (hex): 00 ff 00 -> 00 02 ff 01
-- case (hex): 6d 69 73 73 69 73 73 69 70 70 69 -> 69 04 6d 01 70 02 73 04
-- case (hex): 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 61 -> 61 2c
def zeros : Nat → Buf → Buf
  | 0, b => b
  | n + 1, b => zeros n (bpush b 0)
def cnt : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b => cnt n x (i + 1) (bset b (rd x i) (bget b (rd x i) + 1))
def outp : Nat → List UInt8 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, v, b, o => o
  | n + 1, x, v, b, o => if bget b v == 0 then outp n x (v + 1) b o else outp n x (v + 1) b (put (put o v) (bget b v))
def m (x : List UInt8) : List UInt8 := outp 256 x 0 (cnt (len' x) x 0 (zeros 256 bnew)) []

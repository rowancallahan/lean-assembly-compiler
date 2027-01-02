def f : Nat → UInt64 → Buf → Buf
  | 0, a, s => s
  | n + 1, a, s => let t := bnew; f n a (bset t 0 a)
def g (a : UInt64) (b : UInt64) : UInt64 := bget (f 3 a bnew) 0
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

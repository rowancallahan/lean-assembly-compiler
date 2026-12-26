def f : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => f n (a + 1)
def g : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => g n (f 3 a)
def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)
def m (x : List UInt8) : List UInt8 := w (g (len' x) 0)

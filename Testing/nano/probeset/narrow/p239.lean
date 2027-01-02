def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 :=
  match n with
  | 0 => a
  | k + 1 => f k x (i + 1) (a + rd x i)
def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)
def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)

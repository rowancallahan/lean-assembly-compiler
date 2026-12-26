def f (x : List UInt8) (i a : UInt64) (n : Nat) : UInt64 :=
  match n with
  | 0 => a
  | n + 1 => f x (i + 1) (a + rd x i) n
def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)
def m (x : List UInt8) : List UInt8 := w (f x 0 0 (len' x))

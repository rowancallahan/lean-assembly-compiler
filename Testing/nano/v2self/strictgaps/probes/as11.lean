def g (a : UInt64) (b : UInt64) : UInt64 :=
  let z : UInt64 := a + 1
  let y : UInt64 := 2
  z * y + b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

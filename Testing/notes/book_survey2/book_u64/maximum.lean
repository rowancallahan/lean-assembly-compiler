def maximum (n : UInt64) (k : UInt64) : UInt64 :=
  if n < k then
    k
  else n
def m (x : List UInt8) : List UInt8 := put [] (maximum (rd x 0) (rd x 1))

def z (a : UInt64) : UInt64 :=
  let t := a + 1;
  let u := t * 2;
  u
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))

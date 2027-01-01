def m (x : List UInt8) : List UInt8 :=
  let v : UInt64 := rd x 0;
  put [] v

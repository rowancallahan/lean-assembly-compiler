def g (a b c : UInt64) : UInt64 := let _ := a; match b with
  | 3 => a
  | _ => c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))

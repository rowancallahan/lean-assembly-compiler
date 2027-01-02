def g (a : UInt64) (b : UInt64) : UInt64 := match a with
  | 0 => let z : UInt64 := 5; z + b
  | _ => let z : UInt64 := b; z
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

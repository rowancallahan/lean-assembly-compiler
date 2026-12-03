def z (a : UInt64) : UInt64 :=
  match a with
  | 0 => 1
  | _ => 2
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))

def calcv (a b : UInt64) : Option UInt64 := some (((b <<< 2) - (b - b)))
def m (x : List UInt8) : List UInt8 :=
  match calcv (rd x 0) (rd x 1) with
  | none => put [] 27
  | some v => put [] v

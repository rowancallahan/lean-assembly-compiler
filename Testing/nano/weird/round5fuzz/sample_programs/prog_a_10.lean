def calcv (a b : UInt64) : Option UInt64 := if (a - a) != (a + 11) then none else some ((b + (11 &&& 5)))
def m (x : List UInt8) : List UInt8 :=
  match calcv (rd x 0) (rd x 1) with
  | none => put [] 214
  | some v => put [] v

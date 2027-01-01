def calcv (a b : UInt64) : Option UInt64 := if a != (b <<< 4) then none else some (((b &&& 9) ||| (4 &&& b)))
def m (x : List UInt8) : List UInt8 :=
  match calcv (rd x 0) (rd x 1) with
  | none => put [] 36
  | some v => put [] v

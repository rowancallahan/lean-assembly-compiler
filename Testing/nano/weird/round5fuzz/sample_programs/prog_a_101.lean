def calcv (a b : UInt64) : Option UInt64 := if b < (0 % 0) then none else some ((9 + (7 ||| 7)))
def m (x : List UInt8) : List UInt8 :=
  match calcv (rd x 0) (rd x 1) with
  | none => put [] 135
  | some v => put [] v

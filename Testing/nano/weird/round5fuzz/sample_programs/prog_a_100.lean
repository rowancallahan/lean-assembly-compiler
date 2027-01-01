def calcv (a b : UInt64) : Option UInt64 := if (0 * a) != (a + 7) then none else some (((4 &&& b) >>> 3))
def m (x : List UInt8) : List UInt8 :=
  match calcv (rd x 0) (rd x 1) with
  | none => put [] 183
  | some v => put [] v

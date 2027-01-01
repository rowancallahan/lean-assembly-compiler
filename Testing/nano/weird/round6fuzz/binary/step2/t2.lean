def buildList : Nat → List UInt8 → List UInt8
  | 0, o => o
  | n + 1, o => buildList n (put o 7)
def m (x : List UInt8) : List UInt8 := buildList 5 []

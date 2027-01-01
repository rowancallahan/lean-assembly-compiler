def buildList : Nat → List UInt8 → UInt64 → List UInt8
  | 0, o, v => o
  | n + 1, o, v => buildList n (put o v) v
def m (x : List UInt8) : List UInt8 := buildList 5 [] 7

def buildList : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => buildList n x (put o v) v
def m (x : List UInt8) : List UInt8 :=
  let lst : List UInt8 := buildList 50 [] [] 7;
  lst

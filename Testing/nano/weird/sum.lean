def sum : List UInt8 → UInt64
  | [] => 0
  | b :: t => b.toUInt64 + sum t
def m (x : List UInt8) : List UInt8 := put [] (sum x)

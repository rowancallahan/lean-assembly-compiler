def f : Nat → UInt64 → UInt64
  | 0 , a => a
  | n + 1 , a => f n ( a + 1 )
def not : Nat → UInt64 → UInt64
  | 0 , a => a
  | n + 1 , a => not n ( a + 2 )
def m (x : List UInt8) : List UInt8 := put [] (f 3 (rd x 0))

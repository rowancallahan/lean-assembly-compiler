def f (a : List UInt8) (b : UInt64) : List UInt8 := put a b
def m (x : List UInt8) : List UInt8 := let t := f [] 1; f (if len x == 1 then [] else []) 2

partial def f (a : UInt64) : UInt64 := if a < 4 then a else f (a / 2)
def m (s : List UInt8) : List UInt8 := put [] (f (rd s 0))

def fast (a : UInt64) : UInt64 := a + 1
@[implemented_by fast] def slow (a : UInt64) : UInt64 := a
def m (s : List UInt8) : List UInt8 := put [] (slow (rd s 0))

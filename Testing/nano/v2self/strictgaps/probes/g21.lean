def instr (a : UInt64) : UInt64 := a + 1
def m (x : List UInt8) : List UInt8 := put [ ] (instr (rd x 0))

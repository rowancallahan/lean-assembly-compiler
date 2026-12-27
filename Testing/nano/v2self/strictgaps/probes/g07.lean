namespace A1
def flip (a : UInt64) : UInt64 := a + 1
def m (x : List UInt8) : List UInt8 := put [] (flip (rd x 0))
end A1

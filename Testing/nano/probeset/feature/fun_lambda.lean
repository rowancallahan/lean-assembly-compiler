def z (a : UInt64) : UInt64 := (fun x => x + 1) a
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))

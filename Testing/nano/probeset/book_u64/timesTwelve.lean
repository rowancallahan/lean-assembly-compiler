def timesTwelve (x : UInt64) : UInt64 := 12 * x
def m (x : List UInt8) : List UInt8 := put [] (timesTwelve (rd x 0))

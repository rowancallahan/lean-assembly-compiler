def w (s : UInt64 × List UInt8) : List UInt8 := let (v, o) := s; put o v
def m (x : List UInt8) : List UInt8 := w (65, [])

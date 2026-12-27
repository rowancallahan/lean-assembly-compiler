def m (s : List UInt8) : List UInt8 := put [] ((Int.ofNat s.length - 5).toNat.toUInt64)

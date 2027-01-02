def m (s : List UInt8) : List UInt8 := put [] ((rd s 0).toNat + 18446744073709551616).toUInt64

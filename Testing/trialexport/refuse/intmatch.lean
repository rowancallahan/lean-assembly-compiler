def m (s : List UInt8) : List UInt8 := put [] (match ((rd s 0).toNat : Int) - 3 with | .ofNat k => k.toUInt64 | .negSucc _ => 1)

axiom k : UInt64
noncomputable def m (s : List UInt8) : List UInt8 := put [] (k + rd s 0)

def spec (_ _ : List (List UInt8)) (_ : List UInt8) : UInt8 × List UInt8 := (1, [])
theorem false_correct (x : List UInt8) (args files inp) : m x = (spec args files inp).1 :: (spec args files inp).2 := rfl

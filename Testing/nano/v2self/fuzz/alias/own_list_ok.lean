-- the accepted twin of own_list_bad
def m (x : List UInt8) : List UInt8 := let o := put [] 1; let p := put o 2; put p 3

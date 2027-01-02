-- the accepted twin of own_set_bad
def g (b : Buf) : Buf := bset b (bget b 0) 3
def m (x : List UInt8) : List UInt8 := put [] (bget (g (bpush bnew 0)) 0)

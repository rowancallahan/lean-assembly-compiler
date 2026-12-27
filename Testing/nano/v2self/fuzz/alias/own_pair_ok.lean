-- the accepted twin of own_pair_bad
def f (b : Buf) : Buf := let (c, d) := (b, bget b 0); bpush c d
def m (x : List UInt8) : List UInt8 := put [] (bget (f (bpush bnew 7)) 1)

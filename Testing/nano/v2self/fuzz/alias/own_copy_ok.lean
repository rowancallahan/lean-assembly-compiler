-- the accepted twin of own_copy_bad
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def m (x : List UInt8) : List UInt8 := let b := bpush bnew 7; let c := b; put [] (bget (f c bnew) 1)

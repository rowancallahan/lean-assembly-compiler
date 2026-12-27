-- the accepted twin of own_call_bad
def f (z : Buf) : Buf := bpush z 5
def g (b : Buf) : UInt64 := bsize b + bsize (f b)
def m (x : List UInt8) : List UInt8 := put [] (g (bpush bnew 7))

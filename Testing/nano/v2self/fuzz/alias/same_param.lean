-- same_param: a buffer parameter passed twice; the ownership stage o41 must reject it.
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def g (b : Buf) : Buf := f b b
def m (x : List UInt8) : List UInt8 := put [] (bget (g bnew) 1)

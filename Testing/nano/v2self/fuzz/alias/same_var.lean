-- same_var: ONE buffer variable passed to two buffer parameters; the ownership stage o41 must reject it.
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def m (x : List UInt8) : List UInt8 := let b := bpush bnew 3; put [] (bget (f b b) 1)

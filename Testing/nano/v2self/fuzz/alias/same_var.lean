-- same_var: ONE buffer variable passed to two buffer parameters; the ownership stage o41 must reject it.
-- `bpush bnew 3`, not `bnew`: the number rule refuses `let b := bnew` where `b` is only an argument (NumSpec nilN), and the test passed without o41.
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def m (x : List UInt8) : List UInt8 := let b := bpush bnew 3; put [] (bget (f b b) 1)

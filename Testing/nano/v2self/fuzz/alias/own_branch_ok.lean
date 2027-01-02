-- the accepted twin of own_branch_bad
def f (a : UInt64) (b : Buf) : UInt64 := let c := (if a == 0 then bpush b 1 else bpush b 2); bsize c + bsize c
def m (x : List UInt8) : List UInt8 := put [] (f (rd x 0) (bpush bnew 7))

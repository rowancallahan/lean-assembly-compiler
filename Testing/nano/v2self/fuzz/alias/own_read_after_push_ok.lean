-- the accepted twin of own_read_after_push_bad
def m (x : List UInt8) : List UInt8 := let b := bpush bnew 7; let c := bpush b 1; put [] (bget c 0 + bget c 1)

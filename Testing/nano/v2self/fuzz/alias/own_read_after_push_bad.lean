-- a buffer is read after a push took it: refused by the ownership stage o41 only (stage/stages.txt); own_read_after_push_ok is the same without the second use
def m (x : List UInt8) : List UInt8 := let b := bpush bnew 7; let c := bpush b 1; put [] (bget b 0 + bget c 0)

-- an argument of `bset b` takes `b`: refused by the ownership stage o41 only (stage/stages.txt); own_set_ok is the same without the second use
def g (b : Buf) : Buf := bset b (bget (bpush b 1) 0) 3
def m (x : List UInt8) : List UInt8 := put [] (bget (g (bpush bnew 0)) 0)

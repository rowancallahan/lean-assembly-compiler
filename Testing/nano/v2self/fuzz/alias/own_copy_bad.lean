-- a buffer and its copy `let c := b`: refused by the ownership stage o41 only (stage/stages.txt); own_copy_ok is the same without the second use
def f (z o : Buf) : Buf := bpush (bpush o 5) (bget z 0)
def m (x : List UInt8) : List UInt8 := let b := bpush bnew 7; let c := b; put [] (bget (f b c) 1)

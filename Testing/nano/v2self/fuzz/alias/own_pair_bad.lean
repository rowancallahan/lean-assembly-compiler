-- a pair holds one buffer twice: refused by the ownership stage o41 only (stage/stages.txt); own_pair_ok is the same without the second use
def f (b : Buf) : Buf := let (c, d) := (b, b); bpush c (bget d 0)
def m (x : List UInt8) : List UInt8 := put [] (bget (f (bpush bnew 7)) 1)

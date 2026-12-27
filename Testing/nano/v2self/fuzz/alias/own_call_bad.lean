-- a call takes a buffer that is read after it: refused by the ownership stage o41 only (stage/stages.txt); own_call_ok is the same without the second use
def f (z : Buf) : Buf := bpush z 5
def g (b : Buf) : UInt64 := bsize (f b) + bsize b
def m (x : List UInt8) : List UInt8 := put [] (g (bpush bnew 7))

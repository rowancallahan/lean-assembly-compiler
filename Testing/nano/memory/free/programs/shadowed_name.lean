def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def g (a c : UInt64) : UInt64 := let b := mk a; let b := bpush (mk c) (bget b 0); let b := bpush b (bsize b); sm b 3
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def g (a c : UInt64) : UInt64 := let b := mk a; if (if c < 9 then bget b 0 else 4) < bsize b then sm b 1 else 6
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

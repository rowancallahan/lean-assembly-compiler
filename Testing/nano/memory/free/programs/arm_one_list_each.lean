def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def g (a c : UInt64) : UInt64 := let b := mk a; let d := mk c; if c < 9 then bget (bpush b 3) 2 else bget (bpush d 4) 2
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

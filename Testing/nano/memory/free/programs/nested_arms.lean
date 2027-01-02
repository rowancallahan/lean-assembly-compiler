def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def g (a c : UInt64) : UInt64 := let b := mk a; let d := mk 3; if c < 9 then (if a < 5 then bget (bpush b 1) 2 else sm d 0) else (if a < 5 then sm b 0 else bsize (bpush d 1))
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

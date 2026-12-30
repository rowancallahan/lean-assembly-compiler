def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def w (a b : Buf) (i : UInt64) : UInt64 := bget (bpush a i) 2 + bget b 0
def g (a c : UInt64) : UInt64 := let b := mk a; w b (mk c) (sm (mk 4) 0)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

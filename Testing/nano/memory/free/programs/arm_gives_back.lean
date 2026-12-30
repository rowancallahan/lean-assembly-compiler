def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def t (b : Buf) (c : UInt64) : Buf := if c < 9 then bpush b 7 else mk c
def g (a c : UInt64) : UInt64 := let b := t (mk a) c; bget b 0 + bsize b
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

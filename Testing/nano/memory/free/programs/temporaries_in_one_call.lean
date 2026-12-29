def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def two (a b : Buf) : UInt64 := bget a 0 * 3 + bget b 1
def g (a c : UInt64) : UInt64 := two (mk a) (mk c) + sm (mk 1) (sm (mk 2) 0)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

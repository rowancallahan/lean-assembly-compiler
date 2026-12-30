def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def sw (p q : Buf) : Buf × Buf := (q, p)
def g (a c : UInt64) : UInt64 := let (p, q) := sw (mk a) (mk c); bget p 0 * 2 + bget q 0
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def pr (a : UInt64) : Buf × Buf := (mk a, mk (a + 5))
def g (a c : UInt64) : UInt64 := let (p, q) := pr a; let (r, s) := pr c; bget (bpush p 9) 2 + bget s 0
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

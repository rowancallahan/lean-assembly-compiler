def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def g (a c : UInt64) : UInt64 := let s := sm (mk a) 0 + sm (mk c) 1; let p := mk 11; let q := mk 22; let r := bset (mk 33) 0 5; s + bget p 0 + bget q 0 * 2 + bget r 0 * 3 + bget p 1
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

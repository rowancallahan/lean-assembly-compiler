def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def i2 (b : Buf) (a : UInt64) : Buf := if a < 3 then b else bpush b a
def g (a c : UInt64) : UInt64 := let b := i2 (mk a) c; let d := i2 b a; sm d 1
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

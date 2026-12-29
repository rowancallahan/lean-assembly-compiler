def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def g (a c : UInt64) : UInt64 := let b := mk a; let d := (if c < 9 then bpush b 1 else b); bget d 0 + bsize d
def h (a c : UInt64) : UInt64 := let b := mk a; let d := (if c < 9 then mk 5 else b); bget d 0 + bsize d
def k (a c : UInt64) : UInt64 := let b := mk a; let d := (if c < 9 then b else mk 5); bget d 0 + bsize d
def m (x : List UInt8) : List UInt8 := put (put (put [] (g (rd x 0) (rd x 1))) (h (rd x 0) (rd x 1))) (k (rd x 0) (rd x 1))

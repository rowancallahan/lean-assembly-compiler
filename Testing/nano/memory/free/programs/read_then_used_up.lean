def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def f (w u : UInt64) (l : Buf) : UInt64 := w + u + bsize l + bget l 0
def g : Nat → UInt64 → UInt64
  | 0, a => a
  | k + 1, a => let b := mk a; g k (f (bsize b) (bget b 1) (bpush b 3))
def m (x : List UInt8) : List UInt8 := put [] (g (len' x) (rd x 0))

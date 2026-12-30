def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def l : Nat → Buf → Buf → UInt64 → UInt64
  | 0, k, b, s => s + bget b 0
  | n + 1, k, b, s => l n k (bpush (mk s) (bget k 0)) (s + sm k 1 + bget b 1)
def g (a c : UInt64) : UInt64 := let k := mk a; l 9 k (mk c) 0 + bget k 0
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

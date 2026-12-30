def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def l : Nat → Buf → UInt64 → UInt64
  | 0, b, s => s + bsize b
  | n + 1, b, s => l n (mk (bget b 1 + s)) (bget b 0 + s)
def g (a c : UInt64) : UInt64 := l 9 (mk a) c
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

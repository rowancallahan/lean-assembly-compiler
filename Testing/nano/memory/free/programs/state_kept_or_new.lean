def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def l : Nat → UInt64 → Buf → Buf → UInt64
  | 0, i, b, d => bget b 0 + bget d 0 * 3
  | n + 1, i, b, d => if i &&& 1 == 0 then l n (i + 1) (mk i) d else l n (i + 1) d b
def g (a c : UInt64) : UInt64 := l 9 a (mk a) (mk c)
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

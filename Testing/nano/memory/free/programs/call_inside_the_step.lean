def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def sm (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b
def r : Nat → Buf → Buf
  | 0, b => b
  | n + 1, b => let d := r n (bpush b 1); let e := mk (bget d 0); bpush d (bsize e)
def g (a c : UInt64) : UInt64 := sm (r 5 (mk a)) 3
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

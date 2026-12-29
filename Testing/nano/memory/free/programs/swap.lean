def g (a : UInt64) : Buf := bpush (bpush bnew a) (a + 3)
def h : Nat → UInt64 → UInt64
  | 0, a => a
  | k + 1, a =>
    let b := g a;
    let c := bset b 0 7;
    if a < 100 then h k (a + bget c 0) else h k (a - bget c 1 + bsize c)
def m (x : List UInt8) : List UInt8 := put [] (h (len' x) 0)

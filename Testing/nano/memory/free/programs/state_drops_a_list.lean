def f : Nat → UInt64 → Buf → Buf
  | 0, w, l => l
  | n + 1, w, l => f n 7 bnew
def m (x : List UInt8) : List UInt8 := put [] (bsize (f 3 (rd x 0) (bpush bnew 4)))

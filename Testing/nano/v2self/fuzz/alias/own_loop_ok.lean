-- the accepted twin of own_loop_bad
def h : Nat → Buf → Buf → Buf
  | 0, b, c => bpush b (bsize c)
  | n + 1, b, c => h n b c
def m (x : List UInt8) : List UInt8 := put [] (bsize (h 3 (bpush bnew 7) bnew))

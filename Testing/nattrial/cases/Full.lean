/- no overflow at all, but a buffer beyond the capacity: the stop is the same -105 -/
def fill : Nat → Buf → Buf
  | 0, b => b
  | n + 1, b => fill n (bpush b 1)
def m (x : List UInt8) : List UInt8 := put [] (bsize (fill ((rd x 0).toNat * 100000) bnew))

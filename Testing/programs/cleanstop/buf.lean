def grow : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, i, e, b => b
  | n + 1, i, e, b => if e == i then b else grow n (i + 1) e (bpush b i)
def m (x : List UInt8) : List UInt8 :=
  let e := rd x 0 ||| (rd x 1 <<< 8) ||| (rd x 2 <<< 16);
  let c := bsize (grow 4194304 0 e bnew);
  put (put (put [] c) (c >>> 8)) (c >>> 16)

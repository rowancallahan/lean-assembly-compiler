def cp : Nat → UInt64 → Buf → Buf → Buf
  | 0, i, b, o => o
  | n + 1, i, b, o => cp n (i + 1) b (bpush o (bget b i + 1))
def h : Nat → Buf → Buf
  | 0, b => b
  | k + 1, b => h k (cp 8 0 b bnew)
def m (x : List UInt8) : List UInt8 := put [] (bget (h (len' x) (bpush (bpush bnew 1) 2)) 1)

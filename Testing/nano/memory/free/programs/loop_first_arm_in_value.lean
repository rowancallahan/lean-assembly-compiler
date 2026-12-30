def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def go : Nat → Buf → UInt64 → Buf
  | 0, b, n => b
  | k + 1, b, n => let c := (if bget b 0 &&& 1 == 0 then mk n else bset b 0 n); go k c (n + 1)
def m (x : List UInt8) : List UInt8 := put [] (bget (go 100000 (mk (rd x 0)) 0) 0)

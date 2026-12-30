def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)
def two (b : Buf) (n : UInt64) : Buf × UInt64 := (bpush (mk n) (bget b 0), bsize b)
def go : Nat → Buf → Buf → UInt64 → Buf × Buf
  | 0, a, b, n => (a, b)
  | k + 1, a, b, n =>
    let (c, w) := (if n &&& 1 == 0 then (if n &&& 2 == 0 then (mk (bget a 0), bget b 1) else (bset b 0 n, n)) else (if n &&& 2 == 0 then two a n else (a, bsize b)));
    go k c (mk (w + n)) (n + 1)
def m (x : List UInt8) : List UInt8 :=
  let (a, b) := go 100000 (mk (rd x 0)) (mk (rd x 1)) 0;
  put (put [] (bget a 0)) (bget b 1)

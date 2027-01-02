def push5 (a : Buf) (i : UInt64) : Buf := bpush (bpush (bpush (bpush (bpush a i) (i + 1)) (i + 2)) (i + 3)) (i + 4)
def pass (a : Buf) (i : UInt64) : Buf := if i < 200 then push5 a i else bset a 0 (bget a 0 + i)
def lend (a : Buf) (b : Buf) : UInt64 := bget a (bsize a - 1) + bget b 0 * 3 + bsize a
def both (a b : Buf) (i : UInt64) : Buf × UInt64 := let v := lend a b; let c := push5 a v; (c, v + bget c (bsize c - 5))
def go : Nat → List UInt8 → UInt64 → Buf → Buf → UInt64 → Buf
  | 0, x, i, a, b, h => let v := lend b a; bpush (bpush a h) v
  | n + 1, x, i, a, b, h => if rd x i < 128 then (let (c, v) := both (pass a (rd x i)) b i; go n x (i + 1) c b (h + v)) else go n x (i + 1) b (bpush a (h ^^^ rd x i)) (h * 3 + 1)
def bytes : Nat → Buf → UInt64 → Bytes → Bytes
  | 0, a, i, o => o
  | n + 1, a, i, o => if i < bsize a then bytes n a (i + 1) (put (put (put o (bget a i)) (bget a i >>> 8)) (bget a i >>> 16)) else o
def m (x : List UInt8) : List UInt8 := bytes 9000 (go (len' x) x 0 (bpush bnew 3) (bpush bnew 4) 1) 0 []

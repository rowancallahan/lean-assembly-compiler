def fil : Nat → UInt64 → Buf → Buf
  | 0, i, b => b
  | n + 1, i, b => fil n (i + 1) (bpush b (i * 3))
def one (i k : UInt64) (x : List UInt8) : UInt64 := let b := if i % 3 == 0 then fil (len' x) i bnew else if i % 3 == 1 then fil 3 i bnew else fil 9 i bnew; bget b (bsize b - 1) + bget b 2 * k + bsize b
def go : Nat → UInt64 → List UInt8 → Buf → UInt64 → UInt64
  | 0, i, x, a, h => h + bsize a
  | n + 1, i, x, a, h => let v := one i (bget a 0) x; go n (i + 1) x (if i % 1000 == 0 then bpush a i else a) (h * 5 + v)
def m (x : List UInt8) : List UInt8 := let h := go 20000 0 x (bpush bnew 2) 1; put (put (put [] h) (h >>> 8)) (h >>> 16)

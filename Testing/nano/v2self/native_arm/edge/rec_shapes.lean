def br : Nat → List UInt8 → Buf → UInt64 → Buf
  | 0, x, b, a => b
  | n + 1, x, b, a => if a < len x then bpush (br n x b (a + 1)) (rd x a + a) else b
def pr : Nat → UInt64 → UInt64 × UInt64
  | 0, a => (a, 1)
  | n + 1, a => let (u, v) := pr n (a + 1); (v, u + v)
def tr : Nat → UInt64 → UInt64
  | 0, a => 3
  | n + 1, a => if a < 2 then 1 else tr n (a - 1) + tr n (a - 2)
def m (x : List UInt8) : List UInt8 := let b := br 200 x bnew 0; let (u, v) := pr (len' x) 0; put (put (put (put [] (bsize b)) (bget b 0)) (u * v)) (tr 6 (rd x 0 &&& 15))

def r3 (x : List UInt8) (i : UInt64) : UInt64 := rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16)
def fill : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, i, e, k, b => b
  | n + 1, i, e, k, b => if i == e then b else fill n (i + 1) e k (bpush b (i * k + 7))
def sum : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, b, i, h => h
  | n + 1, b, i, h => if i < bsize b then sum n b (i + 1) (h * 31 + bget b i) else h
def out8 (h : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] h) (h >>> 8)) (h >>> 16)) (h >>> 24)) (h >>> 32)) (h >>> 40)) (h >>> 48)) (h >>> 56)
def m (x : List UInt8) : List UInt8 := let b := fill 33554432 0 (r3 x 0 * 4 + rd x 3) 11400714819323198485 bnew; out8 (sum 33554432 b 0 (bsize b))

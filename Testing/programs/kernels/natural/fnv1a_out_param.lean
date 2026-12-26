-- fnv1a_out_param: fnv1a whose 8-byte writer takes the output list but not the input `x`.
-- of: fnv1a
-- wanted: #24 a `List UInt8` parameter other than the input (helper with `o` but without `x`)
def fnv : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, h => h
  | n + 1, x, i, h => fnv n x (i + 1) ((h ^^^ rd x i) * 0x100000001b3)
def w8 : Nat → UInt64 → List UInt8 → List UInt8
  | 0, v, o => o
  | n + 1, v, o => w8 n (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 (fnv (len' x) x 0 0xcbf29ce484222325) []

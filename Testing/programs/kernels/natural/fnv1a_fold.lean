-- fnv1a_fold: fnv1a as a fold over the input.
-- of: fnv1a
-- wanted: #17 `fun`, #6 `List.foldl`
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 :=
  w8 8 x (x.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325) []

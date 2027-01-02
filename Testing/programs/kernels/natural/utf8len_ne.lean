-- utf8len_ne: utf8len with `!=`.
-- of: utf8len
-- wanted: #3 `!=`
def cp : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => if (rd x i &&& 0xC0) != 0x80 then cp n x (i + 1) (a + 1) else cp n x (i + 1) a
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (cp (len' x) x 0 0) []

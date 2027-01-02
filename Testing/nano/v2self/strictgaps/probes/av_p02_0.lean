def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def sh1 (b c : UInt64) : UInt64 := b - c
def q1 (k a b c : UInt64) : UInt64 :=
  if k == 1 then a <<< b else if k == 2 then a >>> b else if k == 3 then a <<< (b + c) else
  if k == 4 then a >>> (b &&& c) else if k == 5 then a <<< b >>> c else if k == 6 then a >>> b * c else 0
def q2 (k a : UInt64) : UInt64 :=
  if k == 7 then a <<< 0 else if k == 8 then a <<< 63 else if k == 9 then a <<< 64 else if k == 10 then a <<< 65 else
  if k == 11 then a <<< 18446744073709551615 else if k == 12 then a >>> 0 else if k == 13 then a >>> 63 else
  if k == 14 then a >>> 64 else if k == 15 then a >>> 65 else if k == 16 then a >>> 18446744073709551615 else 0
def q3 (k a b c : UInt64) : UInt64 :=
  if k == 17 then a <<< (if b < c then b else c) else if k == 18 then a >>> sh1 b c else
  if k == 19 then (let k : UInt64 := 65; a <<< k) else if k == 20 then a >>> (b >>> c) else 0
def q0 (k a b c : UInt64) : UInt64 := if k < 7 then q1 k a b c else if k < 17 then q2 k a else q3 k a b c
def m (x : List UInt8) : List UInt8 := w8 8 x (q0 (rd x 0) (r8 8 x 8 0) (r8 8 x 16 0) (r8 8 x 24 0)) []

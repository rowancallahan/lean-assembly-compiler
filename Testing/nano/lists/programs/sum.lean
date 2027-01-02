/- the sum of the bytes, and of the bytes times what follows; the recursion is not in tail position -/
def s : List UInt8 → UInt64
  | [] => 0
  | b :: t => b.toUInt64 + s t

def w : List UInt8 → UInt64 → UInt64
  | [], a => a
  | b :: t, a => w t (a * 31 + b.toUInt64)

def out (n : UInt64) (o : Bytes) : List UInt8 := put (put (put o n) (n >>> 8)) (n >>> 16)

def m (x : List UInt8) : List UInt8 := out (w x 7) (out (s x) [])

/- a run of equal bytes becomes one byte; then the same list read once more, and a list that the program built -/
def go : List UInt8 → UInt64 → List UInt8 → List UInt8
  | [], _, o => o
  | b :: t, last, o => if b.toUInt64 == last then go t last o else go t b.toUInt64 (put o b.toUInt64)

def tot (x : Bytes) (a : UInt64) : UInt64 :=
  match x with
  | [] => a
  | b :: t => tot t (a + b.toUInt64)

def m (x : List UInt8) : List UInt8 :=
  let o := go x 256 [];
  let a := tot o 0;
  put (put o a) (a >>> 8)

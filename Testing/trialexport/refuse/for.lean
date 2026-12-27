def f (a : UInt64) : UInt64 := Id.run do
  let mut b := a
  for _ in [0:5] do b := b + 1
  return b
def m (s : List UInt8) : List UInt8 := put [] (f (rd s 0))

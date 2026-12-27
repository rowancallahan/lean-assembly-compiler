import Nano.Main.Prelude
def m (s : List UInt8) : List UInt8 := Id.run do
  let mut a : UInt64 := 0
  for b in s do a := a + b.toUInt64
  return put [] a

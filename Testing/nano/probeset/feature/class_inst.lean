class H (α : Type) where
  h : α → UInt64
def z (a : UInt64) : UInt64 := a
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))

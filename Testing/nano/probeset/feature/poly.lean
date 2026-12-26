def z {α : Type} (a : α) : α := a
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))

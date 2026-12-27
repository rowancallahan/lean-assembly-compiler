structure P where
  x : UInt64
  y : UInt64
def set (p : P) : P := { p with x := 7 }
def max (a b : UInt64) : UInt64 := if a < b then b else a
def get (p : P) : UInt64 := max p.x p.y
def m (x : List UInt8) : List UInt8 := put [] (get (set ⟨rd x 0, rd x 1⟩))

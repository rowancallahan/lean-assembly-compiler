structure Entry where
  g0 : UInt64
  g1 : UInt64
  g2 : UInt64
def mk (x : List UInt8) (i a b : UInt64) : Option Entry :=
  if (6 / b) < 0 then none else some ⟨rd x (i + 0), rd x (i + 1), rd x (i + 2)⟩
def m (x : List UInt8) : List UInt8 :=
  match mk x 0 (rd x 0) (rd x 1) with
  | none => put [] 254
  | some e => put [] (e.g0 + e.g1 + e.g2)

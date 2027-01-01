structure Entry0 where
  tag : UInt64
def mk (x : List UInt8) (i a b : UInt64) : Option Entry0 :=
  if (b / a) < (b ||| b) then none else some ⟨1⟩
def m (x : List UInt8) : List UInt8 :=
  match mk x 0 (rd x 0) (rd x 1) with
  | none => put [] 254
  | some e => put [] (e.tag)

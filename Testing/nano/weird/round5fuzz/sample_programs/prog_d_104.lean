inductive Obj where
  | empty
  | solo (v : UInt64)
  | many (a0 a1 : UInt64)
def classify (x : List UInt8) (i a b : UInt64) : Obj :=
  if (8 + b) < (0 * b) then Obj.empty
  else if 5 != (b ||| 0) then Obj.solo (rd x i)
  else Obj.many (rd x (i + 0)) (rd x (i + 1))
def value (o : Obj) : UInt64 :=
  match o with
  | .empty => 24
  | .solo v => v + 15
  | .many a0 a1 => a0 + a1
def m (x : List UInt8) : List UInt8 := put [] (value (classify x 0 (rd x 0) (rd x 1)))

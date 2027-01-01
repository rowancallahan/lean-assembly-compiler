inductive Obj where
  | empty
  | solo (v : UInt64)
  | many (a0 a1 a2 a3 : UInt64)
def classify (x : List UInt8) (i a b : UInt64) : Obj :=
  if (a &&& 0) < 10 then Obj.empty
  else if (1 + 1) != (b * 6) then Obj.solo (rd x i)
  else Obj.many (rd x (i + 0)) (rd x (i + 1)) (rd x (i + 2)) (rd x (i + 3))
def value (o : Obj) : UInt64 :=
  match o with
  | .empty => 29
  | .solo v => v + 3
  | .many a0 a1 a2 a3 => a0 + a1 + a2 + a3
def m (x : List UInt8) : List UInt8 := put [] (value (classify x 0 (rd x 0) (rd x 1)))

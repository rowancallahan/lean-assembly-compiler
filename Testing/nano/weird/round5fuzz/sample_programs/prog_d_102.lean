inductive Obj where
  | empty
  | solo (v : UInt64)
  | many (a0 a1 a2 a3 a4 : UInt64)
def classify (x : List UInt8) (i a b : UInt64) : Obj :=
  if b != (a - 2) then Obj.empty
  else if b == 1 then Obj.solo (rd x i)
  else Obj.many (rd x (i + 0)) (rd x (i + 1)) (rd x (i + 2)) (rd x (i + 3)) (rd x (i + 4))
def value (o : Obj) : UInt64 :=
  match o with
  | .empty => 44
  | .solo v => v + 0
  | .many a0 a1 a2 a3 a4 => a0 + a1 + a2 + a3 + a4
def m (x : List UInt8) : List UInt8 := put [] (value (classify x 0 (rd x 0) (rd x 1)))

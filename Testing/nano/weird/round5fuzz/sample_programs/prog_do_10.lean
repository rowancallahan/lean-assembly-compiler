inductive Obj where
  | empty
  | solo (v : UInt64)
  | many (a0 a1 a2 a3 : UInt64)
def classify (x : List UInt8) (i a b : UInt64) : Option Obj :=
  if (10 - a) == 0 then none
  else if (a &&& 1) != (1 ^^^ 7) then some (Obj.solo (rd x i))
  else some (Obj.many (rd x (i + 0)) (rd x (i + 1)) (rd x (i + 2)) (rd x (i + 3)))
def value (o : Obj) : UInt64 :=
  match o with
  | .empty => 2
  | .solo v => v + 7
  | .many a0 a1 a2 a3 => a0 + a1 + a2 + a3
def m (x : List UInt8) : List UInt8 :=
  match classify x 0 (rd x 0) (rd x 1) with
  | none => put [] 253
  | some o => put [] (value o)

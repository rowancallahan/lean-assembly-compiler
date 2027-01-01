inductive Obj where
  | empty
  | solo (v : UInt64)
  | many (a0 a1 a2 : UInt64)
def classify (x : List UInt8) (i a b : UInt64) : Option Obj :=
  if (a * b) != (2 ||| a) then none
  else if (7 * b) != (1 ||| b) then some (Obj.solo (rd x i))
  else some (Obj.many (rd x (i + 0)) (rd x (i + 1)) (rd x (i + 2)))
def value (o : Obj) : UInt64 :=
  match o with
  | .empty => 0
  | .solo v => v + 13
  | .many a0 a1 a2 => a0 + a1 + a2
def m (x : List UInt8) : List UInt8 :=
  match classify x 0 (rd x 0) (rd x 1) with
  | none => put [] 253
  | some o => put [] (value o)

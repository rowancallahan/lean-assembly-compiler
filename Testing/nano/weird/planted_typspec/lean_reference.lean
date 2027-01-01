structure A where
  x : UInt64
  y : UInt64
structure B where
  x : UInt64
  z : UInt64
def readY (a : A) : UInt64 := a.y
def b : B := ⟨1, 2⟩
def a : A := { b with x := 99 }
#eval readY a

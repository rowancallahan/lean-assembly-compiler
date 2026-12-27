def f (a : UInt64) : UInt64 := if h : a < 4 then (⟨a, h⟩ : {x : UInt64 // x < 4}).1 else 0
def m (s : List UInt8) : List UInt8 := put [] (f (rd s 0))

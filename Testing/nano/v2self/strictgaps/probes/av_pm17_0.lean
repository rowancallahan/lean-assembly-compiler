def h (a : UInt64) : UInt64 := a + 1
def g (a : UInt64) (b : UInt64) : UInt64 := match a with | 0 => 1 | n => let v : UInt64 := (match n with | 1 => a | _ => n); let u := b; if u < 5 then v else a
def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))

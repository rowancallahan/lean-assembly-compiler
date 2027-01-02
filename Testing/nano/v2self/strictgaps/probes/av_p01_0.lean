def h ( a : UInt64 ) : UInt64 := a + 1

def g ( a : UInt64 ) : UInt64 :=
  let y : UInt64 := match a with
    | 1 => 2
    | _ => 3
  y + 1

def m ( x : List UInt8 ) : List UInt8 := put [] ( g ( rd x 0 ) )

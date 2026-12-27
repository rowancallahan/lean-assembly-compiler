def f (x : List UInt8) (i : UInt64) : UInt64 :=
  let a := rd x i
  let b := rd x (i + 1)
  if a < b then
    let c := a * b
    c + 1
  else a

def m (x : List UInt8) : List UInt8 :=
  let y := f x 0
  let z := f x 2; put (put [] y) z

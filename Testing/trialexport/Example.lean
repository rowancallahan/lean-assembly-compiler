import Nano.Main.Prelude
/-- a rectangle -/
structure Rect where
  width : UInt64
  height : UInt64

/-- turned by 90 degrees if it is higher than wide -/
def wide (r : Rect) : Rect := if r.width < r.height then { width := r.height, height := r.width } else r

/-- the input is two bytes, width and height; the output is three bytes: the wide rectangle and its area (each modulo 256) -/
def m (input : List UInt8) : List UInt8 :=
  let r := wide { width := rd input 0, height := rd input 1 }
  put (put (put [] r.width) r.height) (r.width * r.height)

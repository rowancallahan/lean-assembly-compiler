/- TRIAL: `UInt8` and `UInt16` arithmetic that wraps, and the conversions. -/
def f (a b : UInt8) : UInt8 := if a ≤ b then a * b + 200 else (a - b) <<< b ||| a / (b + 1)

def g (a : UInt8) (c : UInt16) : UInt16 := match a with | 0 => c - 1 | 7 => c * c | _ => c + a.toUInt16 * 300

def m (x : List UInt8) : List UInt8 :=
  let a := (rd x 0).toUInt8
  let b := (rd x 1).toUInt8
  let c := g (f a b) (g b 65535)
  put (put (put [] (f a b).toUInt64) (c >>> 8).toUInt64) c.toUInt64

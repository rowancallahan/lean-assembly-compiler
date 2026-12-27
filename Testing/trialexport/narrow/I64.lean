/- TRIAL: `Int64`: signed comparison, negation, wrap. -/
def mx (a b : Int64) : Int64 := if a < b then b else a

def abs (a : Int64) : Int64 := if a ≤ 0 then -a else a

def m (x : List UInt8) : List UInt8 :=
  let a := (rd x 0).toInt64 - (rd x 1).toInt64
  let b := (rd x 1).toInt64 * a
  let r := (mx a b - mx (abs b) 3).toUInt64
  put (put (put [] r) (r >>> 8)) (r >>> 63)

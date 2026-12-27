/-- average and largest gap, in `Nat` and `Int` -/
structure Acc where
  total : Nat
  gap : Int
def walk (x : List UInt8) : Nat → Acc → Acc
  | 0, a => a
  | n + 1, a =>
    let d : Int := ((rd x n.toUInt64).toNat : Int) - (rd x (n + 1).toUInt64).toNat
    walk x n { total := a.total + (rd x n.toUInt64).toNat, gap := if d > a.gap then d else a.gap }
def m (x : List UInt8) : List UInt8 :=
  let a := walk x x.length ⟨0, 0⟩
  put (put [] (a.total / x.length).toUInt64) a.gap.toNat.toUInt64

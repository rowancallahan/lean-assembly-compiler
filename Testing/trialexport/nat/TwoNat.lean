/-- two `Nat` parameters, the counter is the second one and the first one changes in the self-call -/
def f (t : Nat) (n : Nat) (a : UInt64) : UInt64 :=
  match n with
  | 0 => a + t.toUInt64
  | k + 1 => f (t + 2) k (a * 3)
def m (x : List UInt8) : List UInt8 := put [] (f x.length 5 (rd x 0))

def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 :=
  match n with
  | 0 => a
  | Nat.succ k => f k x (i + 1) (a + rd x i)
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)

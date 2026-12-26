def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64 := fun n x i a => match n with | 0 => a | n + 1 => f n x (i + 1) (a + rd x i)
def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)

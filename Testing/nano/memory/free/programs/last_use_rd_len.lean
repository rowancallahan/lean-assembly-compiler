def mk (a : UInt64) : List UInt8 := put (put [] a) 7
def one : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, a => a
  | n + 1, x, a => let t := put [] a; let v := rd t 0; one n x (a + v)
def two : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, a => a
  | n + 1, x, a => let t := mk a; let v := (if a < 5 then len t else rd t 1); two n x (a + v)
def cnt : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => cnt n (a + 1)
def six : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, a => a
  | n + 1, x, a => if rd (mk a) 0 < 9 then six n x (len (put [] a) + cnt (len' (mk a)) a) else let t := mk a; six n x (cnt (len' t) a)
def sz (a : UInt64) : UInt64 := len (mk a)
def szl (a : UInt64) : UInt64 := let t := mk a; len t
def m (x : List UInt8) : List UInt8 := put (put (put (put [] (one 300 x (rd x 0))) (two 300 x (rd x 1))) (six 300 x (rd x 0))) (sz 3 + szl 4)

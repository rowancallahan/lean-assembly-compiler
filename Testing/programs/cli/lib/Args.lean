-- the first 0 byte from i on: the end of the argument that starts at i
def argEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i else argEnd n x (i + 1)
-- where the k-th argument after the one at i starts
def skipArgs : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, k, i => i
  | n + 1, x, k, i => if k == 0 then i else skipArgs n x (k - 1) (argEnd (len' x) x i + 1)
-- where the arguments end: they start at 1, byte 0 is their number
def argsEnd (x : List UInt8) : UInt64 := skipArgs 256 x (rd x 0) 1

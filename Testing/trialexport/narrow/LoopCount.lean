/-- the count of a loop is an `if` or a `let`: it stays an argument, since nano has no `let` of a `Nat` -/
def f : Nat → UInt64 × UInt64 → UInt64 → UInt64
  | 0, p, s => let (a, b) := p; a + b + s
  | n + 1, p, s => let (a, b) := p; f n (b, a + s) (s + 1)
def m (x : List UInt8) : List UInt8 :=
  let r := f (if rd x 1 < 3 then len' x else len' x) (rd x 2, 5) (rd x 1)
  let s := f (let z := rd x 1; len' x) (1, r) (let z := rd x 1; z + z)
  put (put [] r) s

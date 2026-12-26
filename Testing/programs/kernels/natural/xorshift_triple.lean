-- xorshift_triple: xorshift64 with the three shift steps returned as a triple.
-- of: xorshift
-- wanted: #1 tuples beyond a pair (a triple result, `let (a, b, c) :=`)
def xs (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let a := s ^^^ (s <<< 13);
  let b := a ^^^ (a >>> 7);
  (a, b, b ^^^ (b <<< 17))
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def gen : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, s, o => o
  | n + 1, x, k, s, o =>
    if k == 0 then o else
    let (a, b, c) := xs s;
    gen n x (k - 1) c (w8 8 x c o)
def m (x : List UInt8) : List UInt8 := gen 255 x (rd x 8) (r8 8 x 7 0) []

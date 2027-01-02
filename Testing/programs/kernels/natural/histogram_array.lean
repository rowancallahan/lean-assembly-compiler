-- histogram_array: histogram on an `Array UInt64`.
-- of: histogram
-- wanted: #7 `Array` (`Array.replicate`, `a[i]!`, `set!`)
def cnt : Nat → List UInt8 → UInt64 → Array UInt64 → Array UInt64
  | 0, x, i, b => b
  | n + 1, x, i, b => cnt n x (i + 1) (b.set! (rd x i).toNat (b[(rd x i).toNat]! + 1))
def outp : Nat → List UInt8 → UInt64 → Array UInt64 → List UInt8 → List UInt8
  | 0, x, v, b, o => o
  | n + 1, x, v, b, o => if b[v.toNat]! == 0 then outp n x (v + 1) b o else outp n x (v + 1) b (put (put o v) b[v.toNat]!)
def m (x : List UInt8) : List UInt8 := outp 256 x 0 (cnt (len' x) x 0 (Array.replicate 256 0)) []

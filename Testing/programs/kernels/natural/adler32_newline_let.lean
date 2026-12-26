-- adler32_newline_let: adler32 with `let` ended by the line break, not `;`.
-- of: adler32
-- wanted: #22 newline-separated `let`
def ad : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, a, b => (b <<< 16) ||| a
  | n + 1, x, i, a, b =>
    let s := (a + rd x i) % 65521
    ad n x (i + 1) s ((b + s) % 65521)
def be4 (x : List UInt8) (v : UInt64) : List UInt8 := put (put (put (put [] (v >>> 24)) (v >>> 16)) (v >>> 8)) v
def m (x : List UInt8) : List UInt8 := be4 x (ad (len' x) x 0 1 0)

-- fletcher16: Fletcher-16 checksum (mod 255), 2 bytes: sum2, sum1.
-- wanted: none
-- case (hex):  -> 00 00
-- case (hex): 61 62 63 64 65 -> c8 f0
-- case (hex): 61 62 63 64 65 66 -> 20 57
-- case (hex): 61 62 63 64 65 66 67 68 -> 06 27
-- case (hex): ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff ff -> 00 00
def fl : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, a, b => (b <<< 8) ||| a
  | n + 1, x, i, a, b =>
    let s := (a + rd x i) % 255;
    fl n x (i + 1) s ((b + s) % 255)
def m (x : List UInt8) : List UInt8 :=
  let v := fl (len' x) x 0 0 0;
  put (put [] (v >>> 8)) v

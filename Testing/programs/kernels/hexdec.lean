-- hexdec: Hex decoding: pairs of hex digits (either case) to bytes; other characters are skipped.
-- wanted: #3 `<=`, `&&` (range tests as an `if` chain); #5 Option (16 = "no digit")
-- case (hex):  -> 
-- case (hex): 30 30 66 66 -> 00 ff
-- case (hex): 64 65 20 61 64 20 42 45 20 45 46 0a -> de ad be ef
-- case (hex): 30 78 31 66 2c 20 30 78 32 41 -> 01 f0 2a
-- case (hex): 61 62 63 -> ab
-- case (hex): 2f 3a 40 47 60 67 30 39 61 66 41 46 -> 09 af af
def hv (c : UInt64) : UInt64 :=
  if c < 48 then 16 else if c < 58 then c - 48 else if c < 65 then 16 else if c < 71 then c - 55
  else if c < 97 then 16 else if c < 103 then c - 87 else 16
def hd : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, h, o => o
  | n + 1, x, i, h, o =>
    let v := hv (rd x i);
    if v == 16 then hd n x (i + 1) h o
    else if h == 16 then hd n x (i + 1) v o
    else hd n x (i + 1) 16 (put o ((h <<< 4) ||| v))
def m (x : List UInt8) : List UInt8 := hd (len' x) x 0 16 []

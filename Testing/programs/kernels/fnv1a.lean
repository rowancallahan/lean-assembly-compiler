-- fnv1a: FNV-1a 64-bit hash, 8 bytes little-endian.
-- wanted: #17 `fun` / `List.foldl` (written as a fuel loop)
-- case (hex):  -> 25 23 22 84 e4 9c f2 cb
-- case (hex): 61 -> 8c ec 01 86 4c dc 63 af
-- case (hex): 66 6f 6f 62 61 72 -> e8 67 39 f7 71 41 94 85
-- case (hex): 68 65 6c 6c 6f 20 77 6f 72 6c 64 -> e7 d2 3c 02 e7 65 9a 77
-- case (hex): 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f 10 11 12 13 14 15 16 17 18 19 1a 1b 1c 1d 1e 1f 20 21 22 23 24 25 26 27 28 29 2a 2b 2c 2d 2e 2f 30 31 32 33 34 35 36 37 38 39 3a 3b 3c 3d 3e 3f 40 41 42 43 44 45 46 47 48 49 4a 4b 4c 4d 4e 4f 50 51 52 53 54 55 56 57 58 59 5a 5b 5c 5d 5e 5f 60 61 62 63 64 65 66 67 68 69 6a 6b 6c 6d 6e 6f 70 71 72 73 74 75 76 77 78 79 7a 7b 7c 7d 7e 7f 80 81 82 83 84 85 86 87 88 89 8a 8b 8c 8d 8e 8f 90 91 92 93 94 95 96 97 98 99 9a 9b 9c 9d 9e 9f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aa ab ac ad ae af b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf c0 c1 c2 c3 c4 c5 c6 c7 -> bd d3 95 36 02 a8 cf 43
def fnv : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, h => h
  | n + 1, x, i, h => fnv n x (i + 1) ((h ^^^ rd x i) * 0x100000001b3)
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (fnv (len' x) x 0 0xcbf29ce484222325) []

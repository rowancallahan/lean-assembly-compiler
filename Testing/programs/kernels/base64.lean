-- base64: Base64 encoding with `=` padding.
-- wanted: #7/#11 table lookup (`"ABC…".get`, an array literal: the alphabet is an `if` chain)
-- case (hex):  -> 
-- case (hex): 66 -> 5a 67 3d 3d
-- case (hex): 66 6f -> 5a 6d 38 3d
-- case (hex): 66 6f 6f -> 5a 6d 39 76
-- case (hex): 66 6f 6f 62 61 72 -> 5a 6d 39 76 59 6d 46 79
-- case (hex): 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f 10 11 12 13 14 15 16 17 18 19 1a 1b 1c 1d 1e 1f 20 21 22 23 24 25 26 27 28 29 2a 2b 2c 2d 2e 2f 30 31 32 33 34 35 36 37 38 39 3a 3b 3c 3d 3e 3f 40 41 42 43 44 45 46 47 48 49 4a 4b 4c 4d 4e 4f 50 51 52 53 54 55 56 57 58 59 5a 5b 5c 5d 5e 5f 60 61 62 63 64 65 66 67 68 69 6a 6b 6c 6d 6e 6f 70 71 72 73 74 75 76 77 78 79 7a 7b 7c 7d 7e 7f 80 81 82 83 84 85 86 87 88 89 8a 8b 8c 8d 8e 8f 90 91 92 93 94 95 96 97 98 99 9a 9b 9c 9d 9e 9f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aa ab ac ad ae af b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ca cb cc cd ce cf d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 da db dc dd de df e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ea eb ec ed ee ef f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 fa fb fc fd fe ff -> 41 41 45 43 41 77 51 46 42 67 63 49 43 51 6f 4c 44 41 30 4f 44 78 41 52 45 68 4d 55 46 52 59 58 47 42 6b 61 47 78 77 64 48 68 38 67 49 53 49 6a 4a 43 55 6d 4a 79 67 70 4b 69 73 73 4c 53 34 76 4d 44 45 79 4d 7a 51 31 4e 6a 63 34 4f 54 6f 37 50 44 30 2b 50 30 42 42 51 6b 4e 45 52 55 5a 48 53 45 6c 4b 53 30 78 4e 54 6b 39 51 55 56 4a 54 56 46 56 57 56 31 68 5a 57 6c 74 63 58 56 35 66 59 47 46 69 59 32 52 6c 5a 6d 64 6f 61 57 70 72 62 47 31 75 62 33 42 78 63 6e 4e 30 64 58 5a 33 65 48 6c 36 65 33 78 39 66 6e 2b 41 67 59 4b 44 68 49 57 47 68 34 69 4a 69 6f 75 4d 6a 59 36 50 6b 4a 47 53 6b 35 53 56 6c 70 65 59 6d 5a 71 62 6e 4a 32 65 6e 36 43 68 6f 71 4f 6b 70 61 61 6e 71 4b 6d 71 71 36 79 74 72 71 2b 77 73 62 4b 7a 74 4c 57 32 74 37 69 35 75 72 75 38 76 62 36 2f 77 4d 48 43 77 38 54 46 78 73 66 49 79 63 72 4c 7a 4d 33 4f 7a 39 44 52 30 74 50 55 31 64 62 58 32 4e 6e 61 32 39 7a 64 33 74 2f 67 34 65 4c 6a 35 4f 58 6d 35 2b 6a 70 36 75 76 73 37 65 37 76 38 50 48 79 38 2f 54 31 39 76 66 34 2b 66 72 37 2f 50 33 2b 2f 77 3d 3d
def ch (v : UInt64) : UInt64 :=
  if v < 26 then v + 65 else if v < 52 then v + 71 else if v < 62 then v - 4 else if v == 62 then 43 else 47
def b64 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o =>
    if i < len x then
      let t := (rd x i <<< 16) ||| (rd x (i + 1) <<< 8) ||| rd x (i + 2);
      let p := put (put o (ch (t >>> 18))) (ch ((t >>> 12) &&& 63));
      if len x < i + 2 then put (put p 61) 61
      else if len x < i + 3 then put (put p (ch ((t >>> 6) &&& 63))) 61
      else b64 n x (i + 3) (put (put p (ch ((t >>> 6) &&& 63))) (ch (t &&& 63)))
    else o
def m (x : List UInt8) : List UInt8 := b64 (len' x) x 0 []

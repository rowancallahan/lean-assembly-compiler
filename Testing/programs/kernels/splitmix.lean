-- splitmix: splitmix64 PRNG: seed = bytes 0..7 (LE), k = byte 8; the next k outputs, 8 bytes LE each.
-- wanted: none
-- case (hex): 00 00 00 00 00 00 00 00 03 -> af cd 1d 7b 39 a8 20 e2 f4 65 b9 a1 6a 9e 78 6e 4f 45 09 80 18 5d c4 06
-- case (hex): 87 d6 12 00 00 00 00 00 05 -> 85 fc 08 fb 17 d0 9e 59 a5 0f 54 58 84 f0 73 2c 77 7c f2 a3 e5 bc 3e 88 3f 7b 17 e9 40 f7 be 3f cd 5e cb 08 67 34 b8 e3
-- case (hex): ff ff ff ff ff ff ff ff 02 -> 20 2c 65 1b 77 71 d9 e4 c9 82 f6 db 67 f8 9f e9
-- case (hex): 07 00 00 00 00 00 00 00 00 -> 
-- case (hex): 15 7c 4a 7f b9 79 37 9e 01 -> f4 65 b9 a1 6a 9e 78 6e
def mx (s : UInt64) : UInt64 :=
  let a := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9;
  let b := (a ^^^ (a >>> 27)) * 0x94d049bb133111eb;
  b ^^^ (b >>> 31)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def gen : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, s, o => o
  | n + 1, x, k, s, o => if k == 0 then o else gen n x (k - 1) (s + 0x9e3779b97f4a7c15) (w8 8 x (mx (s + 0x9e3779b97f4a7c15)) o)
def m (x : List UInt8) : List UInt8 := gen 255 x (rd x 8) (r8 8 x 7 0) []

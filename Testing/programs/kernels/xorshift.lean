-- xorshift: xorshift64 PRNG: seed = bytes 0..7 (LE), k = byte 8; the next k states, 8 bytes LE each.
-- wanted: none
-- case (hex): 01 00 00 00 00 00 00 00 03 -> 41 20 82 40 00 00 00 00 41 14 01 0c 06 41 00 10 29 26 86 6e 2f 84 1e 9b
-- case (hex): 44 7a bf cb 8d 40 39 01 05 -> b0 15 de fb 75 09 69 79 9b c5 2c ae 57 73 33 2a d0 9a 52 27 7a 10 ef 2f e5 8b 2a 43 f8 3d 09 e4 b2 87 16 27 13 09 dd 71
-- case (hex): ff ff ff ff ff ff ff ff 02 -> c0 1f 80 3f 00 00 00 00 ff ef fe 03 fe bf ff 0f
-- case (hex): 00 00 00 00 00 00 00 00 02 -> 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
-- case (hex): 2a 00 00 00 00 00 00 00 00 -> 
def xs (s : UInt64) : UInt64 :=
  let a := s ^^^ (s <<< 13);
  let b := a ^^^ (a >>> 7);
  b ^^^ (b <<< 17)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def gen : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, s, o => o
  | n + 1, x, k, s, o => if k == 0 then o else gen n x (k - 1) (xs s) (w8 8 x (xs s) o)
def m (x : List UInt8) : List UInt8 := gen 255 x (rd x 8) (r8 8 x 7 0) []

-- mix64: MurmurHash3 fmix64 chained over 8-byte little-endian blocks (zero padded), seed = length; 8 bytes LE.
-- wanted: none
-- case (hex):  -> 00 00 00 00 00 00 00 00
-- case (hex): 61 -> 09 71 25 e9 3b 5f 1b 33
-- case (hex): 31 32 33 34 35 36 37 38 -> ed a4 9f a3 50 b1 53 f9
-- case (hex): 31 32 33 34 35 36 37 38 39 -> db a8 71 60 c5 e6 5c 1d
-- case (hex): 54 68 65 20 71 75 69 63 6b 20 62 72 6f 77 6e 20 66 6f 78 20 6a 75 6d 70 73 20 6f 76 65 72 20 74 68 65 20 6c 61 7a 79 20 64 6f 67 -> a0 53 b6 00 04 fb fc 8e
def fmix (h : UInt64) : UInt64 :=
  let a := (h ^^^ (h >>> 33)) * 0xff51afd7ed558ccd;
  let b := (a ^^^ (a >>> 33)) * 0xc4ceb9fe1a85ec53;
  b ^^^ (b >>> 33)
def r8 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => r8 n x (i - 1) ((a <<< 8) ||| rd x i)
def blk : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, h => h
  | n + 1, x, i, h => if i < len x then blk n x (i + 8) (fmix (h ^^^ r8 8 x (i + 7) 0)) else h
def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)
def m (x : List UInt8) : List UInt8 := w8 8 x (blk (len' x) x 0 (len x)) []

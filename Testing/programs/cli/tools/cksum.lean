-- cksum < FILE: the checksum of POSIX and the number of bytes.
-- lib: Text Args Print
-- stdin: yes
-- args: count
-- status: first
-- the 32 bit remainder r after one more bit 0, or after k of them
def bits : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, r => r
  | n + 1, x, r => bits n x (if r &&& 2147483648 == 0 then (r <<< 1) &&& 4294967295 else ((r <<< 1) &&& 4294967295) ^^^ 79764919)
def crc : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, r => r
  | n + 1, x, i, e, r => if i < e then crc n x (i + 1) e (bits 8 x (r ^^^ (rd x i <<< 24))) else r
-- the number of bytes, low byte first, as few as it needs
def size : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, k, r => r
  | n + 1, x, k, r => if k == 0 then r else size n x (k >>> 8) (bits 8 x (r ^^^ ((k &&& 255) <<< 24)))
def m (x : List UInt8) : List UInt8 :=
  if rd x 0 != 0 then put [] 1 else
  let r : UInt64 := size 8 x (len x - 1) (crc (len' x) x 1 (len x) 0)
  put (dec 20 x (len x - 1) (put (dec 20 x (r ^^^ 4294967295) (put [] 0)) 32)) 10

-- cksum [FILE ..]: the checksum of POSIX and the number of bytes; behind each the name, if files are named.
-- lib: Text Args Opts Files Print
-- stdin: no
-- args: count
-- files: after = :
-- names: yes
-- status: first
-- the 32 bit remainder r after one more bit 0, or after k of them
def bits : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, r => r
  | n + 1, x, r => bits n x (if r &&& 2147483648 == 0 then (r <<< 1) &&& 4294967295 else ((r <<< 1) &&& 4294967295) ^^^ 79764919)
def crc : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, r => r
  | n + 1, x, i, e, r => if i < e then crc n x (i + 1) e (bits 8 x (r ^^^ (rd x i <<< 24))) else r
-- the number of bytes, low byte first, as few as it needs
def sized : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, k, r => r
  | n + 1, x, k, r => if k == 0 then r else sized n x (k >>> 8) (bits 8 x (r ^^^ ((k &&& 255) <<< 24)))
-- the checksum and the number of the bytes i .. e - 1
def sumOf (x : List UInt8) (i e : UInt64) (o : List UInt8) : List UInt8 :=
  let r : UInt64 := sized 8 x (e - i) (crc (len' x) x i e 0)
  dec 20 x (e - i) (put (dec 20 x (r ^^^ 4294967295) o) 32)
-- the names from p on, up to s, and their files from q on
def each : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, q, s, o => o
  | n + 1, x, p, q, s, o =>
    if p < s then
      let k : UInt64 := argEnd (len' x) x p
      let e : UInt64 := q + 4 + size x q
      each n x (k + 1) e s (put (copy (len' x) x p k (put (sumOf x (q + 4) e o) 32)) 10)
    else o
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let g := optOf x 0 0 1
  if g.ops == 0 then put [] 1 else
  if g.ops == s then put (sumOf x (s + 4) (s + 4 + size x s) (put [] 0)) 10 else
  each (len' x) x g.ops s s (put [] 0)

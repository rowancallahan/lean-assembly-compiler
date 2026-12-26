-- sieve: Sieve of Eratosthenes on a Buf: n = bytes 0..1 (LE); the number of primes <= n, 2 bytes LE.
-- wanted: #14 fuel expression (fuel 65536 + exit tests instead of `n`); #7 `Array.mkArray`; #3 `<=`
-- case (hex): 00 00 -> 00 00
-- case (hex): 01 00 -> 00 00
-- case (hex): 02 00 -> 01 00
-- case (hex): 64 00 -> 19 00
-- case (hex): e8 03 -> a8 00
-- case (hex): d0 07 -> 2f 01
def ones : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, i, e, b => b
  | n + 1, i, e, b => if e < i then b else ones n (i + 1) e (bpush b 1)
def mark : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, j, p, e, b => b
  | n + 1, j, p, e, b => if e < j then b else mark n (j + p) p e (bset b j 0)
def sv : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, p, e, b => b
  | n + 1, p, e, b =>
    if e < p * p then b
    else if bget b p == 1 then sv n (p + 1) e (mark 65536 (p * p) p e b)
    else sv n (p + 1) e b
def cnt : Nat → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, i, e, a, b => a
  | n + 1, i, e, a, b => if e < i then a else cnt n (i + 1) e (a + bget b i) b
def m (x : List UInt8) : List UInt8 :=
  let e := rd x 0 ||| (rd x 1 <<< 8);
  let c := cnt 65536 2 e 0 (sv 256 2 e (ones 65536 0 e bnew));
  put (put [] c) (c >>> 8)

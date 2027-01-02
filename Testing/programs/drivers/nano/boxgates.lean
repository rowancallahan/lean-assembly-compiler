-- boxgates: the ways out of ring 3 (Intel SDM volume 3: segments 3.4.5, gates 7.14.1, task state 9.7). Input, 8 bytes each, high one first: where the task state lies, the end of the supervisor's stack, and its entries: the one for number n is 16 * n bytes further on.
-- Output, 8 bytes each, low one first: 7 segment descriptors (nothing, code and data of ring 0, data and code of ring 3, the task state in two parts); 13 for the task state; 512 for the 256 gates.
-- Only gate 128 may be called from ring 3; the task state gives no ports.
-- stdin: yes
def b4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p * 16777216 + rd x (p + 1) * 65536 + rd x (p + 2) * 256 + rd x (p + 3)
def at' (x : List UInt8) (i : UInt64) : UInt64 := b4 x (i * 8) * 4294967296 + b4 x (i * 8 + 4)
def seg (x : List UInt8) (i : UInt64) : UInt64 :=
  if i == 1 then 0x00af9a000000ffff else if i == 2 then 0x00cf92000000ffff else if i == 3 then 0x00cff2000000ffff else if i == 4 then 0x00affa000000ffff else
  if i == 5 then 0x890000000067 + at' x 0 % 16777216 * 65536 + at' x 0 / 16777216 % 256 * 72057594037927936 else if i == 6 then at' x 0 / 4294967296 else 0
def task (x : List UInt8) (i : UInt64) : UInt64 := if i == 0 then at' x 1 % 4294967296 * 4294967296 else if i == 1 then at' x 1 / 4294967296 else if i == 12 then 29273397577908224 else 0
def entry' (f k : UInt64) : UInt64 := f % 65536 + 524288 + k * 1099511627776 + f / 65536 % 65536 * 281474976710656
def gate (x : List UInt8) (i : UInt64) : UInt64 :=
  if i % 2 == 0 then entry' (at' x 2 + i / 2 * 16) (if i == 256 then 0xEE else 0x8E) else (at' x 2 + i / 2 * 16) / 4294967296
def entry (x : List UInt8) (i : UInt64) : UInt64 := if i < 7 then seg x i else if i < 20 then task x (i - 7) else gate x (i - 20)
def p8 (x : List UInt8) (o : List UInt8) (a : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)) (a >>> 32)) (a >>> 40)) (a >>> 48)) (a >>> 56)
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (p8 x o (entry x i))
def m (x : List UInt8) : List UInt8 := go 532 x 0 []

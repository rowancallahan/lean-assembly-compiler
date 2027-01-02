-- boxend: what a run in the box ended with. Input: what the processor and the entry of the supervisor recorded, 8 bytes each, high one first: number of the interrupt, error code,
-- the code segment it came from, rdi (status), rsi (length); then the longest output that is allowed.
-- Output: 1, the status and the length (4 bytes, high one first) if the program said that it is finished; else 0 and the reason: 1 a status or length that is not allowed, 2 time is over,
-- 3 a page: read, 4 written, 5 executed, 6 a forbidden instruction or address, 7 no such instruction, 8 division, 9 anything else.
-- stdin: yes
def b4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p * 16777216 + rd x (p + 1) * 65536 + rd x (p + 2) * 256 + rd x (p + 3)
def at' (x : List UInt8) (i : UInt64) : UInt64 := b4 x (i * 8) * 4294967296 + b4 x (i * 8 + 4)
def why (n e : UInt64) : UInt64 :=
  if n == 32 then 2 else if n == 14 then (if e / 16 % 2 == 1 then 5 else if e / 2 % 2 == 1 then 4 else 3) else
  if n == 13 then 6 else if n == 6 then 7 else if n == 0 then 8 else 9
def m (x : List UInt8) : List UInt8 :=
  if at' x 0 == 128 && at' x 2 % 4 == 3 then
    (if at' x 3 < 256 && at' x 4 <= at' x 5 && at' x 5 < 4294967296 then put (put (put (put (put (put [] 1) (at' x 3)) (at' x 4 >>> 24)) (at' x 4 >>> 16)) (at' x 4 >>> 8)) (at' x 4) else put (put [] 0) 1)
  else put (put [] 0) (why (at' x 0) (at' x 1))

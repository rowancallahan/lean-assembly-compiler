-- boxtables: page tables for one program that nobody has proved, in ring 3 (Intel SDM volume 3, 4.5). Input: places in real memory, 8 bytes each, high one first:
-- the tables themselves (4 pages of 4 KiB), the 2 MiB of the supervisor, then code, input, output, work; and how many pages of 2 MiB the work area has (2 bytes).
-- Output: the tables, 16 KiB; nothing if a place is not aligned, too high, or if two areas overlap.
-- The program sees its code at 0x80000000 (2 MiB), input at 0x81000000 (2 MiB), output at 0x82000000 (16 MiB), work at 0x88000000; the supervisor's page is where it is in real memory.
-- stdin: yes
def b4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p * 16777216 + rd x (p + 1) * 65536 + rd x (p + 2) * 256 + rd x (p + 3)
def at' (x : List UInt8) (i : UInt64) : UInt64 := b4 x (i * 8) * 4294967296 + b4 x (i * 8 + 4)
def big (x : List UInt8) : UInt64 := rd x 48 * 256 + rd x 49
-- 1 if the areas a (n bytes) and b (k bytes) have nothing in common
def far (a n b k : UInt64) : UInt64 := if a + n <= b then 1 else if b + k <= a then 1 else 0
-- 1 if area i, n bytes, lies far from the tables, the supervisor and the areas from j on
def size (x : List UInt8) (i : UInt64) : UInt64 := if i == 0 then 16384 else if i == 4 then 16777216 else if i == 5 then big x * 2097152 else 2097152
def alone : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, j => 1
  | n + 1, x, i, j => if j < i then (if far (at' x i) (size x i) (at' x j) (size x j) == 1 then alone n x i (j + 1) else 0) else 1
-- places 1 to 5 are multiples of 2 MiB below 2^51
def fit (x : List UInt8) (i : UInt64) : UInt64 := if at' x i % 2097152 == 0 then (if at' x i < 2251799813685248 then 1 else 0) else 0
def good (x : List UInt8) : UInt64 :=
  if at' x 0 % 4096 == 0 && fit x 1 == 1 && fit x 2 == 1 && fit x 3 == 1 && fit x 4 == 1 && fit x 5 == 1 then
    (if at' x 0 < 2251799813685248 && at' x 1 < 2147483648 && big x <= 448 && alone 5 x 2 0 == 1 && alone 5 x 3 0 == 1 && alone 5 x 4 0 == 1 && alone 5 x 5 0 == 1 then 1 else 0)
  else 0
-- entry i of the four tables. 1 present, 2 writable, 4 for ring 3, 128 a page of 2 MiB, 2^63 not executable
def pml4 (x : List UInt8) (i : UInt64) : UInt64 := if i == 0 then at' x 0 + 4096 + 7 else 0
def pdpt (x : List UInt8) (i : UInt64) : UInt64 := if i == 2 then at' x 0 + 8192 + 7 else if i == at' x 1 / 1073741824 then at' x 0 + 12288 + 3 else 0
def user (x : List UInt8) (i : UInt64) : UInt64 :=
  if i == 0 then at' x 2 + 133 else if i == 8 then at' x 3 + 9223372036854775941 else
  if 16 <= i && i < 24 then at' x 4 + (i - 16) * 2097152 + 9223372036854775943 else
  if 64 <= i && i < 64 + big x then at' x 5 + (i - 64) * 2097152 + 9223372036854775943 else 0
def boss (x : List UInt8) (i : UInt64) : UInt64 := if i == at' x 1 / 2097152 % 512 then at' x 1 + 131 else 0
def entry (x : List UInt8) (i : UInt64) : UInt64 :=
  if i < 512 then pml4 x i else if i < 1024 then pdpt x (i - 512) else if i < 1536 then user x (i - 1024) else boss x (i - 1536)
def p8 (x : List UInt8) (o : List UInt8) (a : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)) (a >>> 32)) (a >>> 40)) (a >>> 48)) (a >>> 56)
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (p8 x o (entry x i))
def m (x : List UInt8) : List UInt8 := if good x == 1 then go 2048 x 0 [] else []

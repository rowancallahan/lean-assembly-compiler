-- uuencode [-m] NAME < FILE: a file as text; -m: base64. The mode in the first line is always 644.
-- lib: Text Args Opts
-- stdin: yes
-- args: count
-- status: first
-- 6 bits as a character; b is 1 for base64
def sixBits (b c : UInt64) : UInt64 :=
  if b == 0 then (if c == 0 then 96 else c + 32) else if c < 26 then c + 65 else if c < 52 then c + 71 else if c < 62 then c - 4 else if c == 62 then 43 else 47
-- the bytes i .. j - 1, three at a time as four characters
def groups : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, i, j, o => o
  | n + 1, x, b, i, j, o =>
    if i < j then
      let c : UInt64 := rd x i
      let d : UInt64 := if i + 1 < j then rd x (i + 1) else 0
      let f : UInt64 := if i + 2 < j then rd x (i + 2) else 0
      let o2 := put (put o (sixBits b (c / 4))) (sixBits b (c % 4 * 16 + d / 16))
      let o3 := put o2 (if b == 1 && !(i + 1 < j) then 61 else sixBits b (d % 16 * 4 + f / 64))
      groups n x b (i + 3) j (put o3 (if b == 1 && !(i + 2 < j) then 61 else sixBits b (f % 64)))
    else o
-- lines of 45 bytes
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, i, e, o => o
  | n + 1, x, b, i, e, o =>
    if i < e then
      let j : UInt64 := if e - i < 45 then e else i + 45
      go n x b j e (put (groups 15 x b i j (if b == 1 then o else put o (j - i + 32))) 10)
    else o
-- append the up to 8 characters packed in s
def say : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else say n x (s >>> 8) (put o (s &&& 255))
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x6d 0 0).ops
  if p == 0 || p == e then put [] 1 else
  let q : UInt64 := argEnd (len' x) x p
  if q + 1 != e then put [] 1 else
  if (optOf x 0x6d 0 109).val == 0 then
    let o1 := put (copy (len' x) x p q (say 8 x 0x20343436 (say 8 x 0x206e69676562 (put [] 0)))) 10
    say 8 x 0x0a646e650a60 (go (len' x) x 0 e (len x) o1)
  else
    let o1 := put (copy (len' x) x p q (say 8 x 0x20343436 (say 8 x 0x20343665736162 (say 8 x 0x2d6e69676562 (put [] 0))))) 10
    say 8 x 0x0a3d3d3d3d (go (len' x) x 1 e (len x) o1)

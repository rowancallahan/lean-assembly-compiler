-- dd [bs=N] [skip=N] [count=N] [conv=lcase|ucase] < FILE: a part of stdin in blocks of N (512) bytes. Plain numbers up to 1048576; no files, no other conversion, no report.
-- lib: Text Args Num Lit Skip
-- stdin: yes
-- args: count
-- status: first
-- where the value of the last operand that starts with s (z characters) is; 0: there is none
def valueAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, s, z, r => r
  | n + 1, x, i, e, s, z, r => if i < e then valueAt n x (argEnd (len' x) x i + 1) e s z (if lit 8 x i s == 1 then i + z else r) else r
-- 1 if an operand is none of the four
def strange : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 0
  | n + 1, x, i, e =>
    if !(i < e) then 0 else
    if lit 8 x i 0x3d7362 == 1 || lit 8 x i 0x3d70696b73 == 1 || lit 8 x i 0x3d746e756f63 == 1 || lit 8 x i 0x3d766e6f63 == 1 then strange n x (argEnd (len' x) x i + 1) e else 1
-- the number at p, or d; from 2097152 on if it is wrong
def numberAt (x : List UInt8) (p d : UInt64) : UInt64 := if p == 0 then d else num x p
-- c: 1 small letters, 2 capitals
def conv (c b : UInt64) : UInt64 := if c == 1 && 65 ≤ b && b ≤ 90 then b + 32 else if c == 2 && 97 ≤ b && b ≤ 122 then b - 32 else b
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, i, e, o => o
  | n + 1, x, c, i, e, o => if i < e then go n x c (i + 1) e (put o (conv c (rd x i))) else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let b : UInt64 := numberAt x (valueAt (len' x) x 1 e 0x3d7362 3 0) 512
  let s : UInt64 := numberAt x (valueAt (len' x) x 1 e 0x3d70696b73 5 0) 0
  let k : UInt64 := numberAt x (valueAt (len' x) x 1 e 0x3d746e756f63 6 0) 1048576
  let v : UInt64 := valueAt (len' x) x 1 e 0x3d766e6f63 5 0
  let c : UInt64 := if v == 0 then 0 else if isArg 8 x v 0x657361636c == 1 then 1 else if isArg 8 x v 0x6573616375 == 1 then 2 else 3
  if strange (len' x) x 1 e == 1 || b == 0 || 1048576 < b || 1048576 < s || 1048576 < k || c == 3 then put [] 1 else
  let i : UInt64 := skipBytes e (len x) (b * s)
  go (len' x) x c i (skipBytes i (len x) (b * k)) (put [] 0)

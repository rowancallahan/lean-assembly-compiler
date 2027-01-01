-- uudecode [-o -|/dev/stdout] < FILE: the file that uuencode packed, on stdout and not in a file. Lines in front of `begin`
-- are left out. Another name behind -o is refused (no files are written).
-- lib: Text Args Opts Skip Lit
-- stdin: yes
-- args: count
-- status: first
-- a character as 6 bits; b is 1 for base64
def sixOf (b c : UInt64) : UInt64 :=
  if b == 0 then (c - 32) &&& 63 else if c == 43 then 62 else if c == 47 then 63 else if c < 58 then c + 4 else if c < 91 then c - 65 else c - 71
-- the bytes in the groups of four characters from i on; k bytes are left
def groups : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, i, k, o => o
  | n + 1, x, b, i, k, o =>
    if k == 0 then o else
    let d : UInt64 := sixOf b (rd x (i + 1))
    let f : UInt64 := sixOf b (rd x (i + 2))
    let o1 := put o (sixOf b (rd x i) * 4 + d / 16)
    if k == 1 then o1 else
    let o2 := put o1 (d % 16 * 16 + f / 4)
    if k == 2 then o2 else groups n x b (i + 4) (k - 3) (put o2 (f % 4 * 64 + sixOf b (rd x (i + 3))))
-- the lines from i on, up to the one without bytes, or `====`; no such line: status 1
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, i, e, o => put [] 1
  | n + 1, x, b, i, e, o =>
    if !(i < e) then put [] 1 else
    let j : UInt64 := lineEnd (len' x) x i e
    let p : UInt64 := if b == 1 then i else i + 1
    let k : UInt64 := if b == 0 then (rd x i - 32) &&& 63 else if rd x i == 61 || j - i < 4 then 0 else (j - i) / 4 * 3 - (if rd x (j - 1) == 61 then (if rd x (j - 2) == 61 then 2 else 1) else 0)
    if k == 0 then o else if j - p < (k + 2) / 3 * 4 then put [] 1 else go n x b (nextLine j e) e (groups (len' x) x b p k o)
-- the line after `begin`
def start : Nat → List UInt8 → UInt64 → UInt64 → List UInt8
  | 0, x, i, e => put [] 1
  | n + 1, x, i, e =>
    if !(i < e) then put [] 1 else
    let j : UInt64 := nextLine (lineEnd (len' x) x i e) e
    if i + 13 < e && lit 8 x i 0x61622d6e69676562 == 1 && lit 8 x (i + 8) 0x2034366573 == 1 then go (len' x) x 1 j e (put [] 0) else
    if i + 6 < e && lit 8 x i 0x206e69676562 == 1 then go (len' x) x 0 j e (put [] 0) else start n x j e
-- 1 if the argument at p is `-` or `/dev/stdout`
def isStdout (x : List UInt8) (p : UInt64) : UInt64 :=
  if rd x p == 45 && rd x (p + 1) == 0 then 1 else
  if lit 4 x p 0x7665642f == 1 && isArg 8 x (p + 4) 0x74756f6474732f == 1 then 1 else 0
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let g := optOf x 0 0x6f 111
  if g.ops != e then put [] 1 else
  let v : UInt64 := g.val
  if v != 0 && isStdout x v == 0 then put [] 1 else start (len' x) x e (len x)

-- uudecode [-o -|/dev/stdout] < FILE: the file that uuencode packed, on stdout and not in a file. Lines in front of `begin`
-- are left out. Another name behind -o is refused (no files are written).
-- lib: Text Args Opts Skip Lit
-- stdin: yes
-- args: count
-- status: first
-- a character of the old way as 6 bits
def sixOf (c : UInt64) : UInt64 := (c - 32) &&& 63
-- the bytes in the groups of four characters from i on; k bytes are left
def groups : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, k, o => o
  | n + 1, x, i, k, o =>
    if k == 0 then o else
    let d : UInt64 := sixOf (rd x (i + 1))
    let f : UInt64 := sixOf (rd x (i + 2))
    let o1 := put o (sixOf (rd x i) * 4 + d / 16)
    if k == 1 then o1 else
    let o2 := put o1 (d % 16 * 16 + f / 4)
    if k == 2 then o2 else groups n x (i + 4) (k - 3) (put o2 (f % 4 * 64 + sixOf (rd x (i + 3))))
-- the lines from i on, up to the one without bytes; no such line: status 1
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => put [] 1
  | n + 1, x, i, e, o =>
    if !(i < e) then put [] 1 else
    let j : UInt64 := lineEnd (len' x) x i e
    let k : UInt64 := sixOf (rd x i)
    if k == 0 then o else if j - (i + 1) < (k + 2) / 3 * 4 then put [] 1 else go n x (nextLine j e) e (groups (len' x) x (i + 1) k o)
-- 1 if c is in the base64 table
def inTable (c : UInt64) : UInt64 :=
  if 65 <= c && c <= 90 || 97 <= c && c <= 122 || 48 <= c && c <= 57 || c == 43 || c == 47 then 1 else 0
def sixOf64 (c : UInt64) : UInt64 := if c == 43 then 62 else if c == 47 then 63 else if c < 58 then c + 4 else if c < 91 then c - 65 else c - 71
-- base64 from i on, up to the line `====`. a: the k bits that are not written yet; s is 1 at the start of a line.
-- `=` ends a group; every other character outside the table is passed over
def stream : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, a, k, s, o => put [] 1
  | n + 1, x, i, e, a, k, s, o =>
    if !(i < e) then put [] 1 else
    let c : UInt64 := rd x i
    if s == 1 && i + 3 < e && lit 8 x i 0x3d3d3d3d == 1 && (i + 4 == e || rd x (i + 4) == 10) then o else
    if c == 10 then stream n x (i + 1) e a k 1 o else
    if c == 61 then stream n x (i + 1) e 0 0 0 o else
    if inTable c == 0 then stream n x (i + 1) e a k 0 o else
    let v : UInt64 := a * 64 + sixOf64 c
    if k == 0 then stream n x (i + 1) e v 6 0 o else
    let r : UInt64 := k - 2
    stream n x (i + 1) e (v &&& (if r == 4 then 15 else if r == 2 then 3 else 0)) r 0 (put o (v >>> r))
-- the line after `begin`
def start : Nat → List UInt8 → UInt64 → UInt64 → List UInt8
  | 0, x, i, e => put [] 1
  | n + 1, x, i, e =>
    if !(i < e) then put [] 1 else
    let j : UInt64 := nextLine (lineEnd (len' x) x i e) e
    if i + 13 < e && lit 8 x i 0x61622d6e69676562 == 1 && lit 8 x (i + 8) 0x2034366573 == 1 then stream 1099511627776 x j e 0 0 1 (put [] 0) else
    if i + 6 < e && lit 8 x i 0x206e69676562 == 1 then go (len' x) x j e (put [] 0) else start n x j e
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

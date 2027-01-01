-- dd [bs=N|ibs=N|obs=N] [cbs=N] [skip=N] [seek=N] [count=N] [conv=WORD,..] < FILE: stdin in input blocks of ibs (512) bytes, without
-- the first skip and at most count of them; conv: lcase ucase swab sync block unblock ascii ebcdic ibm noerror notrunc; seek: obs * seek zero
-- bytes first. N: numbers with k or b behind, and products with x. iflags=fullblock is taken. No files. At the end stderr
-- has the whole and partial blocks read and written, and with conv=block the number of lines that were cut.
-- lib: Text Args Lit Skip Print Codes
-- stdin: yes
-- args: count
-- status: both
-- where the value of the last operand that starts with s (z characters) is; 0: there is none
def valueAt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, s, z, r => r
  | n + 1, x, i, e, s, z, r => if i < e then valueAt n x (argEnd (len' x) x i + 1) e s z (if lit 8 x i s == 1 then i + z else r) else r
-- 1 if an operand has none of the names, or is an iflag other than fullblock
def strange : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 0
  | n + 1, x, i, e =>
    if !(i < e) then 0 else
    let full : UInt64 := if lit 8 x i 0x663d7367616c6669 == 1 && lit 8 x (i + 8) 0x6b636f6c626c6c75 == 1 && rd x (i + 16) == 0 then 1 else 0
    if lit 8 x i 0x3d7362 == 1 || lit 8 x i 0x3d736269 == 1 || lit 8 x i 0x3d73626f == 1 || lit 8 x i 0x3d736263 == 1 || lit 8 x i 0x3d70696b73 == 1 || lit 8 x i 0x3d6b656573 == 1 || lit 8 x i 0x3d746e756f63 == 1 || lit 8 x i 0x3d766e6f63 == 1 || full == 1 then strange n x (argEnd (len' x) x i + 1) e else 1
-- the bit of the conversion of w characters at i
def word (x : List UInt8) (i w : UInt64) : UInt64 :=
  if w == 5 && lit 8 x i 0x657361636c == 1 then 1 else if w == 5 && lit 8 x i 0x6573616375 == 1 then 2 else if w == 4 && lit 8 x i 0x62617773 == 1 then 4 else if w == 4 && lit 8 x i 0x636e7973 == 1 then 8 else if w == 7 && lit 8 x i 0x726f7272656f6e == 1 then 16 else if w == 7 && lit 8 x i 0x636e7572746f6e == 1 then 32 else if w == 5 && lit 8 x i 0x6b636f6c62 == 1 then 64 else if w == 7 && lit 8 x i 0x6b636f6c626e75 == 1 then 128 else if w == 5 && lit 8 x i 0x6969637361 == 1 then 256 else if w == 6 && lit 8 x i 0x636964636265 == 1 then 512 else if w == 3 && lit 8 x i 0x6d6269 == 1 then 1024 else 2048
-- the words of conv= at i, up to the end of the argument; k: where the word under work starts
def flags : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, k, f => f
  | n + 1, x, i, k, f =>
    if rd x i == 0 then f ||| word x k (i - k) else
    if rd x i == 44 then flags n x (i + 1) (i + 1) (f ||| word x k (i - k)) else flags n x (i + 1) k f
structure Number where
  v : UInt64
  to : UInt64
-- a * b, and 2^40 if it is more
def times (a b : UInt64) : UInt64 := if b != 0 && 1099511627776 / b < a then 1099511627776 else a * b
def digitsAt : Nat → List UInt8 → UInt64 → UInt64 → Number
  | 0, x, i, w => { v := w, to := i }
  | n + 1, x, i, w =>
    if 48 ≤ rd x i && rd x i ≤ 57 then
      let u : UInt64 := w * 10 + (rd x i - 48)
      digitsAt n x (i + 1) (if 1099511627776 < u then 1099511627776 else u)
    else { v := w, to := i }
-- the product at i: numbers, each with k or b behind it or nothing, with x between; 2^63 if it is wrong
def product : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => 9223372036854775808
  | n + 1, x, i, a =>
    let d := digitsAt (len' x) x i 0
    if d.to == i then 9223372036854775808 else
    let s : UInt64 := rd x d.to
    let u : UInt64 := if s == 107 then 1024 else if s == 98 then 512 else 1
    let j : UInt64 := if u == 1 then d.to else d.to + 1
    let b : UInt64 := times a (times d.v u)
    if rd x j == 0 then b else if rd x j == 120 then product n x (j + 1) b else 9223372036854775808
-- the number of the operand at p, or d
def numberAt (x : List UInt8) (p d : UInt64) : UInt64 := if p == 0 then d else product (len' x) x p 1
-- a byte that is read: conv=ascii, then the case
def conv (f a : UInt64) : UInt64 :=
  let b : UInt64 := if f &&& 256 != 0 then ascOf a else a
  if f &&& 1 != 0 && 65 ≤ b && b ≤ 90 then b + 32 else if f &&& 2 != 0 && 97 ≤ b && b ≤ 122 then b - 32 else b
-- a byte that is written by conv=block: conv=ebcdic or ibm
def outOf (f b : UInt64) : UInt64 := if f &&& 1024 != 0 then ibmOf b else if f &&& 512 != 0 then ebcOf b else b
-- ascii asks for unblock, ebcdic and ibm for block
def implied (f : UInt64) : UInt64 := f ||| (if f &&& 256 != 0 then 128 else 0) ||| (if f &&& 1536 != 0 then 64 else 0)
-- the byte k of the block i .. j - 1, filled up with p
def byteOf (x : List UInt8) (i j k p : UInt64) : UInt64 := if k < j - i then rd x (i + k) else p
-- append the bytes k .. l - 1 of the block, converted; with swab in pairs, the second first
def piece : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, j, k, l, p, f, o => o
  | n + 1, x, i, j, k, l, p, f, o =>
    if !(k < l) then o else
    if f &&& 4 != 0 && k + 1 < l then
      piece n x i j (k + 2) l p f (put (put o (conv f (byteOf x i j (k + 1) p))) (conv f (byteOf x i j k p)))
    else piece n x i j (k + 1) l p f (put o (conv f (byteOf x i j k p)))
-- the input i .. e - 1 in blocks of b bytes, at most c of them
def blocks : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, b, c, f, o => o
  | n + 1, x, i, e, b, c, f, o =>
    if c == 0 || !(i < e) then o else
    let j : UInt64 := if e - i < b then e else i + b
    let l : UInt64 := if f &&& 8 != 0 then b else j - i
    let p : UInt64 := if f &&& 192 != 0 then 32 else 0
    blocks n x j e b (c - 1) f (piece 16777216 x i j 0 l p f o)
-- conv=block: the lines of y, each w bytes long; k bytes of the line are there
def toBlocks : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, y, i, w, k, f, o => o
  | n + 1, x, y, i, w, k, f, o =>
    if i < len y then
      (if rd y i == 10 then toBlocks n x y (i + 1) w 0 f (fill 16777216 x (if k < w then w - k else 0) (outOf f 32) o)
       else toBlocks n x y (i + 1) w (k + 1) f (if k < w then put o (outOf f (rd y i)) else o))
    else if 0 < k then fill 16777216 x (if k < w then w - k else 0) (outOf f 32) o else o
-- conv=unblock: y in records of w bytes; k bytes of the record are read, s blanks are held back
def toLines : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, y, i, w, k, s, o => o
  | n + 1, x, y, i, w, k, s, o =>
    if i < len y then
      let c : UInt64 := rd y i
      let u : UInt64 := if c == 32 then s + 1 else 0
      let o1 := if c == 32 then o else put (fill 16777216 x s 32 o) c
      if k + 1 == w then toLines n x y (i + 1) w 0 0 (put o1 10) else toLines n x y (i + 1) w (k + 1) u o1
    else if 0 < k then put o 10 else o
-- the lines of y from i on that are longer than w; k bytes of the line are there, t were counted
def cut : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, y, i, w, k, t => t
  | n + 1, x, y, i, w, k, t =>
    if i < len y then
      (if rd y i == 10 then cut n x y (i + 1) w 0 t else cut n x y (i + 1) w (k + 1) (if k == w then t + 1 else t))
    else t
-- the up to 8 characters packed in s, the first one lowest
def say : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else say n x (s >>> 8) (put o (s &&& 255))
-- `W+P records in` or out: a whole blocks and p partial ones
def records (x : List UInt8) (a p s : UInt64) (o : List UInt8) : List UInt8 :=
  let o := put (dec 20 x p (put (dec 20 x a o) 43)) 32
  say 8 x s (say 8 x 0x207364726f636572 o)
-- behind the output: a 0 byte, the report and the status. j bytes of input were read in blocks of b, h of output in blocks of w; t lines were cut
def report (x : List UInt8) (j b h w t : UInt64) (o : List UInt8) : List UInt8 :=
  let o := records x (j / b) (if j % b == 0 then 0 else 1) 0x0a6e69 (put o 0)
  let o := records x (h / w) (if h % w == 0 then 0 else 1) 0x0a74756f o
  if t == 0 then put o 0 else
  let o := say 8 x 0x657461636e757274 (put (dec 20 x t o) 32)
  let o := say 8 x 0x64726f6365722064 o
  let o := if t == 1 then o else put o 115
  put (put o 10) 0
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let a : UInt64 := if 0 < rd x 0 && isArg 8 x 1 0x2d2d == 1 then 4 else 1
  let bs : UInt64 := valueAt (len' x) x a e 0x3d7362 3 0
  let ib : UInt64 := numberAt x (valueAt (len' x) x a e 0x3d736269 4 0) 512
  let ob : UInt64 := numberAt x (valueAt (len' x) x a e 0x3d73626f 4 0) 512
  let cb : UInt64 := numberAt x (valueAt (len' x) x a e 0x3d736263 4 0) 0
  let s : UInt64 := numberAt x (valueAt (len' x) x a e 0x3d70696b73 5 0) 0
  let k : UInt64 := numberAt x (valueAt (len' x) x a e 0x3d6b656573 5 0) 0
  let c : UInt64 := numberAt x (valueAt (len' x) x a e 0x3d746e756f63 6 0) 1099511627776
  let v : UInt64 := valueAt (len' x) x a e 0x3d766e6f63 5 0
  let f : UInt64 := implied (if v == 0 then 0 else flags (len' x) x v v 0)
  let b : UInt64 := numberAt x bs ib
  let w : UInt64 := numberAt x bs ob
  if strange (len' x) x a e == 1 || ib == 0 || 16777216 < ib || ob == 0 || 16777216 < ob || b == 0 || 16777216 < b || w == 0 || 16777216 < w then put (put [] 0) 1 else
  if 16777216 < cb || 1099511627776 < s || 1099511627776 < k || 1099511627776 < c || 16777216 < times k w then put (put [] 0) 1 else
  if 2047 < f || f &&& 3 == 3 || f &&& 192 == 192 || f &&& 1536 == 1536 || f &&& 192 != 0 && cb == 0 then put (put [] 0) 1 else
  let i : UInt64 := if len x - e < s then len x else skipBytes e (len x) (s * b)
  let j : UInt64 := if (len x - i) / b < c then len x - i else c * b
  let z : UInt64 := times k w
  let o := fill 16777216 x z 0 []
  if f &&& 192 == 0 then
    let o := blocks (len' x) x i (len x) b c f o
    let h : UInt64 := len o - z
    report x j b h w 0 o
  else
  let y := blocks (len' x) x i (len x) b c f []
  let t : UInt64 := if f &&& 64 != 0 then cut 1099511627776 x y 0 cb 0 0 else 0
  let o := if f &&& 64 != 0 then toBlocks 1099511627776 x y 0 cb 0 f o else toLines 1099511627776 x y 0 cb 0 0 o
  let h : UInt64 := len o - z
  report x j b h w t o

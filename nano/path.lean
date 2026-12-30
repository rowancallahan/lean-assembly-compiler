-- SPDX-License-Identifier: GPL-2.0-only
-- path: what a path means: `1:/dir/a.txt`, a volume and a question for fat or dir. The number may be left out only if there is exactly one volume.
-- Input: how many volumes, up to 255; for each of the first 254, which have numbers, 15 bytes: 1 if its first sector could be read; how long its sectors are and how many it has, by the firmware (4 bytes each, low one first); the bytes 11, 12 and 32 to 35 of its first sector: the same two, as the disk itself says; then the path
-- Output: 0: it means nothing, or a volume that is not opened. 1, the volume from 0 on, 1 for a directory, how many names, each as 11 bytes ("A       TXT"). 2 and a text: the list of the volumes, for `/` if there is not exactly one that can be opened
-- lib: Print
-- stdin: yes
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
-- the first c in i .. e - 1, or e
def upto : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e => i
  | n + 1, x, c, i, e => if i < e then (if rd x i == c then i else upto n x c (i + 1) e) else i
-- 1 if `ls` shows this byte of a short name as it is, 0 if as a mark: `\x` and two digits. a .. z and " ' * . / : < > ? \ | are marks
def own (b : UInt64) : UInt64 :=
  if b ≤ 32 || 126 < b || (97 ≤ b && b ≤ 122) || b == 34 || b == 39 || b == 42 || b == 46 || b == 47 || b == 58 || b == 60 || b == 62 || b == 63 || b == 92 || b == 124 then 0 else 1
-- a mark, `\x9a`: the byte that `ls` shows so, from the three letters behind the \; or 256 and more
def digit (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 57 then c - 48 else if 97 ≤ c && c ≤ 102 then c - 87 else 256
def mark (c a b : UInt64) : UInt64 :=
  let k := digit a * 16 + digit b;
  if c == 120 && own k == 0 then k else 256
-- how many bytes the letters i .. e - 1 stand for, with a in front; 99 if `ls` shows one of them otherwise, or a \ begins no mark
def cnt : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a =>
    if i < e then
      (if rd x i == 92 then (if i + 3 < e && mark (rd x (i + 1)) (rd x (i + 2)) (rd x (i + 3)) < 256 then cnt n x (i + 4) e (a + 1) else 99)
       else if own (rd x i) == 1 || (97 ≤ rd x i && rd x i ≤ 122) then cnt n x (i + 1) e (a + 1) else 99)
    else a
-- 1 if i .. e - 1 is a name: up to 8 bytes, perhaps a dot and up to 3
def fine (x : List UInt8) (i e : UInt64) : UInt64 :=
  let d := upto (len' x) x 46 i e;
  if i < d && upto (len' x) x 46 (d + 1) e == (if d < e then e else d + 1) && cnt (len' x) x i d 0 < 9 && cnt (len' x) x (d + 1) e 0 < 4 then 1 else 0
-- how many names, divided by /, are in i .. e - 1; 0 if one of them is none
def names : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => 0
  | n + 1, x, i, e, a =>
    let j := upto (len' x) x 47 i e;
    if fine x i j == 1 then (if j < e then names n x (j + 1) e (a + 1) else a + 1) else 0
-- k bytes: what i .. e - 1 stands for, in capitals, then spaces
def caps : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | k + 1, x, i, e, o =>
    if i < e then
      (if rd x i == 92 then caps k x (i + 4) e (put o (mark (rd x (i + 1)) (rd x (i + 2)) (rd x (i + 3))))
       else caps k x (i + 1) e (if 97 ≤ rd x i && rd x i ≤ 122 then put o (rd x i - 32) else put o (rd x i)))
    else caps k x i e (put o 32)
def write : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o =>
    let j := upto (len' x) x 47 i e;
    let d := upto (len' x) x 46 i j;
    if j < e then write n x (j + 1) e (caps 3 x (d + 1) j (caps 8 x i d o)) else caps 3 x (d + 1) j (caps 8 x i d o)
-- where the 15 bytes of volume k are; behind the last one is the path
def at' (k : UInt64) : UInt64 := 1 + 15 * k
def top (x : List UInt8) : UInt64 := if 254 < rd x 0 then 254 else rd x 0
-- why the volume with the 15 bytes at p is not opened: 1 cannot be read, 2 other sectors, 3 it claims more than it has; 0: it is
def why (x : List UInt8) (p : UInt64) : UInt64 :=
  if rd x p == 0 then 1 else
  if l4 x (p + 1) == 512 && rd x (p + 9) == 0 && rd x (p + 10) == 2 then (if l4 x (p + 5) < l4 x (p + 11) then 3 else 0) else 2
-- up to 8 letters of s
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
-- `60 MiB`, or why not
def state (x : List UInt8) (p : UInt64) (o : List UInt8) : List UInt8 :=
  let r := why x p;
  if r == 0 then lit 8 x 0x42694d20 (dec 20 x (l4 x (p + 11) / 2048) o) else
  let q := lit 8 x 0x203a6465 (lit 8 x 0x6e65706f20746f6e o);
  if r == 1 then lit 8 x 0x64616572206562 (lit 8 x 0x20746f6e6e616320 (lit 8 x 0x726f746365732074 (lit 8 x 0x7372696620737469 q))) else
  if r == 2 then lit 8 x 0x676e (lit 8 x 0x6f6c207365747962 (lit 8 x 0x2032313520746f6e (lit 8 x 0x206572612073726f (lit 8 x 0x7463657320737469 q)))) else lit 8 x 0x7361 (lit 8 x 0x68207469206e6168 (lit 8 x 0x742073726f746365 (lit 8 x 0x732065726f6d2073 (lit 8 x 0x6d69616c63207469 q))))
-- the volumes from number k on: `1:/ 60 MiB`; are there more, without a number?
def list : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, o => o
  | n + 1, x, k, o =>
    if k < top x then list n x (k + 1) (put (state x (at' k) (put (put (put (dec 20 x (k + 1) o) 58) 47) 32)) 10) else
    if 254 < rd x 0 then lit 8 x 0x0a7265626d75 (lit 8 x 0x6e20612074756f68 (lit 8 x 0x746977202c73656d (lit 8 x 0x756c6f762065726f (put o 109)))) else o
-- `12:` at i, a number of up to 3 digits, the first not 0; without it 0. a: what stood before i
def number : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => 0
  | n + 1, x, i, a =>
    let b := rd x i;
    if b == 58 then a else
    if b < 48 || 57 < b || (a == 0 && b == 48) then 0 else number n x (i + 1) (10 * a + (b - 48))
-- how many bytes this is
def wide (k : UInt64) : UInt64 := if k == 0 then 0 else if k < 10 then 2 else if k < 100 then 3 else 4
def m (x : List UInt8) : List UInt8 :=
  let s := at' (top x);
  let e := len x;
  if s + 1 == e && rd x s == 47 && (rd x 0 != 1 || why x 1 != 0) then list 256 x 0 (put [] 2) else
  let k := number 4 x s 0;
  let p := s + wide k;
  let w : UInt64 := if k == 0 then (if rd x 0 == 1 then 1 else 0) else if k ≤ top x then k else 0;
  if w == 0 then put [] 0 else
  if why x (at' (w - 1)) != 0 then put [] 0 else
  if p < e then
    let i := if rd x p == 47 then p + 1 else p;
    if rd x (e - 1) == 47 then
      (if i < e - 1 then (let a := names (len' x) x i (e - 1) 0; if a == 0 then put [] 0 else write (len' x) x i (e - 1) (put (put (put (put [] 1) (w - 1)) 1) a))
       else put (put (put (put [] 1) (w - 1)) 1) 0)
    else (let a := names (len' x) x i e 0; if a == 0 then put [] 0 else write (len' x) x i e (put (put (put (put [] 1) (w - 1)) 0) a))
  else put [] 0

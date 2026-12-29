-- SPDX-License-Identifier: GPL-2.0-only
-- path: what a path means: `1:/dir/a.txt`, a volume and a question for fat or dir. The number may be left out only if there is exactly one volume.
-- Input: how many volumes, up to 9; for each the bytes 32 to 35 of its first sector: its size in sectors; the path
-- Output: 0: it means nothing. 1, the volume from 0 on, 1 for a directory, how many names, each as 11 bytes ("A       TXT"). 2 and a text: the list of the volumes, for `/` if there is not exactly one
-- lib: Print
-- stdin: yes
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
-- the first c in i .. e - 1, or e
def upto : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e => i
  | n + 1, x, c, i, e => if i < e then (if rd x i == c then i else upto n x c (i + 1) e) else i
-- 1 if all bytes are visible, and none is a \
def vis : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 1
  | n + 1, x, i, e => if i < e then (if 32 < rd x i && rd x i < 127 && rd x i != 92 then vis n x (i + 1) e else 0) else 1
-- 1 if i .. e - 1 is a name: up to 8 letters, perhaps a dot and up to 3
def fine (x : List UInt8) (i e : UInt64) : UInt64 :=
  let d := upto (len' x) x 46 i e;
  if i < d && d < i + 9 && e < d + 5 && upto (len' x) x 46 (d + 1) e == (if d < e then e else d + 1) then vis (len' x) x i e else 0
-- how many names, divided by /, are in i .. e - 1; 0 if one of them is none
def names : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => 0
  | n + 1, x, i, e, a =>
    let j := upto (len' x) x 47 i e;
    if fine x i j == 1 then (if j < e then names n x (j + 1) e (a + 1) else a + 1) else 0
-- k bytes: i .. e - 1 in capitals, then spaces
def caps : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | k + 1, x, i, e, o => if i < e then caps k x (i + 1) e (if 97 ≤ rd x i && rd x i ≤ 122 then put o (rd x i - 32) else put o (rd x i)) else caps k x i e (put o 32)
def write : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o =>
    let j := upto (len' x) x 47 i e;
    let d := upto (len' x) x 46 i j;
    if j < e then write n x (j + 1) e (caps 3 x (d + 1) j (caps 8 x i d o)) else caps 3 x (d + 1) j (caps 8 x i d o)
-- the volumes from number k on: `1:/ 60 MiB`
def list : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, o => o
  | n + 1, x, k, o =>
    if k < rd x 0 then list n x (k + 1) (put (put (put (put (put (dec 20 x (l4 x (1 + 4 * k) / 2048) (put (put (put (put o (49 + k)) 58) 47) 32)) 32) 77) 105) 66) 10) else o
def m (x : List UInt8) : List UInt8 :=
  let s := 1 + 4 * rd x 0;
  let e := len x;
  if s + 1 == e && rd x s == 47 && rd x 0 != 1 then list 255 x 0 (put [] 2) else
  let k : UInt64 := if rd x (s + 1) == 58 && 49 ≤ rd x s && rd x s ≤ 57 then rd x s - 48 else 0;
  let p := if k == 0 then s else s + 2;
  let w : UInt64 := if k == 0 then (if rd x 0 == 1 then 1 else 0) else if k ≤ rd x 0 then k else 0;
  if w == 0 then put [] 0 else
  if p < e then
    let i := if rd x p == 47 then p + 1 else p;
    if rd x (e - 1) == 47 then
      (if i < e - 1 then (let a := names (len' x) x i (e - 1) 0; if a == 0 then put [] 0 else write (len' x) x i (e - 1) (put (put (put (put [] 1) (w - 1)) 1) a))
       else put (put (put (put [] 1) (w - 1)) 1) 0)
    else (let a := names (len' x) x i e 0; if a == 0 then put [] 0 else write (len' x) x i e (put (put (put (put [] 1) (w - 1)) 0) a))
  else put [] 0

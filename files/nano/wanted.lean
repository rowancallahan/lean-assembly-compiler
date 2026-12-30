-- SPDX-License-Identifier: GPL-2.0-only
-- wanted: what was typed, and which operation it means (spec/Wanted.lean). It goes on from nano/path.lean, which stands in front of it, without its `m`.
-- Input: a byte for the command, then the words, a 0 behind each.
--   0 save   1 add   2 rm   3 mv   4 mkdir   5 rmdir   6 touch   7 cp, the second name   8 cat, one name   9 ls, one directory or none   10 cp, the first name
-- Output: a number of 4 bytes, how many bytes the names have, 4 bytes; the names: how many in one byte, 11 bytes each, for mv the new name behind them; then the content.
--   The number: 0 to 5 the operation, as in change.lean; 6 write, but the content is there already; 7 nothing is to be changed, only the names were asked for;
--   10 a name is missing, 11 this is no name, 12 mv to another directory, 13 more words than names, 14 more than 255 names. Then there are no names and no content
-- stdin: yes
def w4 (o : Bytes) (a : UInt64) : Bytes := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
-- a path is the word i .. j - 1: where its names begin, behind `1:` and a `/`; 0: another disk, or nothing is left. And where they end, in front of a `/`
def beg (x : List UInt8) (i j : UInt64) : UInt64 :=
  let k := number 4 x i 0;
  let p := if k == 0 then i else i + 2;
  if 1 < k || j ≤ p then 0 else if rd x p == 47 then p + 1 else p
def fin (x : List UInt8) (j : UInt64) : UInt64 := if rd x (j - 1) == 47 then j - 1 else j
-- how many names, 0 if it is no path to a name. f: 1 for a file, which has no / at the end
def count (x : List UInt8) (i j f : UInt64) : UInt64 :=
  let b := beg x i j;
  if b == 0 || fin x j ≤ b || (f == 1 && fin x j < j) then 0 else names (len' x) x b (fin x j) 0
-- the bytes i .. e - 1 of y
def copy : Nat → Bytes → UInt64 → UInt64 → Bytes → Bytes
  | 0, y, i, e, o => o
  | n + 1, y, i, e, o => if i < e then copy n y (i + 1) e (put o (rd y i)) else o
-- 1 if y and z are the same up to place e
def same' : Nat → Bytes → Bytes → UInt64 → UInt64 → UInt64
  | 0, y, z, i, e => 1
  | n + 1, y, z, i, e => if i < e then (if rd y i == rd z i then same' n y z (i + 1) e else 0) else 1
-- the content: a space for each 0, a new line for the last one
def line : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then line n x (i + 1) e (put o (if rd x i == 0 then (if i + 1 == e then 10 else 32) else rd x i)) else o
def no (r : UInt64) : Bytes := w4 (w4 [] r) 0
-- the head for a names, of them and n bytes more
def head (r a n : UInt64) : Bytes := put (w4 (w4 [] r) (1 + 11 * a + n)) a
-- one name, the word i .. j - 1
def one (x : List UInt8) (r f i j : UInt64) : List UInt8 :=
  let a := count x i j f;
  if a == 0 then no 11 else if 255 < a then no 14 else write (len' x) x (beg x i j) (fin x j) (head r a 0)
def two (x : List UInt8) (i j k l : UInt64) : List UInt8 :=
  let a := count x i j 0;
  let b := count x k l 0;
  if a == 0 then no 11 else if 255 < a then no 14 else if b == 0 then no 11 else if 255 < b then no 14 else if a != b then no 12 else
  let y := write (len' x) x (beg x i j) (fin x j) [];
  let z := write (len' x) x (beg x k l) (fin x l) [];
  if same' (len' y) y z 0 (11 * a - 11) == 0 then no 12 else copy (len' z) z (11 * a - 11) (len z) (copy (len' y) y 0 (len y) (head 3 a 11))
def m (x : List UInt8) : List UInt8 :=
  let e := len x;
  let c := rd x 0;
  let j := upto (len' x) x 0 1 e;
  let t := j + 1;
  if e ≤ 1 then (if c == 9 then head 7 0 0 else no 10) else
  if c ≤ 1 then (let o := one x c 1 1 j; if rd o 0 == c then line (len' x) x t e o else o) else
  if c == 10 then one x 7 1 1 j else
  if c == 3 || c == 7 then
    (if e ≤ t then no 10 else
     let l := upto (len' x) x 0 t e;
     if l + 1 < e then no 13 else if c == 3 then two x 1 j t l else one x 6 1 t l) else
  if t < e then no 13 else
  if c == 9 then (let b := beg x 1 j; if b == 0 then (if j == 3 && number 4 x 1 0 == 1 then head 7 0 0 else no 11) else if fin x j ≤ b then head 7 0 0 else one x 7 0 1 j) else
  one x (if c == 6 then 1 else if c == 8 then 7 else c) (if c == 4 || c == 5 then 0 else 1) 1 j

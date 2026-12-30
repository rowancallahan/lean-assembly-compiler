-- SPDX-License-Identifier: GPL-2.0-only
-- wanted: what was typed, and which operation it means (spec/Wanted.lean). A part of the program `change`: files/nano/build.sh puts pieces of nano/path.lean in front of it and change.lean behind it.
-- Input: a byte for the command, 16 and one of these numbers; then the words, a 0 behind each.
--   0 save   1 add   2 rm   3 mv   4 mkdir   5 rmdir   6 touch   7 cp, the second name   8 cat, one name   9 ls, one directory or none   10 cp, the first name
-- Output: a number of 4 bytes, how many bytes the names have, 4 bytes; the names: how many in one byte, 11 bytes each, for mv the new name behind them; then the content.
--   The number: 0 to 5 the operation, as in change.lean; 6 write, but the content is there already; 7 nothing is to be changed, only the names were asked for;
--   10 a name is missing, 11 this is no name, 12 mv to another directory, 13 more words than names, 14 more than 255 names. Then there are no names and no content
def fou (o : Bytes) (a : UInt64) : Bytes := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
-- a path is the word i .. j - 1: where its names begin, behind `1:` and a `/`; 0: another disk, or nothing is left. And where they end, in front of a `/`
def beg (x : List UInt8) (i j : UInt64) : UInt64 :=
  let k := number 4 x i 0;
  let p := if k == 0 then i else i + 2;
  if 1 < k || j ≤ p then 0 else if rd x p == 47 then p + 1 else p
def til (x : List UInt8) (j : UInt64) : UInt64 := if rd x (j - 1) == 47 then j - 1 else j
-- how many names, 0 if it is no path to a name. f: 1 for a file, which has no / at the end
def many (x : List UInt8) (i j f : UInt64) : UInt64 :=
  let b := beg x i j;
  if b == 0 || til x j ≤ b || (f == 1 && til x j < j) then 0 else names (len' x) x b (til x j) 0
-- the bytes i .. e - 1 of y
def cop : Nat → Bytes → UInt64 → UInt64 → Bytes → Bytes
  | 0, y, i, e, o => o
  | n + 1, y, i, e, o => if i < e then cop n y (i + 1) e (put o (rd y i)) else o
-- 1 if in y the bytes i .. e - 1 are the same as those d further on
def same' : Nat → Bytes → UInt64 → UInt64 → UInt64 → UInt64
  | 0, y, d, i, e => 1
  | n + 1, y, d, i, e => if i < e then (if rd y i == rd y (i + d) then same' n y d (i + 1) e else 0) else 1
-- the content: a space for each 0, a new line for the last one
def line : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then line n x (i + 1) e (put o (if rd x i == 0 then (if i + 1 == e then 10 else 32) else rd x i)) else o
def no (r : UInt64) : Bytes := fou (fou [] r) 0
-- the head for a names, of them and n bytes more
def head (r a n : UInt64) : Bytes := put (fou (fou [] r) (1 + 11 * a + n)) a
-- one name, the word i .. j - 1
def one (x : List UInt8) (r f i j : UInt64) : List UInt8 :=
  let a := many x i j f;
  if a == 0 then no 11 else if 255 < a then no 14 else write (len' x) x (beg x i j) (til x j) (head r a 0)
def two (x : List UInt8) (i j k l : UInt64) : List UInt8 :=
  let a := many x i j 0;
  let b := many x k l 0;
  if a == 0 then no 11 else if 255 < a then no 14 else if b == 0 then no 11 else if 255 < b then no 14 else if a != b then no 12 else
  let d := 11 * a;
  let y := write (len' x) x (beg x k l) (til x l) (write (len' x) x (beg x i j) (til x j) []);
  if same' (len' y) y d 0 (d - 11) == 0 then no 12 else cop (len' y) y (d + d - 11) (d + d) (cop (len' y) y 0 d (head 3 a 11))
def wanted (x : List UInt8) : List UInt8 :=
  let e := len x;
  let c := rd x 0 - 16;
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
  if c == 9 then (let b := beg x 1 j; if b == 0 then (if j == 3 && number 4 x 1 0 == 1 then head 7 0 0 else no 11) else if til x j ≤ b then head 7 0 0 else one x 7 0 1 j) else
  one x (if c == 6 then 1 else if c == 8 then 7 else c) (if c == 4 || c == 5 then 0 else 1) 1 j

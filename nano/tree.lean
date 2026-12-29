-- SPDX-License-Identifier: GPL-2.0-only
-- tree: one directory for `find`: its lines, as `ls` shows them, with the path in front of the names; and which directories are to be looked into later. Started again for each of these.
-- Input: 1, or 0: there is no text; how many directories may still come (2 bytes); room for how many bytes (3 bytes); paths, each with a newline behind it: this directory, and those that are to come; 0; the text of `ls`
-- Output: the paths that are to come, each with a newline; 0; the lines
-- stdin: yes
-- the first c in i .. e - 1, or e
def upto : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e => i
  | n + 1, x, c, i, e => if i < e then (if rd x i == c then i else upto n x c (i + 1) e) else i
def copy : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then copy n x (i + 1) e (put o (rd x i)) else o
-- up to 8 letters of s
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
/- ---- the line i .. j - 1; the path of the directory is 6 .. e - 1 -/
-- where the name begins
def nam (x : List UInt8) (i j : UInt64) : UInt64 := upto (len' x) x 32 i j + 1
-- where the name of a directory ends that is to be looked into; 0: it is none
def dir (x : List UInt8) (e i j : UInt64) : UInt64 :=
  let r := nam x i j;
  let k := upto (len' x) x 47 r j;
  if rd x i == 100 && e - 6 + (k - r) < 190 && upto (len' x) x 92 r k == k then k else 0
-- how long the new line is, with its newline
def size (x : List UInt8) (e i j : UInt64) : UInt64 :=
  if rd x (nam x i j) == 112 then j - i + (e - 6) + 2 else if rd x i == 100 && dir x e i j == 0 then j - i + (e - 6) + 17 else j - i + (e - 6) + 1
def line (x : List UInt8) (e i j : UInt64) (o : List UInt8) : List UInt8 :=
  if rd x (nam x i j) == 112 then put (copy (len' x) x i j (put (copy (len' x) x 6 e o) 32)) 10 else
  let q := copy (len' x) x (nam x i j) j (copy (len' x) x 6 e (copy (len' x) x i (nam x i j) o));
  if rd x i == 100 && dir x e i j == 0 then put (lit 8 x 0x6f746e692064656b (lit 8 x 0x6f6f6c20746f6e20 q)) 10 else put q 10
/- ---- all lines from i on -/
def sum : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, e, i, s => s
  | n + 1, x, e, i, s => if i < len x then (let j := upto (len' x) x 10 i (len x); sum n x e (j + 1) (s + size x e i j)) else s
-- 1 if there is a directory to be looked into
def any : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, e, i => 0
  | n + 1, x, e, i => if i < len x then (let j := upto (len' x) x 10 i (len x); if dir x e i j == 0 then any n x e (j + 1) else 1) else 0
def dirs : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, e, i, o => o
  | n + 1, x, e, i, o =>
    if i < len x then
      let j := upto (len' x) x 10 i (len x);
      if dir x e i j == 0 then dirs n x e (j + 1) o else dirs n x e (j + 1) (put (put (copy (len' x) x (nam x i j) (dir x e i j) (copy (len' x) x 6 e o)) 47) 10)
    else o
-- as many lines as there is room for
def lines : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, e, i, r, o => o
  | n + 1, x, e, i, r, o =>
    if i < len x then
      let j := upto (len' x) x 10 i (len x);
      if size x e i j ≤ r then lines n x e (j + 1) (r - size x e i j) (line x e i j o) else o
    else o
def stop (x : List UInt8) (o : List UInt8) : List UInt8 := put (lit 8 x 0x73 (lit 8 x 0x6569726f74636572 (lit 8 x 0x6964203030303120 (lit 8 x 0x726f202c73657479 (lit 8 x 0x6220303030303035 (lit 8 x 0x206e616874206572 (lit 8 x 0x6f6d203a65726568 (lit 8 x 0x20646570706f7473 o)))))))) 10
-- there is no text for this directory
def lost (x : List UInt8) (e : UInt64) (o : List UInt8) : List UInt8 := put (lit 8 x 0x676e6f6c20 (lit 8 x 0x6f6f742073656b61 (lit 8 x 0x7420726f202c6465 (lit 8 x 0x6e65706f20656220 (lit 8 x 0x746f6e6e6163203a (lit 8 x 0x6f746e692064656b (lit 8 x 0x6f6f6c20746f6e20 (copy (len' x) x 6 e o)))))))) 10
def m (x : List UInt8) : List UInt8 :=
  let e := upto (len' x) x 10 6 (len x);
  let f := upto (len' x) x 0 e (len x);
  let left := rd x 1 * 256 + rd x 2;
  let room := rd x 3 * 65536 + rd x 4 * 256 + rd x 5;
  if rd x 0 == 0 then
    if e - 6 + 54 ≤ room then
      (if 0 < left || e + 1 == f then lost x e (put (copy (len' x) x (e + 1) f []) 0) else stop x (lost x e (put [] 0)))
    else stop x (put [] 0)
  else
    if sum (len' x) x e (f + 1) 0 ≤ room && (0 < left || e + 1 == f && any (len' x) x e (f + 1) == 0) then
      lines (len' x) x e (f + 1) room (put (dirs (len' x) x e (f + 1) (copy (len' x) x (e + 1) f [])) 0)
    else stop x (lines (len' x) x e (f + 1) room (put [] 0))

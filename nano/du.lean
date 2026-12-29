-- SPDX-License-Identifier: GPL-2.0-only
-- du < LIST: the sum of the sizes in a list of `ls` or `find`
-- lib: Text Print
-- stdin: yes
-- args: count
-- status: first
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
def bytes (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x206e (lit 8 x 0x6920736574796220 o)
def files (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x202c73656c696620 o
def dirs (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x73656972 (lit 8 x 0x6f74636572696420 o)
def more (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x646e696620 (lit 8 x 0x656573202c73656e (lit 8 x 0x696c2065726f6d20 o))
-- 1 if the letters s stand at p, up to e
def here : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, e, s => 1
  | n + 1, x, p, e, s => if s == 0 then 1 else if p < e && rd x p == s &&& 255 then here n x (p + 1) e (s >>> 8) else 0
def digits : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && 48 ≤ rd x i && rd x i ≤ 57 then digits n x (i + 1) e else i
def number : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then number n x (i + 1) e (a * 10 + (rd x i - 48)) else a
-- the line i .. e - 1 is one of a directory that leads back: `/\x2e/ not looked into` or `/\x2e\x2e/ not looked into` at its end
def back (x : List UInt8) (i e : UInt64) : UInt64 :=
  if i + 22 ≤ e && here 8 x (e - 22) e 0x6e202f6532785c2f == 1 && here 8 x (e - 14) e 0x656b6f6f6c20746f == 1 && here 8 x (e - 6) e 0x6f746e692064 == 1 then 1 else
  if i + 26 ≤ e && here 8 x (e - 26) e 0x785c6532785c2f == 1 && here 8 x (e - 19) e 0x20746f6e202f6532 == 1 && here 8 x (e - 11) e 0x692064656b6f6f6c == 1 && here 8 x (e - 3) e 0x6f746e == 1 then 1 else 0
-- what the line i .. e - 1 is: 1 a file, its digits end at p; 2 nothing to count, 3 a directory, 4 another one
def kind (x : List UInt8) (i e p : UInt64) : UInt64 :=
  if i < p && p ≤ i + 10 && p < e && rd x p == 32 then 1 else if i == e || back x i e == 1 then 2 else
  if here 8 x i e 0x20726964 == 1 && !(i + 4 ≤ e && here 8 x (e - 4) e 0x6f746e69 == 1) then 3 else 4
def say (x : List UInt8) (b f d r : UInt64) : List UInt8 :=
  let o := dirs x (dec 20 x d (files x (dec 20 x f (bytes x (dec 20 x b (put [] 0))))));
  put (if r == 0 then o else more x (dec 20 x r (put (put o 59) 32))) 10
-- bytes, files, directories, other lines so far
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8
  | 0, x, i, e, b, f, d, r => say x b f d r
  | n + 1, x, i, e, b, f, d, r =>
    if i < e then
      let j := lineEnd (len' x) x i e;
      let p := digits (len' x) x i j;
      let k := kind x i j p;
      go n x (nextLine j e) e (if k == 1 then b + number 10 x i p 0 else b) (if k == 1 then f + 1 else f) (if k == 3 then d + 1 else d) (if k == 4 then r + 1 else r)
    else say x b f d r
def m (x : List UInt8) : List UInt8 := if rd x 0 != 0 then put [] 1 else go (len' x) x 1 (len x) 0 0 0 0

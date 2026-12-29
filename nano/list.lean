-- SPDX-License-Identifier: GPL-2.0-only
-- list: the entries of a directory, 32 bytes each, as text: `1234 NAME.TXT` or `dir NAME/`, and ` long name` behind it if there is one, which is not shown. At the end: how many pieces of long names belong to no entry
-- lib: Print
-- stdin: yes
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
def hexd (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
-- a byte of a name: visible, and not one of . / \ a .. z: itself; else \x and two digits
def chr (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 :=
  if 32 < b && b < 127 && b != 46 && b != 47 && b != 92 && (b < 97 || 122 < b) then put o b else put (put (put (put o 92) 120) (hexd (b >>> 4))) (hexd (b &&& 15))
-- where the spaces at the end of i .. e - 1 begin
def las : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, t => t
  | n + 1, x, i, e, t => if i < e then las n x (i + 1) e (if rd x i == 32 then t else i + 1) else t
def nam : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then nam n x (i + 1) e (chr x (rd x i) o) else o
-- the name at p: up to 8 bytes, a dot, up to 3
def full (x : List UInt8) (p : UInt64) (o : List UInt8) : List UInt8 :=
  let e := las 3 x (p + 8) (p + 11) (p + 8);
  let q := nam 8 x p (las 8 x p (p + 8) p) o;
  if p + 8 < e then nam 3 x (p + 8) e (put q 46) else q
-- the sum of the 11 bytes of a short name that its long name carries
def sum : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, s => s
  | n + 1, x, p, s => sum n x (p + 1) (((s >>> 1) + (s &&& 1) * 128 + rd x p) &&& 255)
-- up to 8 letters of s
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
-- the line of the entry at p; y is 1 if it has a long name
def ent (x : List UInt8) (p y : UInt64) (o : List UInt8) : List UInt8 :=
  let q := if rd x (p + 11) &&& 16 == 0 then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47;
  if y == 1 then put (lit 8 x 0x656d61 (lit 8 x 0x6e20676e6f6c20 q)) 10 else put q 10
-- from the entry at p on; h pieces of a long name stand in front of it, with the sum k; u belong to nothing
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, h, k, u, o => o
  | n + 1, x, p, h, k, u, o =>
    if p < len x then
      (if rd x p == 0xE5 then go n x (p + 32) 0 0 (u + h) o else
       if rd x (p + 11) &&& 63 == 15 then
         (if h == 0 || rd x (p + 13) == k then go n x (p + 32) (h + 1) (rd x (p + 13)) u o else go n x (p + 32) 1 (rd x (p + 13)) (u + h) o)
       else if rd x (p + 11) &&& 8 == 0 then
         (if h != 0 && sum 11 x p 0 == k then go n x (p + 32) 0 0 u (ent x p 1 o) else go n x (p + 32) 0 0 (u + h) (ent x p 0 o))
       else go n x (p + 32) 0 0 (u + h) o)
    else if u + h == 0 then o else put (lit 8 x 0x676e6968746f6e (lit 8 x 0x206f7420676e6f6c (lit 8 x 0x65622073656d616e (lit 8 x 0x20676e6f6c20666f (lit 8 x 0x2073656365697020 (dec 20 x (u + h) o)))))) 10
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 0 0 0 []

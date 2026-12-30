-- SPDX-License-Identifier: GPL-2.0-only
-- list: the entries of a directory, 32 bytes each, as text: `1234 NAME.TXT` or `dir NAME/`, and behind it ` long 'Name.txt'` or ` long name damaged` if pieces of a long name stand in front. At the end: how many pieces belong to no entry
-- If the text gets longer than 900000 bytes, it ends somewhere behind them: `drive` says then that it is too long. `z` counts for this
-- lib: Print
-- stdin: yes
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
def hexd (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
-- 1 if `ls` shows this byte of a short name as it is, 0 if as a mark: `\x` and two digits. a .. z and " ' * . / : < > ? \ | are marks
def own (b : UInt64) : UInt64 :=
  if b ≤ 32 || 126 < b || (97 ≤ b && b ≤ 122) || b == 34 || b == 39 || b == 42 || b == 46 || b == 47 || b == 58 || b == 60 || b == 62 || b == 63 || b == 92 || b == 124 then 0 else 1
-- a byte of a name: visible, and not one of . / \ a .. z: itself; else \x and two digits
def chr (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 :=
  if own b == 1 then put o b else put (put (put (put o 92) 120) (hexd (b >>> 4))) (hexd (b &&& 15))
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
  let q := nam 8 x p (las 8 x p (p + 8) (p + 1)) o;
  if p + 8 < e then nam 3 x (p + 8) e (put q 46) else q
-- the sum of the 11 bytes of a short name that its long name carries
def sum : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, s => s
  | n + 1, x, p, s => sum n x (p + 1) (((s >>> 1) + (s &&& 1) * 128 + rd x p) &&& 255)
-- up to 8 letters of s
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
/- ---- the long name: h pieces in front of p. The piece with number 1 is the nearest; characters are counted from 0 -/
def off (i : UInt64) : UInt64 := if i < 5 then i * 2 + 1 else if i < 11 then i * 2 + 4 else i * 2 + 6
def un (x : List UInt8) (p c : UInt64) : UInt64 :=
  let a := p - (c / 13 + 1) * 32 + off (c - c / 13 * 13);
  rd x a + rd x (a + 1) * 256
-- 1 if the numbers from j + 1 to h are right
def nums : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, h, j => 1
  | n + 1, x, p, h, j => if j < h then (if rd x (p - (j + 1) * 32) == (if j + 1 == h then j + 65 else j + 1) then nums n x p h (j + 1) else 0) else 1
-- the first 0 from c on, or e
def zero : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, c, e => c
  | n + 1, x, p, c, e => if c < e then (if un x p c == 0 then c else zero n x p (c + 1) e) else c
-- 1 if from c on there is only filling
def fil : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, c, e => 1
  | n + 1, x, p, c, e => if c < e then (if un x p c == 65535 then fil n x p (c + 1) e else 0) else 1
-- how long the name is; 0: damaged, or there is none
def long (x : List UInt8) (p h : UInt64) : UInt64 :=
  if h == 0 || 20 < h then 0 else if nums 20 x p h 0 == 0 then 0 else
  let l := zero 260 x p 0 (h * 13);
  if (h - 1) * 13 < l && l < 256 && fil 260 x p (l + 1) (h * 13) == 1 then l else 0
def uch (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 :=
  if 31 < c && c < 127 && c != 39 && c != 47 && c != 92 then put o c else
  put (put (put (put (put (put o 92) 117) (hexd (c >>> 12))) (hexd ((c >>> 8) &&& 15))) (hexd ((c >>> 4) &&& 15))) (hexd (c &&& 15))
def lon : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, c, e, o => o
  | n + 1, x, p, c, e, o => if c < e then lon n x p (c + 1) e (uch x (un x p c) o) else o
/- ---- how many bytes: the same walks -/
def namS : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, s => s
  | n + 1, x, i, e, s => if i < e then namS n x (i + 1) e (s + (if own (rd x i) == 1 then 1 else 4)) else s
def fullS (x : List UInt8) (p : UInt64) : UInt64 :=
  let e := las 3 x (p + 8) (p + 11) (p + 8);
  let q := namS 8 x p (las 8 x p (p + 8) (p + 1)) 0;
  if p + 8 < e then namS 3 x (p + 8) e (q + 1) else q
def lonS : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, c, e, s => s
  | n + 1, x, p, c, e, s => if c < e then lonS n x p (c + 1) e (s + (if 31 < un x p c && un x p c < 127 && un x p c != 39 && un x p c != 47 && un x p c != 92 then 1 else 6)) else s
def siz (x : List UInt8) (p h l : UInt64) : UInt64 :=
  let q := fullS x p + (if rd x (p + 11) &&& 16 == 0 then digitCount 20 (l4 x (p + 28)) + 1 else 5);
  if h == 0 then q + 1 else if l == 0 then q + 19 else lonS 255 x p 0 l (q + 9)
-- the line of the entry at p with h pieces of a long name in front, which has l characters
def ent (x : List UInt8) (p h l : UInt64) (o : List UInt8) : List UInt8 :=
  let q := if rd x (p + 11) &&& 16 == 0 then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47;
  if h == 0 then put q 10 else
  if l == 0 then put (lit 8 x 0x6465 (lit 8 x 0x67616d616420656d (lit 8 x 0x616e20676e6f6c20 q))) 10 else
  put (put (lon 255 x p 0 l (lit 8 x 0x2720676e6f6c20 q)) 39) 10
-- from the entry at p on; h pieces of a long name stand in front of it, with the sum k; u belong to nothing; z bytes are written
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, h, k, u, z, o => o
  | n + 1, x, p, h, k, u, z, o =>
    if 900000 < z then o else
    if p < len x then
      (if rd x p == 0xE5 then go n x (p + 32) 0 0 (u + h) z o else
       if rd x (p + 11) &&& 63 == 15 then
         (if h == 0 || rd x (p + 13) == k then go n x (p + 32) (h + 1) (rd x (p + 13)) u z o else go n x (p + 32) 1 (rd x (p + 13)) (u + h) z o)
       else if rd x (p + 11) &&& 8 == 0 then
         (if h == 0 || sum 11 x p 0 == k then go n x (p + 32) 0 0 u (z + siz x p h (long x p h)) (ent x p h (long x p h) o) else go n x (p + 32) 0 0 (u + h) (z + siz x p 0 0) (ent x p 0 0 o))
       else go n x (p + 32) 0 0 (u + h) z o)
    else if u + h == 0 then o else put (lit 8 x 0x676e6968746f6e (lit 8 x 0x206f7420676e6f6c (lit 8 x 0x65622073656d616e (lit 8 x 0x20676e6f6c20666f (lit 8 x 0x2073656365697020 (dec 20 x (u + h) o)))))) 10
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 0 0 0 0 []

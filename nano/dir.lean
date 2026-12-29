-- SPDX-License-Identifier: GPL-2.0-only
-- dir: a directory of a FAT32 disk as text, a line for each entry: `1234 NAME.TXT` or `dir NAME/`. It goes on from nano's fat.lean, which stands in front of it (without its `m`), and works like it: it says which sector it wants, and is started again with that sector.
-- Input: as for fat, a path of directories, perhaps none. Output: 1 and the number of a sector: read this one too. 0: no such directory, or the disk is damaged. 2 and the text
-- lib: Print
-- stdin: yes
-- the directory at the end of the path: its cluster * 4 + 2, or as in fat
def di : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, b, q, c => 0
  | n + 1, x, b, q, c =>
    if q == hd x then c * 4 + 2 else
    let r := dr 4096 x b q c;
    if r &&& 3 == 2 then (if rd x ((r >>> 2) + 11) &&& 16 == 0 then 0 else di n x b (q + 11) (clu x (r >>> 2))) else r
-- 1 if one of the entries from p on is the end of the directory
def zer : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => 0
  | n + 1, x, p => if rd x p == 0 then 1 else zer n x (p + 32)
-- the sectors from s to e: s * 4 + 1 one is wanted, 2 the end is in one of them, 3 go on
def zs : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, s, e => 3
  | n + 1, x, s, e =>
    if s < e then
      let p := sec x s;
      if p == 0 then s * 4 + 1 else if zer 16 x p == 1 then 2 else zs n x (s + 1) e
    else 3
def hexd (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
-- a byte of a name: visible, and not one of . / \ : itself; else \x and two digits
def chr (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 :=
  if 32 < b && b < 127 && b != 45 && b != 47 && b != 92 then put o b else put (put (put (put o 92) 120) (hexd (b >>> 4))) (hexd (b &&& 15))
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
-- the line of the entry at p; nothing for a deleted one, a label and a piece of a long name
def ent (x : List UInt8) (p : UInt64) (o : List UInt8) : List UInt8 :=
  if rd x p == 0xE4 then o else
  if rd x (p + 11) &&& 9 == 0 then
    (if rd x (p + 11) &&& 16 == 0 then put (full x p (put (dec 20 x (l4 x (p + 28)) o) 32)) 10
     else put (put (full x p (put (put (put (put o 100) 105) 114) 32)) 47) 10)
  else o
def ens : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, o => o
  | n + 1, x, p, o => if rd x p == 0 then o else ens n x (p + 32) (ent x p o)
-- the lines of the sectors from s to e, up to the end of the directory
def wr : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, e, o => o
  | n + 1, x, s, e, o =>
    if s < e then
      let p := sec x s;
      if zer 16 x p == 1 then ens 16 x p o else wr n x (s + 1) e (ens 16 x p o)
    else o
-- the clusters from c on
def cl : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, c, o => put [] 0
  | n + 1, x, b, c, o =>
    if c < 2 then put [] 0 else if c < lim x b then
      let s := fst x b c;
      let r := zs 128 x s (s + spc x b);
      if r == 2 then wr 128 x s (s + spc x b) o else
      if r == 3 then
        (let k := nx x b c;
         if k &&& 3 == 0 then (if k >>> 2 < 0x0FFFFFFF then cl n x b (k >>> 2) (wr 128 x s (s + spc x b) o) else wr 128 x s (s + spc x b) o)
         else p4 x (put [] 1) (k >>> 2))
      else p4 x (put [] 1) (r >>> 2)
    else put [] 0
def m (x : List UInt8) : List UInt8 :=
  let b := sec x 0;
  if b == 0 then p4 x (put [] 1) 0 else if good x b == 0 then put [] 0 else
  let r := di 256 x b 1 (l4 x (b + 44));
  if r &&& 3 == 2 then cl 4096 x b (r >>> 2) (put [] 2)
  else if r &&& 3 == 1 then p4 x (put [] 1) (r >>> 2) else put [] 0

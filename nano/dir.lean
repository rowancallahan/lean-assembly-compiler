-- SPDX-License-Identifier: GPL-2.0-only
-- dir: the entries of a directory of a FAT32 disk, 32 bytes each, up to its end; list.lean makes a text of them. It goes on from nano's fat.lean, which stands in front of it (without its `m`), and works like it: it says which sector it wants, and is started again with that sector.
-- Input: as for fat, a path of directories, perhaps none. Output: 1 and the number of a sector: read this one too. 0: no such directory, or the disk is damaged. 2 and the entries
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
-- the 32 bytes of an entry
def ent : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, o => o
  | n + 1, x, p, o => ent n x (p + 1) (put o (rd x p))
def ens : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, o => o
  | n + 1, x, p, o => if rd x p == 0 then o else ens n x (p + 32) (ent 32 x p o)
-- the entries of the sectors from s to e, up to the end of the directory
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
         if k &&& 3 == 0 then (if k >>> 2 < 0x0FFFFFF8 then cl n x b (k >>> 2) (wr 128 x s (s + spc x b) o) else wr 128 x s (s + spc x b) o)
         else p4 x (put [] 1) (k >>> 2))
      else p4 x (put [] 1) (r >>> 2)
    else put [] 0
-- the same walk without writing: 2 it comes to an end, s * 4 + 1 sector s is wanted, 0 damaged. A chain that ends has no cluster twice, so what `cl` writes is not longer than the input; a loop would fill the list, and stop the machine
def dry : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, b, c => 0
  | n + 1, x, b, c =>
    if c < 2 then 0 else if c < lim x b then
      let s := fst x b c;
      let r := zs 128 x s (s + spc x b);
      if r == 2 then 2 else
      if r == 3 then
        (let k := nx x b c;
         if k &&& 3 == 0 then (if k >>> 2 < 0x0FFFFFF8 then dry n x b (k >>> 2) else 2) else k)
      else r
    else 0
def m (x : List UInt8) : List UInt8 :=
  let b := sec x 0;
  if b == 0 then p4 x (put [] 1) 0 else if good x b == 0 then put [] 0 else
  let r := di 256 x b 1 (l4 x (b + 44));
  if r &&& 3 == 2 then
    (let t := dry 4096 x b (r >>> 2);
     if t == 2 then cl 4096 x b (r >>> 2) (put [] 2) else if t &&& 3 == 1 then p4 x (put [] 1) (t >>> 2) else put [] 0)
  else if r &&& 3 == 1 then p4 x (put [] 1) (r >>> 2) else put [] 0

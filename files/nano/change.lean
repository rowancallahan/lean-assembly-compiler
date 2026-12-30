-- SPDX-License-Identifier: GPL-2.0-only
-- change: one operation on the files of a workspace. The orders are those of files/Change.lean. It touches no disk: it is started in rounds, and whoever starts it does what the records say.
-- Input: the state, then the sectors that were asked for, 512 bytes each. The first state: 64 numbers of 4 bytes, all 0 but 1 the sectors of the workspace, 2 the length of the content, 3 how many names the path has, 47 the operation: 0 write, 1 append, 2 delete, 3 rename, 4 mkdir, 5 rmdir, 6 read: nothing changes, it gives the content of the file; then the names, 11 bytes each, for rename also the new one
-- Output: 4 bytes: the length of the state; the state; records of 16 bytes, numbers a b c k: 1 read sector a   2 write sector a, its 512 bytes follow   3 write sector a from byte b on of the content, zeros behind its end   4 flush   6 write sector a: the first c bytes of sector b, then the content from its beginning, then zeros   5 the end: a is 0, or why not: 1 damaged 2 twice 3 illegal 4 full 5 crowded 6 tooLong   7 sector a goes behind what is there of the content   8 the end of a read: of the content only the first a bytes are the file
-- The state: 64 numbers, the names, the clusters that are read (+ 2^31: a directory begins), a byte for each cluster (0 not used, 1 used, 2 a directory to look at), the table
-- Numbers: 0 what came: 0 nothing, 1 the first sector, 2 the table, 3 directories of the whole tree, 4 the directory of the path, 5 the last sectors, 6 the directory that shall go. 1 to 3 see above
--   4 sectors in a cluster, 5 first sector of the table, 6 how many tables, 7 how long, 8 first sector of the clusters, 9 clusters end below this, 10 the root, 11 sectors of the table that we have
--   12 the next cluster of this directory + 1, or 0; 13 its end was seen, 14 its clusters so far, 15 how many are read, 16 which name
--   the name that is looked for: 18 how often, 19 sector and 20 place of its entry, 21 its cluster, 22 size, 23 mark
--   free places: 24 is there one behind no long name that would fit? 25 sector, 26 place, 27 is it the end? 28 to 31: any one. 32 was the end seen, 33 the place behind it: is there one? 34 sector, 35 place, 36 its first byte
--   37 how many places, 38 the last one is a piece of a long name that would fit, 39 the last cluster, 40 damaged, 41 sector with the count of free clusters, 42 sum of the name, 43 no directory to look at below this
--   48 how many pieces of its long name are directly in front of a place, 49 the same for the entry that was found; 50 the sector that is looked at, 51 and 52 the two before it in this directory, 53 and 54 the same for the entry
--   55 rename: how often is the new name there? 56 rmdir: 1 if something is in it, 57 the cluster of the directory that was read last, 0 for the root
--   only in the last round: 44 clusters taken, 45 the one of the directory
-- stdin: yes
def l2 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256
def l4 (x : List UInt8) (p : UInt64) : UInt64 := l2 x p + l2 x (p + 2) * 65536
def w4 (o : Bytes) (a : UInt64) : Bytes := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
def rcd (o : Bytes) (k a b : UInt64) : Bytes := w4 (w4 (w4 (w4 o a) b) 0) k
def stop (r : UInt64) : Bytes := rcd (w4 [] 0) 5 r 0
-- number i of the state; where things lie in the input
def g (x : List UInt8) (i : UInt64) : UInt64 := l4 x (4 * i)
def nam (x : List UInt8) : UInt64 := 256 + 11 * g x 3
def bat (x : List UInt8) : UInt64 := nam x + (if g x 47 == 3 then 11 else 0)
def mAP (x : List UInt8) : UInt64 := bat x + 4 * g x 15
def tAB (x : List UInt8) : UInt64 := mAP x + (if g x 0 == 2 then 0 else g x 9)
def ans (x : List UInt8) : UInt64 := tAB x + 512 * g x 11
-- the cluster after c; f is where the table lies
def nx (x : List UInt8) (f c : UInt64) : UInt64 := l4 x (f + 4 * c) &&& 0x0FFFFFFF
/- ---- the state in a buffer: the 64 numbers, then a word for each cluster, then the clusters to read -/
def nums : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b => nums n x (i + 1) (bpush b (g x i))
def marks : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, p, e, b => b
  | n + 1, x, p, e, b => if p < e then marks n x (p + 1) e (bpush b (rd x p)) else b
def zeros : Nat → UInt64 → Buf → Buf
  | 0, k, b => b
  | n + 1, k, b => if k == 0 then b else zeros n (k - 1) (bpush b 0)
def load (x : List UInt8) : Buf := marks 65536 x (mAP x) (mAP x + g x 9) (nums 64 x 0 bnew)
/- ---- the state goes out -/
def copy : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, p, e, o => o
  | n + 1, x, p, e, o => if p < e then copy n x (p + 1) e (put o (rd x p)) else o
def cells : Nat → UInt64 → Buf → Bytes → Bytes
  | 0, i, b, o => o
  | n + 1, i, b, o => cells n (i + 1) b (w4 o (bget b i))
-- from i on, before e
def words : Nat → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, i, e, b, o => o
  | n + 1, i, e, b, o => if i < e then words n (i + 1) e b (w4 o (bget b i)) else o
def byts : Nat → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, i, e, b, o => o
  | n + 1, i, e, b, o => if i < e then byts n (i + 1) e b (put o (bget b i)) else o
-- records: read k sectors from s on
def rds : Nat → UInt64 → UInt64 → Bytes → Bytes
  | 0, s, k, o => o
  | n + 1, s, k, o => if k == 0 then o else rds n (s + 1) (k - 1) (rcd o 1 s 0)
-- records for the clusters in the buffer from i on
def rcs : Nat → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, i, e, b, o => o
  | n + 1, i, e, b, o => if i < e then rcs n (i + 1) e b (rds 128 (bget b 8 + ((bget b i &&& 0x7FFFFFFF) - 2) * bget b 4) (bget b 4) o) else o
-- the state for the next round and its records; l: how many clusters are read. For the last round none, and four sectors
def out (x : List UInt8) (l : UInt64) (b : Buf) : Bytes :=
  let e := 64 + bget b 9;
  let f := tAB x;
  let o := w4 [] (bat x + 4 * l + bget b 9 + 512 * bget b 11);
  let p := byts 65536 64 e b (words 1024 e (e + l) b (copy 4096 x 256 (bat x) (cells 64 0 b o)));
  let q := copy (len' x) x f (f + 512 * bget b 11) p;
  if bget b 0 == 5 then rcd (rcd (rcd (rcd q 1 (bget b 19) 0) 1 (bget b 34) 0) 1 (bget b 41) 0) 1 (bget b 54) 0 else rcs 1024 e (e + l) b q
/- ---- the whole tree: is a cluster used twice? -/
def bad (b : Buf) : Buf := bset b 40 1
-- a directory begins at c: to be looked at later
def dir (c : UInt64) (b : Buf) : Buf :=
  if 2 ≤ c && c < bget b 9 && bget b (64 + c) == 0 then (if c < bget b 43 then bset (bset b (64 + c) 2) 43 c else bset b (64 + c) 2) else bad b
-- k clusters of a file from c on, and then its end
def file : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, c, k, b => bad b
  | n + 1, x, f, c, k, b =>
    if k == 0 then (if c < 0x0FFFFFF8 then bad b else b) else
    if 2 ≤ c && c < bget b 9 && bget b (64 + c) == 0 then file n x f (nx x f c) (k - 1) (bset b (64 + c) 1) else bad b
-- 1 if the 11 bytes at p are `.` or `..`
def blank : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => 1
  | n + 1, x, p => if rd x p == 32 then blank n x (p + 1) else 0
def dot (x : List UInt8) (p : UInt64) : UInt64 := if rd x p == 46 then (if rd x (p + 1) == 46 || rd x (p + 1) == 32 then blank 9 x (p + 2) else 0) else 0
def clu (x : List UInt8) (p : UInt64) : UInt64 := l2 x (p + 26) + l2 x (p + 20) * 65536
-- how many clusters z bytes need; s: sectors in one
def need (z s : UInt64) : UInt64 := (z + s * 512 - 1) / (s * 512)
def entry (x : List UInt8) (f p : UInt64) (b : Buf) : Buf :=
  if rd x p == 0xE5 || rd x (p + 11) &&& 8 != 0 then b else if dot x p == 1 then b else
  if rd x (p + 11) &&& 16 != 0 then dir (clu x p) b else
  if l4 x (p + 28) == 0 then (if clu x p == 0 then b else bad b) else
  let k := need (l4 x (p + 28)) (bget b 4);
  file 65537 x f (clu x p) k b
def ents : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, p, e, b => b
  | n + 1, x, f, p, e, b => if p < e then (if rd x p == 0 then bset b 13 1 else ents n x f (p + 32) e (entry x f p b)) else b
-- the clusters that were read: i of them are done
def seen : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, i, z, b => b
  | n + 1, x, f, i, z, b =>
    if i < g x 15 then
      let v := l4 x (bat x + 4 * i);
      let p := ans x + i * z;
      let c := if 0x7FFFFFFF < v then bset b 13 0 else b;
      if bget c 13 == 1 then seen n x f (i + 1) z c else seen n x f (i + 1) z (ents 4096 x f p (p + z) c)
    else b
-- the first directory to look at, from i on; 0: none
def next : Nat → UInt64 → UInt64 → Buf → UInt64
  | 0, i, e, b => 0
  | n + 1, i, e, b => if i < e then (if bget b (64 + i) == 2 then i else next n (i + 1) e b) else 0
-- clusters to read, as long as k more have room
def plan : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, k, b => b
  | n + 1, x, f, k, b =>
    if k == 0 || bget b 40 == 1 then b else
    let c := bget b 12;
    if c == 0 then
      let h := next 65536 (bget b 43) (bget b 9) b;
      if h == 0 then bset b 43 65536 else plan n x f (k - 1) (bpush (bset (bset (bset (bset b (64 + h) 1) 43 (h + 1)) 12 (nx x f h + 1)) 14 1) (h + 0x80000000))
    else if 0x0FFFFFF8 < c then plan n x f k (bset b 12 0) else
    let d := c - 1;
    if 2 ≤ d && d < bget b 9 && bget b 14 < 4096 && bget b (64 + d) == 0 then
      let t := bget b 14 + 1;
      plan n x f (k - 1) (bpush (bset (bset (bset b (64 + d) 1) 12 (nx x f d + 1)) 14 t) d)
    else bad b
/- ---- the path -/
-- the clusters of one directory; the tree is sound
def plan1 : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, k, b => b
  | n + 1, x, f, k, b =>
    let c := bget b 12;
    if k == 0 || c == 0 then b else
    let d := nx x f (c - 1);
    plan1 n x f (k - 1) (bpush (bset (bset b 12 (if d < 0x0FFFFFF8 then d + 1 else 0)) 39 (c - 1)) (c - 1))
def sum : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, s => s
  | n + 1, x, p, s => sum n x (p + 1) (((s >>> 1) + (s &&& 1) * 128 + rd x p) &&& 255)
def same : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, j => 1
  | n + 1, x, i, j => if rd x i == rd x j then same n x (i + 1) (j + 1) else 0
-- numbers i .. e - 1 become 0
def clear : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, i, e, b => b
  | n + 1, i, e, b => if i < e then clear n (i + 1) e (bset b i 0) else b
-- name i, in the directory at c
def look (x : List UInt8) (f i c : UInt64) (b : Buf) : Bytes :=
  let a := bset (clear 64 18 40 (clear 64 13 15 (clear 64 48 56 b))) 57 (if c == g x 10 then 0 else c);
  let d := plan1 512 x f (512 / bget a 4) (bset (bset (bset (bset a 0 4) 16 i) 12 (c + 1)) 42 (sum 11 x (256 + 11 * i) 0));
  let l := bsize d - 64 - bget d 9;
  out x l (bset d 15 l)
-- a free place: sector s, place i; w: it is the end; h: a long name in front would fit
def room (s i w h : UInt64) (b : Buf) : Buf :=
  let c := if bget b 28 == 0 then bset (bset (bset (bset b 28 1) 29 s) 30 i) 31 w else b;
  if bget c 24 == 0 && h == 0 then bset (bset (bset (bset c 24 1) 25 s) 26 i) 27 w else c
-- the name stands here
def here (x : List UInt8) (s i p : UInt64) (b : Buf) : Buf :=
  let k := bget b 18 + 1;
  let h := bget b 48;
  let u := bget b 51;
  let v := bget b 52;
  bset (bset (bset (bset (bset (bset (bset (bset (bset b 18 k) 19 s) 20 i) 21 (clu x p)) 22 (l4 x (p + 28))) 23 (rd x (p + 11))) 49 h) 53 u) 54 v
-- the places of a sector s, from p on; q: the name
def places : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, q, s, i, p, b => b
  | n + 1, x, q, s, i, p, b =>
    if bget b 33 == 1 then b else
    if bget b 32 == 1 then bset (bset (bset (bset b 33 1) 34 s) 35 i) 36 (rd x p) else
    let t := bget b 37 + 1;
    let c := bset b 37 t;
    let h := bget c 38;
    if rd x p == 0 then places n x q s (i + 1) (p + 32) (bset (room s i 1 h c) 32 1) else
    if rd x p == 0xE5 then places n x q s (i + 1) (p + 32) (bset (bset (room s i 0 h c) 38 0) 48 0) else
    let d := bset c 38 (if rd x (p + 11) &&& 63 == 15 && rd x (p + 13) == bget c 42 then 1 else 0);
    let y := if rd x (p + 11) &&& 8 == 0 && same 11 x p q == 1 then here x s i p d else d;
    let w := if bget y 38 == 1 then bget y 48 + 1 else 0;
    let z := bget y 55 + (if g x 47 == 3 && rd x (p + 11) &&& 8 == 0 && same 11 x p (nam x) == 1 then 1 else 0);
    places n x q s (i + 1) (p + 32) (bset (bset y 48 w) 55 z)
def secs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, q, s, k, p, b => b
  | n + 1, x, q, s, k, p, b => if k == 0 then b else
    let u := bget b 50;
    let v := bget b 51;
    secs n x q (s + 1) (k - 1) (p + 512) (places 16 x q s 0 p (bset (bset (bset b 50 s) 51 u) 52 v))
def came : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, q, i, z, b => b
  | n + 1, x, q, i, z, b =>
    if i < g x 15 then came n x q (i + 1) z (secs 128 x q (g x 8 + (l4 x (bat x + 4 * i) - 2) * g x 4) (g x 4) (ans x + i * z) b) else b
-- the directory that shall go: is there anything in it but `.` and `..`?
def left : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, p, e, b => b
  | n + 1, x, p, e, b =>
    if p < e then
      (if rd x p == 0 then bset b 13 1 else if rd x p == 0xE5 || rd x (p + 11) &&& 8 != 0 then left n x (p + 32) e b else if dot x p == 1 then left n x (p + 32) e b else bset b 56 1)
    else b
def lefts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, z, b => b
  | n + 1, x, i, z, b => if i < g x 15 && bget b 13 == 0 && bget b 56 == 0 then lefts n x (i + 1) z (left 4096 x (ans x + i * z) (ans x + i * z + z) b) else b
-- 1 if FAT allows this byte in a short name: visible, no small letter, none of " * + , . / : ; < = > ? [ \ ] |
def ltr (a : UInt64) : UInt64 :=
  if a ≤ 32 || 126 < a || a == 34 || (42 ≤ a && a ≤ 44) || a == 46 || a == 47 || (58 ≤ a && a ≤ 63) || (91 ≤ a && a ≤ 93) || (97 ≤ a && a ≤ 122) || a == 124 then 0 else 1
-- the letters of a name; spaces only at the end. w: one was there
def good : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, w => 1
  | n + 1, x, p, w =>
    let a := rd x p;
    if a == 32 then good n x (p + 1) 1 else
    if w == 1 then 0 else if ltr a == 1 then good n x (p + 1) 0 else 0
def okay : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, e => 1
  | n + 1, x, p, e => if p < e then (if rd x p == 32 then 0 else if good 8 x p 0 == 1 && good 3 x (p + 8) 0 == 1 then okay n x (p + 11) e else 0) else 1
/- ---- the last round -/
-- take k free clusters from c on; p: the one before in this chain, or 0; w: the first is for the directory. A word of the buffer: 8 * number + 5: this number goes into the table; + 6: the same, but later; 4: becomes free, later
def take : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, c, k, p, w, b => b
  | n + 1, x, f, c, k, p, w, b =>
    if k == 0 then b else if c < bget b 9 then
      (if nx x f c == 0 then
        let t := bget b 44 + 1;
        let d := bset (bset b 44 t) (64 + c) 0x7FFFFFFD;
        if w == 1 then take n x f (c + 1) (k - 1) 0 0 (bset d 45 c) else
        if p == 0 then take n x f (c + 1) (k - 1) c 0 (bset d 46 c) else take n x f (c + 1) (k - 1) c 0 (bset d (64 + p) (8 * c + 5))
       else take n x f (c + 1) k p w b)
    else b
def old : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, f, c, b => b
  | n + 1, x, f, c, b => if c < 0x0FFFFFF8 then old n x f (nx x f c) (bset b (64 + c) 4) else b
-- 32 bytes at the end of the buffer: the entry. c its cluster, z the size; p: the old entry or the name; w: 0, or the mark of a new one
def ebyte (x : List UInt8) (w p i c z : UInt64) : UInt64 :=
  if i == 20 then c >>> 16 else if i == 21 then c >>> 24 else if i == 26 then c else if i == 27 then c >>> 8 else
  if i == 28 then z else if i == 29 then z >>> 8 else if i == 30 then z >>> 16 else if i == 31 then z >>> 24 else
  if w == 0 || i < 11 then rd x (p + i) else if i == 11 then w else if i == 16 || i == 18 || i == 24 then 0x21 else 0
def ebytes : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, w, p, i, c, z, b => b
  | n + 1, x, w, p, i, c, z, b => ebytes n x w p (i + 1) c z (bpush b (ebyte x w p i c z &&& 255))
-- 512 bytes from p on, with the entry at a and a 0 at z; p 0: zeros
def sect : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, x, p, i, a, z, b, o => o
  | n + 1, x, p, i, a, z, b, o =>
    if a ≤ i && i < a + 32 then sect n x p (i + 1) a z b (put o (bget b (64 + bget b 9 + (i - a)))) else
    if i == z || p == 0 then sect n x p (i + 1) a z b (put o 0) else sect n x p (i + 1) a z b (put o (rd x (p + i)))
/- ---- the content, in the clusters that were taken -/
-- mkdir: byte i of the first sector: `.` and `..`; c the cluster, u the one above
def dots (i c u : UInt64) : UInt64 :=
  let j := i &&& 31;
  if 64 ≤ i then 0 else if j == 0 || i == 33 then 46 else if j < 11 then 32 else if j == 11 then 16 else if j == 16 || j == 18 || j == 24 then 0x21 else
  let a := if i < 32 then c else u;
  if j == 20 then a >>> 16 else if j == 21 then a >>> 24 else if j == 26 then a else if j == 27 then a >>> 8 else 0
def dsec : Nat → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, i, c, u, o => o
  | n + 1, i, c, u, o => dsec n (i + 1) c u (put o (dots i c u))
-- sectors s .. of one cluster; t: which byte of the file that is. append: h is the cluster of the old file, or 0
def part : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, s, k, t, h, o => o
  | n + 1, x, s, k, t, h, o =>
    if k == 0 then o else
    if g x 47 == 4 then part n x (s + 1) (k - 1) (t + 512) h (dsec 512 t ((s - g x 8) / g x 4 + 2) (g x 57) (rcd o 2 s 0)) else
    if g x 47 == 1 && t < g x 22 then
      (let c := g x 22 - t;
       let a := g x 8 + (h - 2) * g x 4 + (g x 4 - k);
       part n x (s + 1) (k - 1) (t + 512) h (w4 (w4 (w4 (w4 o s) a) (if c < 512 then c else 512)) 6)) else
    part n x (s + 1) (k - 1) (t + 512) h (rcd o 3 s (if g x 47 == 1 then t - g x 22 else t))
def text : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, x, f, c, t, h, b, o => o
  | n + 1, x, f, c, t, h, b, o =>
    if c < bget b 9 then
      (if bget b (64 + c) &&& 7 == 5 && c != bget b 45 then
        let d := if g x 47 == 1 && t + 512 * g x 4 < g x 22 then nx x f h else h;
        text n x f (c + 1) (t + 512 * bget b 4) d b (part 128 x (bget b 8 + (c - 2) * bget b 4) (bget b 4) t h o)
       else text n x f (c + 1) t h b o)
    else o
-- a new cluster for the directory: the entry, and else zeros
def empty : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, x, s, k, a, b, o => o
  | n + 1, x, s, k, a, b, o => if k == 0 then o else empty n x (s + 1) (k - 1) 999 b (sect 512 x 0 0 a 999 b (rcd o 2 s 0))
-- the number of cluster c in the table; w: 1 in step 1, 2 later. h: is it changed in this step?
def num (v m w : UInt64) : UInt64 :=
  let t := m &&& 7;
  let h := v - (v &&& 0x0FFFFFFF);
  if t == 5 || (t == 6 && w == 2) then h + (m >>> 3) else if t == 4 && w == 2 then h else v
def word (c : UInt64) (b : Buf) : UInt64 := if c < bget b 9 then bget b (64 + c) else 0
def hit : Nat → UInt64 → UInt64 → Buf → UInt64
  | 0, c, w, b => 0
  | n + 1, c, w, b => if (word c b &&& 7 == 5 && w == 1) || (w == 2 && (word c b == 4 || word c b &&& 7 == 6)) then 1 else hit n (c + 1) w b
def tnum : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, x, f, c, w, b, o => o
  | n + 1, x, f, c, w, b, o => tnum n x f (c + 1) w b (w4 o (num (l4 x (f + 4 * c)) (word c b) w))
-- sectors t .. of a table that begins at sector s
def tsec : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Bytes → Bytes
  | 0, x, f, s, t, w, b, o => o
  | n + 1, x, f, s, t, w, b, o =>
    if t < bget b 11 then (if hit 128 (128 * t) w b == 1 then tsec n x f s (t + 1) w b (tnum 128 x f (128 * t) w b (rcd o 2 (s + t) 0)) else tsec n x f s (t + 1) w b o) else o
def table (x : List UInt8) (f w : UInt64) (b : Buf) (o : Bytes) : Bytes :=
  let p := tsec 512 x f (bget b 5) 0 w b o;
  if bget b 6 == 2 then tsec 512 x f (bget b 5 + bget b 7) 0 w b p else p
-- the count of free clusters, in the sector at p, becomes unknown
def known (x : List UInt8) (p : UInt64) : UInt64 :=
  if g x 41 != 0 && l4 x p == 0x41615252 && l4 x (p + 484) == 0x61417272 && l4 x (p + 508) == 0xAA550000 && (l4 x (p + 488) != 0xFFFFFFFF || l4 x (p + 492) != 0xFFFFFFFF) then 1 else 0
def ffs : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, p, i, o => o
  | n + 1, x, p, i, o => ffs n x p (i + 1) (put o (if 488 ≤ i && i < 496 then 255 else rd x (p + i)))
def count (x : List UInt8) (p : UInt64) (o : Bytes) : Bytes := if known x p == 1 then ffs 512 x p 0 (rcd o 2 (g x 41) 0) else o
def fin (o : Bytes) : Bytes := rcd o 5 0 0
-- 512 bytes from p on, without the places l .. e - 1 (they are deleted), and with the name at m, if it is not 0, in place e
def cut : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, p, i, l, e, m, o => o
  | n + 1, x, p, i, l, e, m, o =>
    let j := i / 32;
    if i &&& 31 == 0 && l ≤ j && j < e then cut n x p (i + 1) l e m (put o 0xE5) else
    if m != 0 && j == e && i &&& 31 < 11 then cut n x p (i + 1) l e m (put o (rd x (m + (i &&& 31)))) else cut n x p (i + 1) l e m (put o (rd x (p + i)))
-- delete, rmdir, rename. h pieces of a long name are in front of place i; they may reach into the two sectors before
def gone (x : List UInt8) (f : UInt64) (b : Buf) : Bytes :=
  let a := ans x;
  let i := g x 20;
  let h := if 20 < g x 49 then 20 else g x 49;
  let w := g x 47;
  let l := if h < i then i - h else 0;
  let j := if i < h then h - i else 0;
  let k := if 16 < j then j - 16 else 0;
  let y := if (w == 5 || (w == 2 && g x 22 != 0)) then 1 else 0;
  let c := if y == 1 then old 65536 x f (g x 21) b else b;
  let z := w4 [] 0;
  let o := if w != 3 && known x (a + 1024) == 1 then rcd (count x (a + 1024) z) 4 0 0 else z;
  let q := rcd (cut 512 x a 0 l (if w == 3 then i else i + 1) (if w == 3 then nam x else 0) (rcd o 2 (g x 19) 0)) 4 0 0;
  let r := if y == 1 then table x f 2 c q else q;
  let s := if j != 0 then cut 512 x (a + 512) 0 (if j < 16 then 16 - j else 0) 16 0 (rcd r 2 (g x 34) 0) else r;
  let t := if k != 0 then cut 512 x (a + 1536) 0 (16 - k) 16 0 (rcd s 2 (g x 54) 0) else s;
  fin (if y == 1 || j != 0 then rcd t 4 0 0 else t)
-- append, and the new bytes fit into the last cluster c: sectors s .. of the disk; t is how many bytes of the file are before s
def tail : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, s, t, o => o
  | n + 1, x, s, t, o =>
    if t < g x 22 + g x 2 then
      (if t < g x 22 then tail n x (s + 1) (t + 512) (w4 (w4 (w4 (w4 o s) s) (g x 22 - t)) 6) else tail n x (s + 1) (t + 512) (rcd o 3 s (t - g x 22)))
    else o
def end' : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, f, c => c
  | n + 1, x, f, c => if nx x f c < 0x0FFFFFF8 then end' n x f (nx x f c) else c
def fits (x : List UInt8) (f : UInt64) (b : Buf) : Bytes :=
  let v := g x 22;
  let t := v / 512 * 512;
  let z := g x 4 * 512;
  let s := g x 8 + (end' 65536 x f (g x 21) - 2) * g x 4 + (t - (need v (g x 4) - 1) * z) / 512;
  let c := ebytes 32 x 0 (ans x + 32 * g x 20) 0 (g x 21) (v + g x 2) b;
  let o := w4 [] 0;
  let q := if g x 2 == 0 then o else rcd (tail 128 x s t o) 4 0 0;
  fin (rcd (sect 512 x (ans x) 0 (32 * g x 20) 999 c (rcd q 2 (g x 19) 0)) 4 0 0)
-- the clusters of the new content
def wants (x : List UInt8) : UInt64 :=
  if g x 47 == 4 then 1 else need ((if g x 47 == 1 then g x 22 else 0) + g x 2) (g x 4)
def last (x : List UInt8) (f k : UInt64) (b : Buf) : Bytes :=
  let a := ans x;
  let e := take 65536 x f 2 k 0 (g x 17) b;
  if bget e 44 < k then stop 4 else
  if g x 17 == 1 && 65536 < g x 37 + 16 * g x 4 then stop 5 else
  if g x 18 == 1 then
    let c := ebytes 32 x 0 (a + 32 * g x 20) 0 (bget e 46) (g x 2 + (if g x 47 == 1 then g x 22 else 0)) (if g x 22 == 0 then e else old 65536 x f (g x 21) e);
    let o := count x (a + 1024) (table x f 1 c (text 65536 x f 2 0 (g x 21) c (w4 [] 0)));
    let q := rcd (sect 512 x a 0 (32 * g x 20) 999 c (rcd (if k == 0 && known x (a + 1024) == 0 then o else rcd o 4 0 0) 2 (g x 19) 0)) 4 0 0;
    if g x 22 == 0 then fin q else fin (rcd (table x f 2 c q) 4 0 0)
  else
    let c := ebytes 32 x (if g x 47 == 4 then 16 else 32) (256 + 11 * g x 16) 0 (bget e 46) (if g x 47 == 4 then 0 else g x 2) e;
    if g x 17 == 1 then
      let s := g x 8 + (bget c 45 - 2) * g x 4;
      let d := bset c (64 + g x 39) (8 * bget c 45 + 6);
      let o := count x (a + 1024) (table x f 1 d (text 65536 x f 2 0 (g x 21) d (empty 128 x s (g x 4) 0 d (w4 [] 0))));
      fin (rcd (table x f 2 d (rcd o 4 0 0)) 4 0 0)
    else
      let o := count x (a + 1024) (table x f 1 c (text 65536 x f 2 0 (g x 21) c (w4 [] 0)));
      let y := if g x 27 == 1 && g x 33 == 1 && g x 34 != g x 19 && g x 36 != 0 then 1 else 0;
      let q := if y == 1 then sect 512 x (a + 512) 0 999 0 c (rcd o 2 (g x 34) 0) else o;
      let r := if k == 0 && known x (a + 1024) == 0 && y == 0 then q else rcd q 4 0 0;
      fin (rcd (sect 512 x a 0 (32 * g x 20) (if g x 27 == 1 && g x 33 == 1 && g x 34 == g x 19 then 32 * g x 35 else 999) c (rcd r 2 (g x 19) 0)) 4 0 0)
-- read: k sectors, from sector j of cluster c on; then the end
def gets : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, f, c, j, k, o => o
  | n + 1, x, f, c, j, k, o =>
    if k == 0 then o else
    let p := rcd o 7 (g x 8 + (c - 2) * g x 4 + j) 0;
    if j + 1 == g x 4 then gets n x f (nx x f c) 0 (k - 1) p else gets n x f c (j + 1) (k - 1) p
def send (x : List UInt8) (f : UInt64) : Bytes := rcd (gets 2048 x f (g x 21) 0 ((g x 22 + 511) / 512) (w4 [] 0)) 8 (g x 22) 0
/- ---- the rounds -/
-- a new name goes to the place at 24, else the one at 28, else the directory gets longer (17)
def pick (b : Buf) : Buf :=
  if bget b 24 == 1 then
    let s := bget b 25;
    let i := bget b 26;
    bset (bset b 19 s) 20 i
  else if bget b 28 == 1 then
    let s := bget b 29;
    let i := bget b 30;
    let w := bget b 31;
    bset (bset (bset b 19 s) 20 i) 27 w
  else bset b 17 1
def ask (x : List UInt8) (b : Buf) : Bytes := out x 0 (bset (bset b 0 5) 15 0)
-- delete, rename, rmdir: also the sectors where the long name begins, as far as there are pieces in them
def ask2 (x : List UInt8) (b : Buf) : Bytes :=
  let h := if 20 < bget b 49 then 20 else bget b 49;
  let i := bget b 20;
  let u := if i < h then bget b 53 else 0;
  let v := if i + 16 < h then bget b 54 else 0;
  ask x (bset (bset b 34 u) 54 v)
-- rmdir: more of the directory
def more (x : List UInt8) (f : UInt64) (b : Buf) : Bytes :=
  let d := plan1 512 x f (512 / bget b 4) b;
  let l := bsize d - 64 - bget d 9;
  out x l (bset d 15 l)
-- the directory of name i was read. append of nothing, and the name is not there: from here on it is write of nothing
def chosen (x : List UInt8) (f : UInt64) (b : Buf) : Bytes :=
  let i := bget b 16;
  let k := bget b 18;
  if 1 < k then stop 2 else
  if i + 1 == g x 3 then
    let w := g x 47;
    let d := bget b 23 &&& 16;
    if k == 0 then (if w == 0 || w == 4 then ask x (pick (bset b 54 0)) else if w == 1 && bget b 2 == 0 then ask x (pick (bset (bset b 47 0) 54 0)) else stop 3) else
    if w == 4 then stop 3 else
    if w == 3 then (if 1 < bget b 55 then stop 2 else if bget b 55 == 1 || same 11 x (256 + 11 * i) (nam x) == 1 then stop 3 else ask2 x b) else
    if w == 5 then (if d == 0 then stop 3 else
      let c := bget b 21 + 1;
      more x f (bset (bset (bset b 0 6) 12 c) 13 0)) else
    if d != 0 then stop 3 else
    if w == 1 || w == 6 then (if 900000 < bget b 22 + bget b 2 then stop 6 else ask x (bset b 54 0)) else if w == 2 then ask2 x b else ask x (bset b 54 0)
  else if k == 0 then stop 3 else if bget b 23 &&& 16 == 0 then stop 3 else
  let c := bget b 21;
  look x f (i + 1) c b
def tree (x : List UInt8) (f : UInt64) (b : Buf) : Bytes :=
  let d := plan 2048 x f (512 / bget b 4) (bset b 0 3);
  let l := bsize d - 64 - bget d 9;
  if bget d 40 == 1 then stop 1 else
  if l == 0 then (if g x 3 == 0 then stop 3 else if okay 256 x 256 (bat x) == 0 then stop 3 else look x f 0 (g x 10) d)
  else out x l (bset d 15 l)
-- the first sector
def boot (x : List UInt8) : Bytes :=
  let p := bat x;
  let s := rd x (p + 13);
  let t := l2 x (p + 14);
  let k := rd x (p + 16);
  let l := l4 x (p + 36);
  let u := l4 x (p + 32);
  let d := t + k * l;
  if l2 x (p + 510) != 0xAA55 || l2 x (p + 11) != 512 || l2 x (p + 17) != 0 || l2 x (p + 22) != 0 || s == 0 || s &&& (s - 1) != 0 || k == 0 || u ≤ d then stop 1 else
  let a := (u - d) / s + 2;
  let e := if a < l * 128 then a else l * 128;
  if 65536 < e then stop 6 else
  if g x 1 < u || t == 0 || 2 < k || l4 x (p + 40) != 0 || e == 0 then stop 1 else
  let c := l2 x (p + 48);
  let z := (e + 127) / 128;
  let b := bset (bset (bset (bset (bset (bset (nums 64 x 0 bnew) 0 2) 4 s) 5 t) 6 k) 7 l) 8 d;
  let q := bset (bset (bset (bset b 9 e) 10 (l4 x (p + 44))) 11 z) 41 (if c < t then c else 0);
  rds 512 t z (copy 4096 x 256 (bat x) (cells 64 0 q (w4 [] (bat x))))
def m (x : List UInt8) : List UInt8 :=
  let r := g x 0;
  if r == 0 then (if g x 47 == 0 && 900000 < g x 2 then stop 6 else rcd (copy 4096 x 4 (bat x) (w4 (w4 [] (bat x)) 1)) 1 0 0) else
  if r == 1 then boot x else
  let f := tAB x;
  if r == 2 then tree x f (dir (g x 10) (bset (zeros 65536 (g x 9) (nums 64 x 0 bnew)) 43 65536)) else
  if r == 3 then tree x f (seen 512 x f 0 (512 * g x 4) (load x)) else
  if r == 4 then
    let b := came 512 x (256 + 11 * g x 16) 0 (512 * g x 4) (load x);
    if bget b 12 == 0 || bget b 33 == 1 then chosen x f b else
    let d := plan1 512 x f (512 / bget b 4) b;
    let l := bsize d - 64 - bget d 9;
    out x l (bset d 15 l)
  else if r == 6 then
    let b := lefts 512 x 0 (512 * g x 4) (load x);
    if bget b 56 == 1 then stop 3 else if bget b 13 == 1 || bget b 12 == 0 then ask2 x b else more x f b
  else if r != 5 then wanted x else if g x 47 == 6 then send x f else if g x 47 == 2 || g x 47 == 3 || g x 47 == 5 then gone x f (zeros 65536 (g x 9) (nums 64 x 0 bnew)) else
  if g x 47 == 1 && wants x == need (g x 22) (g x 4) then fits x f (zeros 65536 (g x 9) (nums 64 x 0 bnew)) else
  last x f (wants x + g x 17) (zeros 65536 (g x 9) (nums 64 x 0 bnew))

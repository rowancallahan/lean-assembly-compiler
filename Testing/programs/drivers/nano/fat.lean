-- fat: finds a file on a FAT32 disk. It reads nothing itself: it says which sector it wants, and is started again with that sector.
-- Input: how many names the path has, each as 11 bytes ("A       TXT"), then the sectors read so far: number (4 bytes, high one first) and 512 bytes each.
-- Output: 1 and the number of a sector: read this one too. 0: no such file, or the disk is damaged. 2, sectors per cluster, size (4 bytes), then for each cluster of the file its first sector (4 bytes).
-- stdin: yes
def b4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p * 16777216 + rd x (p + 1) * 65536 + rd x (p + 2) * 256 + rd x (p + 3)
def l2 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256
def l4 (x : List UInt8) (p : UInt64) : UInt64 := l2 x p + l2 x (p + 2) * 65536
-- where sector s lies in the input, 0 if it is not there
def at' : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, s, p => 0
  | n + 1, x, s, p => if p < len x then (if b4 x p == s then p + 4 else at' n x s (p + 516)) else 0
def hd (x : List UInt8) : UInt64 := 1 + rd x 0 * 11
def sec (x : List UInt8) (s : UInt64) : UInt64 := at' (len' x) x s (hd x)
-- the first sector, which lies at b: sectors per cluster, first sector of the table, of the clusters; the first number that is not a cluster
def spc (x : List UInt8) (b : UInt64) : UInt64 := rd x (b + 13)
def rsv (x : List UInt8) (b : UInt64) : UInt64 := l2 x (b + 14)
def dat (x : List UInt8) (b : UInt64) : UInt64 := rsv x b + rd x (b + 16) * l4 x (b + 36)
def lim (x : List UInt8) (b : UInt64) : UInt64 :=
  let a := (l4 x (b + 32) - dat x b) / spc x b + 2;
  let t := if a < l4 x (b + 36) * 128 then a else l4 x (b + 36) * 128;
  if t < 0x0FFFFFF7 then t else 0x0FFFFFF7
def good (x : List UInt8) (b : UInt64) : UInt64 :=
  if l2 x (b + 510) == 0xAA55 && l2 x (b + 11) == 512 && l2 x (b + 17) == 0 && l2 x (b + 22) == 0 then
    (if spc x b == 0 then 0 else if spc x b &&& (spc x b - 1) == 0 then (if rd x (b + 16) == 0 then 0 else if dat x b < l4 x (b + 32) then 1 else 0) else 0)
  else 0
def fst (x : List UInt8) (b c : UInt64) : UInt64 := dat x b + (c - 2) * spc x b
-- below, a number r is an answer: 0 nothing, 3 go on, s * 4 + 1 sector s is wanted, p * 4 + 2 the entry at p
def eq : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, j => 1
  | n + 1, x, i, j => if rd x i == rd x j then eq n x (i + 1) (j + 1) else 0
-- the entries from p to e: a 0 ends the directory, 0xE5 is deleted, 8 is a label or a piece of a long name. q: the name
def en : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, q, p => 3
  | n + 1, x, q, p =>
    if rd x p == 0 then 0 else
    if rd x p == 0xE5 then en n x q (p + 32) else
    if rd x (p + 11) &&& 8 == 0 then (if eq 11 x q p == 1 then p * 4 + 2 else en n x q (p + 32)) else en n x q (p + 32)
-- the sectors from s to e
def se : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, q, s, e => 3
  | n + 1, x, q, s, e =>
    if s < e then
      let p := sec x s;
      if p == 0 then s * 4 + 1 else
      let r := en 16 x q p;
      if r == 3 then se n x q (s + 1) e else r
    else 3
-- the number after c in the table: n * 4, or the sector that is wanted for it
def nx (x : List UInt8) (b c : UInt64) : UInt64 :=
  let p := sec x (rsv x b + c / 128);
  if p == 0 then (rsv x b + c / 128) * 4 + 1 else (l4 x (p + c % 128 * 4) &&& 0x0FFFFFFF) * 4
-- the directory that begins at cluster c
def dr : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, b, q, c => 0
  | n + 1, x, b, q, c =>
    if c < 2 then 0 else if c < lim x b then
      let r := se 128 x q (fst x b c) (fst x b c + spc x b);
      if r == 3 then (let k := nx x b c; if k &&& 3 == 0 then dr n x b q (k >>> 2) else k) else r
    else 0
def clu (x : List UInt8) (p : UInt64) : UInt64 := l2 x (p + 26) + l2 x (p + 20) * 65536
-- the path: the names from q on, in the directory at c
def pa : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, b, q, c => 0
  | n + 1, x, b, q, c =>
    let r := dr 4096 x b q c;
    if r &&& 3 == 2 then
      (if q + 11 == hd x then (if rd x ((r >>> 2) + 11) &&& 16 == 0 then r else 0)
       else if rd x ((r >>> 2) + 11) &&& 16 == 0 then 0 else pa n x b (q + 11) (clu x (r >>> 2)))
    else r
-- a in 4 bytes; x is not used: nano takes the first list of a def for the input
def p4 (x : List UInt8) (o : List UInt8) (a : UInt64) : List UInt8 := put (put (put (put o (a >>> 24)) (a >>> 16)) (a >>> 8)) a
-- k clusters from c on, and then the table must say that this was the last one: so a circle is an error
def fin (c : UInt64) (x : List UInt8) (o : List UInt8) : List UInt8 := if c < 0x0FFFFFF8 then put [] 0 else o
def fi : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, b, c, k, o => if k == 0 then fin c x o else put [] 0
  | n + 1, x, b, c, k, o =>
    if k == 0 then fin c x o else if c < 2 then put [] 0 else if c < lim x b then
      let r := nx x b c;
      if r &&& 3 == 0 then fi n x b (r >>> 2) (k - 1) (p4 x o (fst x b c)) else p4 x (put [] 1) (r >>> 2)
    else put [] 0
def m (x : List UInt8) : List UInt8 :=
  let b := sec x 0;
  if b == 0 then p4 x (put [] 1) 0 else if good x b == 0 then put [] 0 else
  let r := pa 256 x b 1 (l4 x (b + 44));
  if r &&& 3 == 2 then
    let p := r >>> 2;
    if l4 x (p + 28) == 0 then p4 x (put (put [] 2) (spc x b)) 0 else
    fi 65536 x b (clu x p) ((l4 x (p + 28) + spc x b * 512 - 1) / (spc x b * 512)) (p4 x (put (put [] 2) (spc x b)) (l4 x (p + 28)))
  else if r &&& 3 == 1 then p4 x (put [] 1) (r >>> 2) else put [] 0

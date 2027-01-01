-- SPDX-License-Identifier: GPL-2.0-only
-- sys: the system. Started again and again by the base (base.lean), which does what the records say, one after the other. Every decision is made here.
-- Input: 64 cells of 8 bytes, low one first; then the bytes that were asked for (from 512 on). Output: records a b c k of 4 bytes each:
--   1 copy c bytes from a to b   2 write the 8 bytes b c to a   3 run program a on b bytes at 0   4 read block b + 2^32 * c of disk a to bLK   5 wait for a key: its letter   6 write block b + 2^32 * c of disk a, from bLK   7 halt
--   8 print the letters at a in colour b   9 run a process: context a, page tables b   10 give interrupt a to the firmware   11 make c bytes from a zero   12 wait 50 ms if a is not 0, then look for a key: its number, and 65536 * its letter   13 copy c bytes from a to BOSS + b   14 all that was written to disk a is to be on it   16 the base makes zero what it has left itself   15 as 4. 6, 14 and 15 put 0 into cell 3, or 2 if the disk reports an error or cannot be asked; at 4 the machine stops then. The last one is always 3 with program 0, this one, or 7
-- Cells: 1 length of the last output, 2 the key, 3 what the disk said; the others are ours: 4 what comes next, 5 how many disks, 6 clock ticks in 50 ms, 7 where BOSS is, 8 the real address of all this memory, 9 our disk, 10 its last block
--   11 a counter, 12 length of the line, 13 of its words, 14 the process that runs (0 to 3; its starter is the one before), 15 the clock at its start, 16 at the last look for a key, 17 first block of the partition with the programs, 18 where the input of the program begins among the words, 19 its length, 20 length of the question to `fat`, 21 the block for it, 22 the last block of a disk that is looked at, and later how many blocks partition 1 has, 23 the first block behind partition 1, 24 whether a disk that is looked at is in the old IDE mode (1), 25 whether ours is, 26 its first block that begins a physical sector, 27 how many blocks such a sector has
--   28 and on is 0 at each prompt: 28: `keys:` was typed, 29 how many keys were kept, 31 how many of them were handed over, 32 to 39 the kept ones, 40 how many times 50 ms a request 6 has waited; 30 a letter to print
-- A process i, 0 to 3: its memory of 64 MiB at mEM (code 2 MiB, input 2, output 16, work 44: as boxtables wants it), and 2048 bytes at pRC: context (around.S), and at 1024 its rights: how many spaces it may read, how many it may write (8 bytes each), 8 spaces to read, 8 to write: first block and count, 8 bytes each; at 1296 the word of its other rights: 1 `keys:`, 2 `share:`. From 1304 on the 312 bytes of its last request 4
-- lIM: the limits of the disk, in the same form: read once from block 1 at the start. nEW: the rights that were typed; they become those of process 0 only in `grant`. A change of rights while a process runs would go there, too; there is none
-- stdin: yes
def oUT (x : List UInt8) : UInt64 := 0x200000
def cEL (x : List UInt8) : UInt64 := 0x1200000
def iNF (x : List UInt8) : UInt64 := 0x1300000
def wRD (x : List UInt8) : UInt64 := 0x131FF00
def bLK (x : List UInt8) : UInt64 := 0x1320000
def lIN (x : List UInt8) : UInt64 := 0x1321000
def pRC (x : List UInt8) (i : UInt64) : UInt64 := 0x1330000 + i * 2048
def nEW (x : List UInt8) : UInt64 := 0x1338000
def lIM (x : List UInt8) : UInt64 := 0x1338110
def tAB (x : List UInt8) (i : UInt64) : UInt64 := 0x1340000 + i * 16384
def eND (x : List UInt8) : UInt64 := 0x1370000
def aSK (x : List UInt8) : UInt64 := 0x1400000
def mEM (x : List UInt8) (i : UInt64) : UInt64 := 0x2000000 + i * 0x4000000
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
def l8 (x : List UInt8) (p : UInt64) : UInt64 := l4 x p + l4 x (p + 4) * 4294967296
def b4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p * 16777216 + rd x (p + 1) * 65536 + rd x (p + 2) * 256 + rd x (p + 3)
def g (x : List UInt8) (i : UInt64) : UInt64 := l8 x (8 * i)
def rev4 (x : List UInt8) (a : UInt64) : UInt64 := a / 16777216 % 256 + a / 65536 % 256 * 256 + a / 256 % 256 * 65536 + a % 256 * 16777216
def rev8 (x : List UInt8) (a : UInt64) : UInt64 := rev4 x (a / 4294967296) + rev4 x (a % 4294967296) * 4294967296
/- ---- records -/
def w4 (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
def rcd (x : List UInt8) (k a b c : UInt64) (o : List UInt8) : List UInt8 := w4 x k (w4 x c (w4 x b (w4 x a o)))
def cp (x : List UInt8) (a b n : UInt64) (o : List UInt8) : List UInt8 := rcd x 1 a b n o
def pk (x : List UInt8) (a s : UInt64) (o : List UInt8) : List UInt8 := rcd x 2 a s (s >>> 32) o
def ce (x : List UInt8) (i s : UInt64) (o : List UInt8) : List UInt8 := pk x (cEL x + 8 * i) s o
def run (x : List UInt8) (k n : UInt64) (o : List UInt8) : List UInt8 := rcd x 3 k n 0 o
def zer (x : List UInt8) (a n : UInt64) (o : List UInt8) : List UInt8 := rcd x 11 a 0 n o
def halt (x : List UInt8) (o : List UInt8) : List UInt8 := rcd x 7 0 0 0 o
-- block s of our disk
def load (x : List UInt8) (s : UInt64) (o : List UInt8) : List UInt8 := rcd x 4 (g x 9) s (s >>> 32) o
-- the same for a process: the disk may report an error
def fetch (x : List UInt8) (s : UInt64) (o : List UInt8) : List UInt8 := rcd x 15 (g x 9) s (s >>> 32) o
def store (x : List UInt8) (s : UInt64) (o : List UInt8) : List UInt8 := rcd x 6 (g x 9) s (s >>> 32) o
-- go on with phase f, and see n bytes from a on
def nxt (x : List UInt8) (f a n : UInt64) (o : List UInt8) : List UInt8 := run x 0 (512 + n) (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o)))
-- text k of the system, with a number, in colour c; n bytes that lie at a, in colour c
def say (x : List UInt8) (k a c : UInt64) (o : List UInt8) : List UInt8 := rcd x 8 (oUT x) c 0 (run x 1 16 (pk x 8 a (pk x 0 k o)))
def raw (x : List UInt8) (a n c : UInt64) (o : List UInt8) : List UInt8 := rcd x 8 (oUT x) c 0 (run x 1 (16 + n) (cp x a 16 n (pk x 0 0 o)))
/- ---- the command line -/
-- before each prompt all that a command can have left becomes 0: the question and the output of the last program; what the disk said; the counters and the process that ran; the line, the words, the block, the contexts and tables of rights; the question to `fat` and the memory of all four processes. What stays: what the start has found out about the machine and the disk, the limits, the page tables
def clean (x : List UInt8) (o : List UInt8) : List UInt8 := rcd x 16 0 0 0 (zer x (aSK x) 0x10C00000 (zer x 0x1308000 0x30110 (zer x (cEL x + 224) 288 (zer x (cEL x + 88) 96 (zer x (cEL x + 24) 8 (zer x 0 0x1200000 o))))))
def prompt (x : List UInt8) (o : List UInt8) : List UInt8 := nxt x 3 0 0 (rcd x 5 0 0 0 (ce x 12 0 (say x 1 0 10 (clean x o))))
def bad (x : List UInt8) (k : UInt64) (o : List UInt8) : List UInt8 := prompt x (say x k 0 12 o)
-- a command has ended: before the prompt all that was written must be on the disk, so that a power cut later can damage nothing of it. In the next round we see what the disk says, 0: it is done; then the prompt comes back. On a disk in the old IDE mode nothing was written
def leave (x : List UInt8) (o : List UInt8) : List UInt8 := nxt x 19 0 0 (rcd x 14 (g x 9) 0 0 o)
def quit (x : List UInt8) (k : UInt64) (o : List UInt8) : List UInt8 := leave x (say x k 0 12 o)
-- what was typed and nobody has asked for is thrown away, before a program begins and before the prompt is back: 50 ms, in which the firmware fetches what is still on its way, and then 256 looks. Else a program could get a person to type a line and end in the middle of it, and the rest would stand at the prompt as a command; or a line meant for the prompt would go to a program
def looks : Nat → List UInt8 → List UInt8 → List UInt8
  | 0, x, o => o
  | n + 1, x, o => looks n x (rcd x 12 0 0 0 o)
def empty (x : List UInt8) (o : List UInt8) : List UInt8 := looks 255 x (rcd x 12 1 0 0 o)
def settled (x : List UInt8) (o : List UInt8) : List UInt8 := prompt x (empty x (if g x 3 == 0 || g x 25 == 1 then o else say x 22 0 12 o))
def key (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let k := g x 2;
  let n := g x 12;
  if k == 13 then (if n == 0 then prompt x (raw x (cEL x + 240) 1 7 (ce x 30 10 o)) else if 200 < n then halt x o else nxt x 4 0 0 (run x 2 n (cp x (lIN x) 0 n (raw x (cEL x + 240) 1 7 (ce x 30 10 o))))) else
  if k == 8 && 0 < n then nxt x 3 0 0 (rcd x 5 0 0 0 (ce x 12 (n - 1) (say x 18 0 10 o))) else
  if 32 ≤ k && k ≤ 126 && n < 200 then nxt x 3 0 0 (rcd x 5 0 0 0 (ce x 12 (n + 1) (raw x (lIN x + n) 1 10 (pk x (lIN x + n) k o)))) else
  nxt x 3 0 0 (rcd x 5 0 0 0 o)
/- ---- the rights that were typed. At 512 the words, at 768 the first block of the disk -/
def digits : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if 48 ≤ rd x p && rd x p ≤ 57 then digits n x (p + 1) else p
def num : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, e, a => a
  | n + 1, x, p, e, a => if p < e then num n x (p + 1) e (a * 10 + (rd x p - 48)) else a
def wend : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if rd x p == 0 then p else wend n x (p + 1)
-- partition k: its entry in the table of the first block: at 4 its kind, 0: there is none; at 8 its first block, at 12 how many
def pt (x : List UInt8) (k : UInt64) : UInt64 := 768 + 446 + 16 * (k - 1)
-- the word at p, behind r: or w:, that ends at e: its first block; its last one, if it has a `-`; its count, 0 if it is not good
def begins (x : List UInt8) (p e : UInt64) : UInt64 := let d := digits 12 x p; if d == e then l4 x (pt x (rd x p - 48) + 8) else num 12 x p d 0
def ends (x : List UInt8) (p : UInt64) : UInt64 := let d := digits 12 x p; num 12 x (d + 1) (digits 12 x (d + 1)) 0
def many (x : List UInt8) (p e : UInt64) : UInt64 :=
  let d := digits 12 x p;
  let a := begins x p e;
  if d == p then 0 else
  if d == e then
    (if d == p + 1 && 49 ≤ rd x p && rd x p ≤ 52 && rd x (pt x (rd x p - 48) + 4) != 0 && a + l4 x (pt x (rd x p - 48) + 12) ≤ g x 10 + 1 then l4 x (pt x (rd x p - 48) + 12) else 0) else
  if rd x d == 45 && digits 12 x (d + 1) == e && d + 1 < e && a ≤ ends x p && ends x p ≤ g x 10 then ends x p - a + 1 else 0
-- a letter of a name: 0 if it is none
def letter (x : List UInt8) (c : UInt64) : UInt64 := if 97 ≤ c && c ≤ 122 then c - 32 else if (65 ≤ c && c ≤ 90) || (48 ≤ c && c ≤ 57) || c == 95 || c == 45 then c else 0
def dot : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, e => e
  | n + 1, x, p, e => if p < e then (if rd x p == 46 then p else dot n x (p + 1) e) else e
def fine : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, e => 1
  | n + 1, x, p, e => if p < e then (if letter x (rd x p) == 0 then 0 else fine n x (p + 1) e) else 1
-- letter i of the 8 or 3 that begin at p and end at e
def at' (x : List UInt8) (p e i : UInt64) : UInt64 := if p + i < e then letter x (rd x (p + i)) else 32
def four (x : List UInt8) (p e i : UInt64) : UInt64 := at' x p e i + at' x p e (i + 1) * 256 + at' x p e (i + 2) * 65536 + at' x p e (i + 3) * 16777216
-- the question to `fat` has n bytes
def ask (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 := nxt x 5 (oUT x) 8 (run x 3 n (cp x (aSK x) 0 n (ce x 20 n o)))
-- the name of the program is at p; its input begins behind it
def name (x : List UInt8) (p : UInt64) (o : List UInt8) : List UInt8 :=
  let e := wend 256 x p;
  let d := dot 256 x p e;
  let t := if d < e then d + 1 else e;
  if p == e || d == p || p + 8 < d || t + 3 < e || (d < e && t == e) || fine 256 x p d == 0 || fine 256 x t e == 0 then bad x 6 o else
  nxt x 17 (nEW x) 544 (ce x 22 (l4 x (pt x 1 + 12)) (ce x 17 (l4 x (pt x 1 + 8)) (ce x 18 (e + 1 - 512) (ce x 19 (512 + g x 13 - (e + 1))
    (pk x (aSK x) (1 + four x p d 0 * 256 + at' x p d 4 * 1099511627776 + at' x p d 5 * 281474976710656 + at' x p d 6 * 72057594037927936)
      (pk x (aSK x + 8) (at' x p d 7 + at' x t e 0 * 256 + at' x t e 1 * 65536 + at' x t e 2 * 16777216) o))))))
-- r and w: how many rights so far; they are written to nEW
def rights : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, r, w, o => bad x 3 o
  | n + 1, x, p, r, w, o =>
    if rd x p != 0 && rd x (p + 1) == 58 then
      let e := wend 256 x p;
      let z := many x (p + 2) e;
      let k := if rd x p == 114 then r else w;
      if (rd x p != 114 && rd x p != 119) || z == 0 || k == 8 then bad x 3 o else
      let a := nEW x + 16 + (if rd x p == 114 then 0 else 128) + 16 * k;
      let q := pk x (a + 8) z (pk x a (begins x (p + 2) e) o);
      if rd x p == 114 then rights n x (e + 1) (r + 1) w q else rights n x (e + 1) r (w + 1) q
    else name x p (pk x (nEW x + 8) w (pk x (nEW x) r o))
-- 1 if the word at p begins with the four letters a, and the four from q on are b: the rest of it, `:` and the 0 behind it
def says (x : List UInt8) (p a q b : UInt64) : UInt64 := if l4 x p == a && l4 x (p + q) == b then 1 else 0
-- what was typed, from 512 on; `keys:` and then `share:` may stand before the rights. Cell 28: 1 for `keys:`, 2 for `share:`
def front (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let k := says x 512 0x7379656B 2 0x3A7379;
  let s := says x (512 + 6 * k) 0x72616873 3 0x3A6572;
  rights 17 x (512 + 6 * k + 7 * s) 0 0 (ce x 28 (k + 2 * s) o)
def line (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 1 == 0 || 256 < g x 1 then halt x o else nxt x 6 (wRD x) 1552 (load x 0 (cp x (lIM x) (bLK x + 1024) 272 (cp x (bLK x) (bLK x + 512) 512 (load x 1 (ce x 13 (g x 1 - 1) (cp x (oUT x) (wRD x) (g x 1) (zer x (nEW x) 272 (zer x (wRD x) 256 o))))))))
-- n times 8 bytes are the same at a and at b
def alike : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, a, b => 1
  | n + 1, x, a, b => if l8 x a == l8 x b then alike n x (a + 8) (b + 8) else 0
-- a command begins: is it still our disk? Somebody may have put in another USB stick. At 768 its block 0, at 1280 its block 1, both read just now, at 1792 the limits as they were at the start: the mark, the end of partition 1 and the limits must be the same, or the machine stops
def again (x : List UInt8) (o : List UInt8) : List UInt8 :=
  if l8 x 768 == 0x20584F42444E4153 && l4 x 776 == 0x4B534944 && l4 x 1222 + l4 x 1226 == g x 23 && l8 x 1280 == 0x20584F42444E4153 && l8 x 1288 == 0x5354494D494C && alike 34 x 1296 1792 == 1 then front x o else halt x o
/- ---- a process -/
-- process i goes on; afterwards we see its registers (from 512 on) and its rights (from 704 on)
def go (x : List UInt8) (i : UInt64) (o : List UInt8) : List UInt8 := nxt x 8 (pRC x i + 832) 472 (rcd x 9 (pRC x i) (tAB x i) 0 o)
def reg (x : List UInt8) (i r s : UInt64) (o : List UInt8) : List UInt8 := pk x (pRC x i + 832 + 8 * r) s o
-- process i begins: its memory is ready, its input has n bytes. All other registers are 0
def begin' (x : List UInt8) (i n : UInt64) (o : List UInt8) : List UInt8 :=
  go x i (ce x 14 i (reg x i 16 0x80000000 (reg x i 15 0x801FF000 (reg x i 8 0x82000000 (reg x i 7 0x81000000 (reg x i 6 n (reg x i 4 0x8AC00000 (reg x i 2 0x88000000 (reg x i 0 0x8AC00000
    (pk x (pRC x i + 24) 0x1F80 (zer x (pRC x i) 1024 (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o)))))))))))))
-- the sector that `fat` wants must lie in partition 1; a program has at least one byte
def fat (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let k := rd x 512;
  if k == 0 then bad x 4 o else
  if k == 1 then (if 1000000 < g x 20 || g x 22 ≤ b4 x 513 then bad x 4 o else nxt x 7 (bLK x + 32) 4 (load x (g x 17 + b4 x 513) (ce x 21 (b4 x 513) o))) else
  if b4 x 514 == 0 then bad x 23 o else
  if 1048576 < b4 x 514 then bad x 5 o else nxt x 9 (oUT x) (g x 1) (empty x o)
-- the sector is there. If it is the first one, we see how many sectors the volume has: not more than its partition, or a program could begin with blocks of another one
def more (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let n := g x 20;
  if g x 21 == 0 && g x 22 < l4 x 512 then bad x 4 o else
  if 1000000 < n then halt x o else ask x (n + 516) (cp x (bLK x) (aSK x + n + 4) 512 (pk x (aSK x + n) (rev4 x (g x 21)) o))
-- the blocks s .. of the file to a, as long as a < e; j: how many are left in this cluster, p: where the next one stands
def file : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, s, j, a, e, o => o
  | n + 1, x, p, s, j, a, e, o =>
    if a < e then
      (if j == 0 then file n x (p + 4) (b4 x p) (rd x 513) a e o
       else file n x p (s + 1) (j - 1) (a + 512) e (cp x (bLK x) a (if e - a < 512 then e - a else 512) (load x (g x 17 + s) o)))
    else o
-- what was typed before a program starts is thrown away: once in the round before (`fat`), and here what came while its file was read. If that first time had not got to the end, then the last look still found a key: we say so, as the program may get some of them
def early (x : List UInt8) (o : List UInt8) : List UInt8 := empty x (if g x 2 == 0 then o else say x 24 0 12 o)
def program (x : List UInt8) (o : List UInt8) : List UInt8 :=
  if 1048576 < b4 x 514 || 256 < g x 19 then halt x o else begin' x 0 (g x 19) (ce x 16 0 (ce x 15 0 (cp x (wRD x + g x 18) (mEM x 0 + 0x200000) (g x 19) (file 8192 x 518 0 0 (mEM x 0) (mEM x 0 + b4 x 514) (zer x (mEM x 0) 0x4000000 (early x o))))))
/- ---- the checks -/
-- is block b in one of the k spaces from p on?
def may : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, k, b => 0
  | n + 1, x, p, k, b => if k == 0 then 0 else if l8 x p ≤ b && b - l8 x p < l8 x (p + 8) then 1 else may n x (p + 16) (k - 1) b
-- does the space at s lie in one of the k spaces from p on?
def inside : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, k, s => 0
  | n + 1, x, p, k, s => if k == 0 then 0 else if l8 x p ≤ l8 x s && l8 x s - l8 x p ≤ l8 x (p + 8) && l8 x (s + 8) ≤ l8 x (p + 8) - (l8 x s - l8 x p) then 1 else inside n x (p + 16) (k - 1) s
-- do the j spaces from s on all lie in the k from p on?
def part : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, k, s, j => 0
  | n + 1, x, p, k, s, j => if j == 0 then 1 else if inside 9 x p k s == 1 then part n x p k (s + 16) (j - 1) else 0
-- do the k spaces from p on begin and end where a physical sector of the disk does? l: the first block that begins one, z: how many blocks it has. A disk whose sectors are larger than a block reads, changes and writes a whole one; if the power is cut then, its other blocks may be damaged, too
def whole : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, k, l, z => 0
  | n + 1, x, p, k, l, z => if k == 0 then 1 else if z != 0 && l ≤ l8 x p && (l8 x p - l) % z == 0 && l8 x (p + 8) % z == 0 then whole n x (p + 16) (k - 1) l z else 0
-- the rights that were typed, at 512, become those of process 0 if they are a part of the limits, at 784
def grant (x : List UInt8) (o : List UInt8) : List UInt8 :=
  if l8 x 512 ≤ 8 && l8 x 520 ≤ 8 && part 9 x 800 (l8 x 784) 528 (l8 x 512) == 1 && part 9 x 928 (l8 x 792) 656 (l8 x 520) == 1 then
    (if whole 9 x 656 (l8 x 520) (g x 26) (g x 27) == 1 then ask x 12 (pk x (pRC x 0 + 1296) (g x 28) (cp x (nEW x) (pRC x 0 + 1024) 272 o)) else prompt x (say x 21 (g x 27) 12 o))
  else bad x 7 o
/- ---- what a process asks. Its registers are at 512, its rights at 704 -/
def rg (x : List UInt8) (r : UInt64) : UInt64 := l8 x (512 + 8 * r)
-- do the n bytes at a lie in the z bytes at p?
def lies (x : List UInt8) (a n p z : UInt64) : UInt64 := if p ≤ a && a - p ≤ z && n ≤ z - (a - p) then 1 else 0
-- where the n bytes at a of process i are in our memory; 0 if they are not in one area of its own. w: 1 if it wants to have them written
def spot (x : List UInt8) (i a n w : UInt64) : UInt64 :=
  if lies x a n 0x82000000 0x1000000 == 1 then mEM x i + 0x400000 + (a - 0x82000000) else
  if lies x a n 0x88000000 0x2C00000 == 1 then mEM x i + 0x1400000 + (a - 0x88000000) else
  if w == 1 then 0 else
  if lies x a n 0x80000000 0x200000 == 1 then mEM x i + (a - 0x80000000) else
  if lies x a n 0x81000000 0x200000 == 1 then mEM x i + 0x200000 + (a - 0x81000000) else 0
-- the answer r: 0 yes, or a negative number, the same as Linux gives: -13 no right, -14 memory that is not its own, -22 a bad length, -38 no such request, -7 a program too big, -11 no place for one more
def answer (x : List UInt8) (r : UInt64) (o : List UInt8) : List UInt8 := go x (g x 14) (reg x (g x 14) 0 r o)
-- the answer is what the disk said: 0 yes, -5 it reported an error, or nobody can tell whether it did it
def told (x : List UInt8) (o : List UInt8) : List UInt8 := go x (g x 14) (cp x (cEL x + 24) (pRC x (g x 14) + 832) 8 o)
-- why not: p is what `spot` says; if the memory is its own, the reason is e
def no (p e : UInt64) : UInt64 := if p == 0 then 0 - 14 else 0 - e
-- the process that runs has ended with status s: 0 to 255, or 256 if it was stopped
def over (x : List UInt8) (s : UInt64) (o : List UInt8) : List UInt8 :=
  let i := g x 14;
  if i == 0 then leave x (if s == 0 || s == 256 then o else say x 17 s 14 o) else go x (i - 1) (ce x 14 (i - 1) (reg x (i - 1) 2 s (reg x (i - 1) 0 0 o)))
/- ---- keys. Each look at the firmware's keyboard is a record 12, and Ctrl+C ends the command before anything else is done with the key -/
-- the key that was just found is kept, if `keys:` was typed and its place is free
def take (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let p := 32 + g x 29 % 8;
  if g x 28 % 2 == 0 || g x 2 == 0 || g x p != 0 then o else ce x p (g x 2) (ce x 29 (g x 29 + 1) o)
-- request 6 is answered with a key k; the time of the command begins anew
def hand (x : List UInt8) (k : UInt64) (o : List UInt8) : List UInt8 := go x (g x 14) (reg x (g x 14) 2 k (reg x (g x 14) 0 1 (ce x 15 0 o)))
-- request 6: wait at most a ms for a key. Who asks must have `keys:` itself, typed or given to it. The keys that are kept belong to the command: they go to whoever asks next. We have just looked; an older key goes first. Each round more takes 50 ms
def waits (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let p := 32 + g x 31 % 8;
  if l8 x 976 % 2 == 0 then answer x (0 - 13) o else
  if 10000 < rg x 7 then answer x (0 - 22) o else
  if g x p != 0 then hand x (g x p) (ce x p 0 (ce x 31 (g x 31 + 1) (take x o))) else
  if g x 2 != 0 then hand x (g x 2) o else
  if rg x 7 ≤ 50 * g x 40 then answer x 0 (ce x 15 0 o) else
  nxt x 12 (pRC x (g x 14) + 832) 472 (rcd x 12 1 0 0 (ce x 40 (g x 40 + 1) o))
def asks (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := g x 14;
  let k := rg x 0;
  let a := rg x 7;
  let b := rg x 6;
  if k == 0 then over x (a % 256) o else
  if k == 1 then
    (let p := spot x i b 512 1;
     if p != 0 && may 9 x 720 (l8 x 704) a == 1 then told x (cp x (bLK x) p 512 (fetch x a o)) else answer x (no p 13) o) else
  if k == 2 then
    (let p := spot x i b 512 0;
     if p != 0 && may 9 x 848 (l8 x 712) a == 1 then told x (store x a (cp x p (bLK x) 512 o)) else answer x (no p 13) o) else
  if k == 3 then
    (let p := spot x i a b 0;
     if p != 0 && b ≤ 4096 then answer x 0 (raw x p b 7 o) else answer x (no p 22) o) else
  if k == 4 then
    (let p := spot x i a 312 0;
     if p != 0 && i < 3 then nxt x 10 (pRC x i + 832) 784 (cp x p (pRC x i + 1304) 312 o) else answer x (no p 11) o) else
  if k == 5 then (if l8 x 712 == 0 then answer x (0 - 13) o else told x (rcd x 14 (g x 9) 0 0 o))
  else answer x (0 - 38) o
-- may the new one have the word at 1288? No other bits than these two. With `share:` in our own word, at 976: `keys:` only if we have it. Without `share:`: no right at all
def mayGive (x : List UInt8) : UInt64 :=
  if 3 < l8 x 1288 then 0 else
  if l8 x 976 / 2 % 2 == 1 then (if l8 x 1288 % 2 ≤ l8 x 976 % 2 then 1 else 0) else
  if l8 x 1288 == 0 && l8 x 1016 == 0 && l8 x 1024 == 0 then 1 else 0
-- another process. At 984: where its code is and how long, where its input is and how long, its rights as in our own table, and the word of the others. The spaces must lie in ours, and `mayGive` must say 1
def child (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := g x 14;
  let c := l8 x 992;
  let n := l8 x 1008;
  let p := spot x i (l8 x 984) c 0;
  let q := spot x i (l8 x 1000) n 0;
  if i < 3 && p != 0 && q != 0 && c ≤ 0x1FF000 && n ≤ 0x100000 && l8 x 1016 ≤ 8 && l8 x 1024 ≤ 8 && part 9 x 720 (l8 x 704) 1032 (l8 x 1016) == 1 && part 9 x 848 (l8 x 712) 1160 (l8 x 1024) == 1 && mayGive x == 1 then
    begin' x (i + 1) n (pk x (pRC x (i + 1) + 1296) (l8 x 1288) (cp x (pRC x i + 1336) (pRC x (i + 1) + 1024) 272 (cp x q (mEM x (i + 1) + 0x200000) n (cp x p (mEM x (i + 1)) c (zer x (mEM x (i + 1)) 0x4000000 o)))))
  else answer x (if c ≤ 0x1FF000 && n ≤ 0x100000 && l8 x 1016 ≤ 8 && l8 x 1024 ≤ 8 then (if p == 0 then 0 - 14 else no q 13) else 0 - 7) o
def why (x : List UInt8) : UInt64 :=
  let n := rg x 18;
  let e := rg x 19;
  if n == 14 then (if e / 16 % 2 == 1 then 12 else if e / 2 % 2 == 1 then 11 else 10) else if n == 13 then 13 else if n == 6 then 14 else if n == 0 then 15 else 16
-- a process has left ring 3. 200: 50 ms each. Every 50 ms, at each interrupt and at each request 6 we look for a key
def left (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let v := rg x 18;
  let t := rg x 22;
  let s := g x 15;
  if rg x 21 % 4 != 3 || v == 18 || v == 8 || v == 2 then halt x o else      -- 18: the processor reports an error of the hardware; 8 cannot come from ring 3; 2 is for the firmware, which did not see it
  if v == 15 then go x (g x 14) o else      -- an interrupt that was none: some firmware lets the APIC report it here
  if v < 32 then over x 256 (say x (why x) 0 12 o) else
  let q := if s == 0 then ce x 15 t (ce x 16 t o) else o;
  if s != 0 && 200 * g x 6 < t - s then quit x 8 (if v == 128 then q else rcd x 10 v 0 0 q) else
  if v != 128 then nxt x 11 0 0 (rcd x 12 0 0 0 (rcd x 10 v 0 0 q)) else
  if rg x 0 == 6 || (s != 0 && g x 6 < t - g x 16) then nxt x 12 (pRC x (g x 14) + 832) 472 (rcd x 12 0 0 0 (ce x 40 0 (ce x 16 t q))) else asks x q
def resume (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 2 / 65536 == 3 then quit x 9 o else go x (g x 14) (take x o)
/- ---- the start: page tables of the four processes, the gates, and our disk: the only one whose first block begins with `SANDBOX DISK` -/
def tables (x : List UInt8) (i : UInt64) (o : List UInt8) : List UInt8 :=
  let r := g x 8;
  nxt x 1 0 0 (ce x 11 i (run x 4 50 (pk x 48 5632 (pk x 40 (rev8 x (r + mEM x i + 0x1400000)) (pk x 32 (rev8 x (r + mEM x i + 0x400000)) (pk x 24 (rev8 x (r + mEM x i + 0x200000)) (pk x 16 (rev8 x (r + mEM x i)) (pk x 8 (rev8 x (g x 7)) (pk x 0 (rev8 x (r + tAB x i)) o)))))))))
def disk (x : List UInt8) (i : UInt64) (o : List UInt8) : List UInt8 := if i < g x 5 then nxt x 13 (iNF x + 32 + 48 * i) 32 (ce x 11 i o) else if 600 ≤ g x 9 then halt x o else
  nxt x 18 (bLK x) 560 (cp x (iNF x + 64 + 48 * g x 9) (bLK x + 544) 16 (load x 1 (pk x (bLK x + 536) (g x 10 + 1 - g x 23) (pk x (bLK x + 528) (g x 23) (pk x (bLK x + 520) (g x 10 + 1) (pk x (bLK x + 512) 0 o))))))
def made (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := g x 11;
  if g x 1 != 16384 || 3 < i then halt x o else
  let q := cp x (oUT x) (tAB x i) 16384 o;
  if i < 3 then tables x (i + 1) q else
  nxt x 2 0 0 (run x 5 24 (pk x 16 (rev8 x (g x 7 + 0x4000)) (pk x 8 (rev8 x (g x 7 + 0x21000)) (pk x 0 (rev8 x (g x 7 + 0x8100)) q))))
def gates (x : List UInt8) (o : List UInt8) : List UInt8 :=
  if g x 1 != 4256 then halt x o else nxt x 16 0 0 (ce x 11 0 (ce x 9 0xFFFFFFFF (rcd x 13 (oUT x + 160) 0x9000 4096 (rcd x 13 (oUT x + 56) 0x8100 104 (rcd x 13 (oUT x) 0x8000 56 o)))))
-- the firmware's driver for the old IDE mode may miss an error (base.lean)
def note (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 25 == 1 then say x 20 0 14 o else o
-- block 1, at 512: `SANDBOX LIMITS` and two 0, then the limits. Whatever they say: nothing outside of the disk (the space at 1024), and nothing to write up to the end of partition 1 (the space at 1040), where the system itself, this table and the partitions stand; and each space to write must be whole physical sectors, of which the firmware tells at 1056 and 1064, at least 8 blocks: some firmware says 0 or 1 where the disk has more
def limits (x : List UInt8) (o : List UInt8) : List UInt8 :=
  if l8 x 512 == 0x20584F42444E4153 && l8 x 520 == 0x5354494D494C && l8 x 528 ≤ 8 && l8 x 536 ≤ 8 && part 9 x 1024 1 544 (l8 x 528) == 1 && part 9 x 1040 1 672 (l8 x 536) == 1 then
    (let l := if l4 x 1064 == 0 then 0 else l8 x 1056 % l4 x 1064;
    let z := if l4 x 1064 < 8 then 8 else l4 x 1064;
    if whole 9 x 672 (l8 x 536) l z == 1 then prompt x (note x (say x 2 0 7 (cp x (bLK x + 16) (lIM x) 272 (ce x 26 l (ce x 27 z o))))) else halt x (say x 21 z 12 o))
  else halt x (say x 19 0 12 o)
-- only a whole disk with blocks of 512 bytes, which is there and may be written
def dev (x : List UInt8) (o : List UInt8) : List UInt8 :=
  if rd x 517 != 0 && rd x 518 == 0 && rd x 519 == 0 && l4 x 524 == 512 then nxt x 14 (bLK x) 512 (rcd x 4 (g x 11) 0 0 (ce x 24 (l8 x 536) (ce x 22 (l8 x 528) o))) else disk x (g x 11 + 1) o
def mark (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := g x 11;
  if l8 x 512 == 0x20584F42444E4153 && l4 x 520 == 0x4B534944 then
    (if g x 9 != 0xFFFFFFFF || rd x 1022 != 0x55 || rd x 1023 != 0xAA || l4 x 966 < 2 || g x 22 < l4 x 966 + l4 x 970 then halt x o else nxt x 16 0 0 (ce x 23 (l4 x 966 + l4 x 970) (ce x 11 (i + 1) (ce x 9 i (ce x 10 (g x 22) (ce x 25 (g x 24) o))))))
  else disk x (i + 1) o
def m (x : List UInt8) : List UInt8 :=
  let f := g x 4;
  if f == 8 then left x [] else if f == 11 then resume x [] else if f == 12 then (if g x 2 / 65536 == 3 then quit x 9 [] else if rg x 0 == 6 then waits x [] else asks x (take x [])) else if f == 10 then child x [] else
  if f == 3 then key x [] else if f == 4 then line x [] else if f == 6 then again x [] else if f == 5 then fat x [] else if f == 7 then more x [] else if f == 9 then program x [] else
  if f == 0 then nxt x 15 0 0 (cp x (iNF x) (cEL x + 40) 32 []) else if f == 15 then tables x 0 [] else if f == 1 then made x [] else if f == 2 then gates x [] else
  if f == 13 then dev x [] else if f == 14 then mark x [] else if f == 16 then disk x (g x 11) [] else if f == 18 then limits x [] else if f == 17 then grant x [] else if f == 19 then settled x [] else halt x []

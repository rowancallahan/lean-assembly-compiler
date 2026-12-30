-- SPDX-License-Identifier: GPL-2.0-only
-- drive: what the machine does next. It is started again and again by a small base (start/base.lean), which decides nothing: it does what the records say, one after the other. All that is large stays in the base's memory; here come only numbers and a few bytes.
-- Input: 48 cells of 8 bytes, low one first; then the bytes that were asked for (from 384 on). Cells: 0 the last program gave up, 1 the length of its output, 2 how many sectors could not be read, 3 the key; the others are ours, see below
-- Output: records of 16 bytes, three numbers a b c of 4 bytes and a fourth: 1 copy c bytes from a to b   2 write the 8 bytes b c to a   3 run program a on b bytes at 0   4 read c bytes from sector b of device a to sEC   5 wait for a key
--   6 + 256 * z: copy c lines of z bytes from a to the screen, from line b on   7 halt. The last record is always 3 with program 15, this one, or 7
-- Our cells: 4 what comes next, 5 columns, 6 rows, 7 length of step's state, 8 of what step gives to a tool, 9 number of the command, 10 work, 11 how much is allowed
--   12 length of the path, 13 how long the answer may be, 14 where it goes, 15 what for: 0 step, 1 find, does it exist? 2 find, one directory
--   16 volume, 17 a directory? 18 which name, 19 how many, 20 length of the question, 21 rounds, 22 sectors of the table in it, 23 fat or dir, 24 the first sector behind the tables, 25 device
--   26 directories left, 27 room, 28 bytes written, 29 length of the list of directories, 30 how far looked; the first line to draw, 31 length of the volumes' heads, 32 how much step allows
--   33 width and 34 height of a letter, 35 bytes in a line of the screen, 36 red first? 37 was something drawn? 38 row, 39 volumes, 40 lines, of `sort` or to draw, 41 tool, 42 devices, 43 length of a sector, 44 how many, 45 a 2, 46 size of the file, 47 sector
-- stdin: yes
/- ---- the memory of the base -/
def oUT (x : List UInt8) : UInt64 := 0x200000
def cEL (x : List UInt8) : UInt64 := 0x1200000
def iNF (x : List UInt8) : UInt64 := 0x1300000
def pTH (x : List UInt8) : UInt64 := 0x1310000
def nAM (x : List UInt8) : UInt64 := 0x1311000
def hED (x : List UInt8) : UInt64 := 0x1312000
def mAP (x : List UInt8) : UInt64 := 0x1314000
def sEC (x : List UInt8) : UInt64 := 0x1320000
def fNT (x : List UInt8) : UInt64 := 0x1340000
def oLD (x : List UInt8) : UInt64 := 0x1350000
def nEW (x : List UInt8) : UInt64 := 0x1360000
def sTA (x : List UInt8) : UInt64 := 0x1400000
def eVE (x : List UInt8) : UInt64 := 0x1500000
def qUE (x : List UInt8) : UInt64 := 0x1600000
def tXT (x : List UInt8) : UInt64 := 0x1800000
def tOD (x : List UInt8) : UInt64 := 0x1A00000
def cAC (x : List UInt8) (s : UInt64) : UInt64 := 0x1C00000 + s % 4096 * 1024
/- ---- numbers -/
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
def b4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p * 16777216 + rd x (p + 1) * 65536 + rd x (p + 2) * 256 + rd x (p + 3)
def g (x : List UInt8) (i : UInt64) : UInt64 := l4 x (8 * i) + l4 x (8 * i + 4) * 4294967296
-- a number of 4 bytes, the other way round
def rev (x : List UInt8) (a : UInt64) : UInt64 := a / 16777216 % 256 + a / 65536 % 256 * 256 + a / 256 % 256 * 65536 + a % 256 * 16777216
def least (x : List UInt8) (a b : UInt64) : UInt64 := if a < b then a else b
/- ---- records -/
def w4 (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
def rcd (x : List UInt8) (k a b c : UInt64) (o : List UInt8) : List UInt8 := w4 x k (w4 x c (w4 x b (w4 x a o)))
def cp (x : List UInt8) (a b n : UInt64) (o : List UInt8) : List UInt8 := rcd x 1 a b n o
def pk (x : List UInt8) (a s : UInt64) (o : List UInt8) : List UInt8 := rcd x 2 a s (s >>> 32) o
def ce (x : List UInt8) (i s : UInt64) (o : List UInt8) : List UInt8 := pk x (cEL x + 8 * i) s o
def run (x : List UInt8) (k n : UInt64) (o : List UInt8) : List UInt8 := rcd x 3 k n 0 o
def halt (x : List UInt8) (o : List UInt8) : List UInt8 := rcd x 7 0 0 0 o
-- go on with phase f, and see n bytes from a on
def nxt (x : List UInt8) (f a n : UInt64) (o : List UInt8) : List UInt8 := run x 15 (384 + n) (cp x a 384 n (cp x (cEL x) 0 384 (ce x 4 f o)))
/- ---- the command line. n: length of its event, s: of its state -/
def step (x : List UInt8) (n s : UInt64) (o : List UInt8) : List UInt8 :=
  if 1048576 < 4 + n + s then halt x o else nxt x 4 (oUT x) 300 (run x 0 (4 + n + s) (cp x (sTA x) (4 + n) s (cp x (eVE x) 4 n (pk x 0 (rev x n) o))))
-- an event of one byte
def tell (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 := step x 1 (g x 7) (pk x (eVE x) b o)
-- an answer: a 2, and n bytes, which are there already
def came (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 := step x (n + 1) (g x 7) (cp x (cEL x + 360) (eVE x) 1 (ce x 45 2 o))
-- a tool, on what is at eVE
def tool (x : List UInt8) (t n : UInt64) (o : List UInt8) : List UInt8 := nxt x 6 0 0 (run x (if t < 8 then t else t + 9) n (cp x (eVE x) 0 n o))
/- ---- what is at a path: `path`; for each name `dir` and `once`; then `fat`, or `dir` and `list` -/
-- the path has n bytes; w: what for, m: how long the answer may be, t: where it goes
def look (x : List UInt8) (n w m t : UInt64) (o : List UInt8) : List UInt8 :=
  nxt x 10 (oUT x) 8 (run x 11 (g x 31 + n) (cp x (pTH x) (g x 31) n (cp x (hED x) 0 (g x 31) (ce x 12 n (ce x 13 m (ce x 14 t (ce x 15 w (ce x 2 0 o))))))))
-- `find`: the list of directories has n bytes; the next one
def dirs (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 := nxt x 18 (tOD x) 256 (ce x 29 n o)
-- `find`: `tree` for one directory; y is 1 if it has a text, of n bytes
def tree (x : List UInt8) (y n : UInt64) (o : List UInt8) : List UInt8 :=
  let l := g x 29;
  let a := g x 26;
  let r := g x 27;
  if 1048576 < 7 + l + n then tell x 0 o else
  nxt x 19 (oUT x) 60000 (ce x 30 0 (run x 14 (7 + l + n) (cp x (tXT x) (7 + l) n (pk x (6 + l) 0 (cp x (tOD x) 6 l
    (pk x 0 (y + a / 256 * 256 + a % 256 * 65536 + r / 65536 * 16777216 + r / 256 % 256 * 4294967296 + r % 256 * 1099511627776) o))))))
-- nothing is there; c: the work so far
def fail (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 := if g x 15 == 2 then tree x 0 0 (ce x 10 c o) else tell x 0 o
-- `find` begins with the directory of the path
def begin' (x : List UInt8) (o : List UInt8) : List UInt8 :=
  dirs x (g x 12 + 1) (ce x 11 (g x 10 + 500000000) (ce x 26 999 (ce x 27 500000 (ce x 28 0 (pk x (tOD x + g x 12) 10 (cp x (pTH x) (tOD x) (g x 12) o))))))
def found (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 := if g x 15 == 0 then came x n o else if g x 15 == 1 then begin' x o else tree x 1 n o
def big (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 15 == 0 then tell x 1 o else if g x 15 == 1 then begin' x o else tree x 0 0 o
-- program p on the question of n bytes; k: rounds so far, t: how many of its sectors are of the table, c: the work
def ask (x : List UInt8) (p n k t c : UInt64) (o : List UInt8) : List UInt8 :=
  if g x 11 < c then fail x c o else if 1048576 < n then fail x c o else
  nxt x 12 (oUT x) 8 (run x p n (cp x (qUE x) 0 n (ce x 23 p (ce x 20 n (ce x 21 (k + 1) (ce x 22 t (ce x 10 (c + k * k + 90 * t * k) o)))))))
-- name i: is it there once? Behind the last one: what is at the path?
def name (x : List UInt8) (i : UInt64) (o : List UInt8) : List UInt8 :=
  if i < g x 19 then ask x 10 (1 + 11 * i) 0 0 (g x 10) (cp x (nAM x + 1) (qUE x + 1) (11 * i) (pk x (qUE x) i (ce x 18 i o)))
  else ask x (if g x 17 == 1 then 10 else 8) (1 + 11 * g x 19) 0 0 (g x 10) (cp x (nAM x) (qUE x) (1 + 11 * g x 19) (ce x 18 i o))
-- an answer of fat, dir; one of a wrong length counts as none. A file is read before it is compared with the room there is (at f == 17), so that an unreadable one is always called that
def got (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let n := g x 1;
  let k := rd x 384;
  let s := b4 x 386;
  let z := rd x 385 * 512;
  if g x 0 != 0 || n == 0 || k == 0 || 2 < k then fail x (g x 10) o else
  if k == 1 then (if n == 5 then nxt x 13 (cAC x (b4 x 385)) 16 (ce x 47 (b4 x 385) o) else fail x (g x 10) o) else
  if g x 18 < g x 19 then
    (if 1048576 < n + 10 then fail x (g x 10) o else nxt x 14 (oUT x) 8 (run x 13 (n + 10) (cp x (oUT x + 1) 11 (n - 1) (cp x (nAM x + 1 + 11 * g x 18) 0 11 o)))) else
  if g x 17 == 1 then
    (if 1048577 < n then fail x (g x 10) o else nxt x 15 0 0 (run x 12 (n - 1) (cp x (oUT x + 1) 0 (n - 1) o))) else
  if n < 6 || z == 0 || n != 6 + (s + z - 1) / z * 4 then fail x (g x 10) o else if 900000 < s then big x o else nxt x 16 (oUT x) n (ce x 46 s o)
-- the sector s goes behind the question
def more (x : List UInt8) (s c : UInt64) (o : List UInt8) : List UInt8 :=
  let n := g x 20;
  ask x (g x 23) (n + 516) (g x 21) (if s < g x 24 then g x 22 + 1 else g x 22) c (cp x (cAC x s + 16) (qUE x + n + 4) 512 (pk x (qUE x + n) (rev x s) o))
-- it may be kept since it was read for this command; cells 48 and 49 are the marks at its place
def sect (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let s := g x 47;
  let k := g x 9 * 256 + g x 16;
  if g x 48 == k && g x 49 == s then more x s (g x 10) o else
  nxt x 21 0 0 (cp x (sEC x) (cAC x s + 16) 512 (rcd x 4 (g x 25) s 512 (pk x (cAC x s + 8) s (pk x (cAC x s) k o))))
-- was it read? If not, its place gets no mark, before anything else happens
def sent (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 2 != 0 then fail x (g x 10 + 100000000) (pk x (cAC x (g x 47)) 0 o) else more x (g x 47) (g x 10 + 100000) o
-- the clusters of a file: the numbers of their sectors are at p .. e - 1; a: bytes so far, z: of a cluster. 2100 are enough for 900000 bytes; so no input makes the answer of `drive` too long
def file : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, e, a, z, o => o
  | n + 1, x, p, e, a, z, o => if p < e then file n x (p + 4) e (a + z) z (cp x (sEC x) (g x 14 + a) (least x z (g x 46 - a)) (rcd x 4 (g x 25) (b4 x p) z o)) else o
-- where the first c is in i .. e - 1, or e
def upto : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e => i
  | n + 1, x, c, i, e => if i < e then (if rd x i == c then i else upto n x c (i + 1) e) else i
-- `tree` gave the list of directories, a 0, and a text; the 0 is looked for in pieces of 60000 bytes. All texts together are at most 500058 bytes; they are compared with the room there is at the end
def part (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := upto (len' x) x 0 384 60384;
  let n := g x 30 + (i - 384);
  if g x 0 != 0 || g x 1 ≤ n then tell x 0 o else
  if i == 60384 then nxt x 19 (oUT x + n) 60000 (ce x 30 n o) else
  let k := g x 1 - n - 1;
  let a := g x 28 + k;
  let q := ce x 28 a (cp x (oUT x + n + 1) (eVE x + 1 + g x 28) k (cp x (oUT x) (tOD x) n o));
  if n == 0 then (if g x 32 < a then tell x 1 q else came x a q) else dirs x n (ce x 26 (g x 26 - 1) (ce x 27 (g x 27 - least x k (g x 27)) q))
/- ---- the picture. A row that is as it was is not drawn again. The old rows are at 384, the new ones 65536 behind them -/
def same : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 1
  | n + 1, x, i, e => if i < e then (if rd x i == rd x (i + 65536) then same n x (i + 1) e else 0) else 1
-- the first row from a on, before e, that has changed (y is 0) or not (1); r: bytes in a row
def row : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, a, e, r, y => a
  | n + 1, x, a, e, r, y => if a < e then (if (if g x 37 == 0 then 0 else same (len' x) x (384 + a * r) (384 + a * r + r)) == y then a else row n x (a + 1) e r y) else a
def draw (x : List UInt8) (a z : UInt64) (o : List UInt8) : List UInt8 := nxt x 7 (oLD x) (65536 + z) (ce x 38 a o)
def key (x : List UInt8) (o : List UInt8) : List UInt8 := nxt x 8 0 0 (rcd x 5 0 0 0 o)
def show' (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let c := g x 5 + 2;
  let z := g x 6 * c * 2;
  let f := g x 33;
  let h := g x 34;
  let w := c * f * 4;
  let a := row 256 x (g x 38) (g x 6) (2 * c) 0;
  if g x 0 != 0 || 1048576 < w * h then halt x o else
  if a == g x 6 then key x (ce x 37 1 (cp x (nEW x) (oLD x) z o)) else
  let e := row 256 x (a + 1) (least x (g x 6) (a + 1048576 / (w * h))) (2 * c) 1;
  let y := a * h;
  let n := (e - a) * h;
  let l := 95 * f * h;
  nxt x (if g x 36 == 0 then 20 else 9) 0 0 (ce x 40 n (ce x 30 y (ce x 38 e (run x 9 (7 + l + z) (cp x (nEW x) (7 + l) z (cp x (fNT x + 2) 7 l
    (pk x 0 (c + f * 256 + h * 65536 + y / 256 * 16777216 + y % 256 * 4294967296 + n / 256 * 1099511627776 + n % 256 * 281474976710656) o)))))))
-- red first: `swap` turns the lines around. Nothing is drawn before the program that made it has ended well
def around (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 0 != 0 then halt x o else nxt x 20 0 0 (run x 16 (g x 1) (cp x (oUT x) 0 (g x 1) o))
-- the lines are ready: to the screen, and on with the next row
def paint (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let c := g x 5 + 2;
  if g x 0 != 0 then halt x o else nxt x 7 (oLD x) (65536 + g x 6 * c * 2) (rcd x (6 + 256 * (c * g x 33 * 4)) (oUT x) (g x 30) (g x 40) o)
/- ---- the start: the screen, then every device: is it a FAT32 volume? -/
def dev (x : List UInt8) (i n s : UInt64) (o : List UInt8) : List UInt8 := if i < n then nxt x 2 (iNF x + 32 + 16 * i) 16 (ce x 25 i o) else step x 0 s o
-- lines y .. h - 1 of the screen are black, 64 at a time
def wipe : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, y, h, w, o => o
  | n + 1, x, y, h, w, o => if y < h then wipe n x (y + 64) h w (rcd x (6 + 256 * w) 0x1C00000 y (least x 64 (h - y)) o) else o
def screen (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let h := l4 x 388;
  let w := l4 x 392 * 4;
  let f := rd x 408;
  let j := rd x 409;
  if f == 0 || j == 0 || 1 < l4 x 396 || 65536 < w || 65536 < h || l4 x 400 < w * h || w < l4 x 384 * 4 || l4 x 384 / f < 47 || h / j < 16 then halt x o else
  let c := least x (l4 x 384 / f - 2) 253;
  let r := least x (least x (h / j) 255) (30000 / (c + 2));      -- the rows have at most 60000 bytes; below them the screen stays black
  let s := 10 + r * (c + 2) * 2;
  dev x 0 (l4 x 404) s (wipe 1024 x 0 h w (pk x (sTA x) (c + r * 256 + 83886080)
    (ce x 5 c (ce x 6 r (ce x 7 s (ce x 31 1 (ce x 33 f (ce x 34 j (ce x 35 w (ce x 36 (1 - l4 x 396) (ce x 42 (l4 x 404) o)))))))))))
def device (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := g x 25;
  let z := l4 x 388;
  if l4 x 384 == 0 then dev x (i + 1) (g x 42) (g x 7) o else
  let q := ce x 43 z (ce x 44 (if l4 x 396 == 0 && l4 x 392 != 4294967295 then l4 x 392 + 1 else 4294967295) o);
  if 512 ≤ z && z ≤ 65536 then nxt x 3 (sEC x) 512 (rcd x 4 i 0 z (ce x 2 0 q)) else nxt x 3 (sEC x) 512 (ce x 2 1 q)
-- the first sector, at 384, looks like FAT32: 1. If not, it is perhaps a partition table
def like (x : List UInt8) : UInt64 :=
  let k := rd x 396;
  if rd x 894 == 0x55 && rd x 895 == 0xAA && rd x 395 == 0 && (k == 2 || k == 4 || k == 8 || k == 16) && rd x 400 != 0 && rd x 401 == 0 && rd x 402 == 0 && rd x 406 == 0 && rd x 407 == 0 then 1 else 0
-- what `path` gets to know of a volume, 15 bytes; which device it is, and where its tables end. Only the first 254 have a number
def volume (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let i := g x 25;
  let v := g x 39;
  let a := g x 44;
  let h := g x 31;
  if g x 2 == 0 && like x == 0 then dev x (i + 1) (g x 42) (g x 7) o else
  let q := cp x (cEL x + 312) (hED x) 1 (ce x 39 (least x (v + 1) 255) o);
  if 253 < v then dev x (i + 1) (g x 42) (g x 7) q else
  dev x (i + 1) (g x 42) (g x 7) (ce x 31 (h + 15) (
    if g x 2 == 0 then
      pk x (mAP x + 16 * v + 8) (rd x 398 + rd x 399 * 256 + rd x 400 * l4 x 420) (pk x (mAP x + 16 * v) i
        (pk x (hED x + h + 8) (a / 16777216 + rd x 395 * 256 + rd x 396 * 65536 + l4 x 416 * 16777216) (pk x (hED x + h) (1 + g x 43 * 256 + a % 16777216 * 1099511627776) q)))
    else pk x (hED x + h) 0 (pk x (hED x + h + 8) 0 q)))
/- ---- what was wanted -/
-- `step` wants a file: how much it may have, 4 bytes, and its path, of n bytes; one that ends in `//` is for `find`
def open' (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 :=
  let q := cp x (oUT x + 9) (pTH x) n (ce x 32 (b4 x 389) (ce x 9 (g x 9 + 1) (ce x 10 0 (ce x 11 1000000000 o))));
  if 254 < n || 900000 < b4 x 389 then halt x q else
  if 1 < n && rd x (392 + n) == 47 && rd x (391 + n) == 47 then look x (n - 1) 1 1048576 (tXT x) q else look x n 0 (b4 x 389) (eVE x + 1) q
-- `step` wants a tool: its number, and its input, of n bytes. The tools from 8 on are the programs from 17 on. Whether there is one is for the base to say
def start (x : List UInt8) (n : UInt64) (o : List UInt8) : List UInt8 :=
  let t := rd x 389;
  let q := ce x 8 n (ce x 41 t (cp x (oUT x + 6) (eVE x) n o));
  if t == 0 || 246 < t || 1048576 < n then halt x q else if t == 5 then nxt x 5 (eVE x + 1) 60000 (ce x 30 1 (ce x 40 0 q)) else tool x t n q
-- `step` has answered: a byte, what is wanted; 4 bytes, the length of what belongs to it; that; its state
def wants (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let k := rd x 384;
  let n := b4 x 385;
  let s := g x 1 - 5 - n;
  if g x 0 != 0 || g x 1 < 5 + n || 1048576 < s then halt x o else
  let q := ce x 7 s (cp x (oUT x + 5 + n) (sTA x) s o);
  if k == 0 && n == g x 6 * (g x 5 + 2) * 2 then draw x 0 n (cp x (oUT x + 5) (nEW x) n q) else
  if k == 1 && 3 < n then open' x (n - 4) q else
  if k == 2 && 0 < n then start x (n - 1) q else
  if k == 4 then step x 0 s q else halt x q
def newl : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, k => k
  | n + 1, x, i, e, k => if i < e then newl n x (i + 1) e (if rd x i == 10 then k + 1 else k) else k
-- `sort` gets no more than 100000 lines; they are counted in pieces of 60000 bytes
def lines (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let n := g x 8;
  let i := g x 30;
  let k := newl (len' x) x 384 (384 + (if n < i then 0 else least x (n - i) 60000)) (g x 40);
  if i + 60000 < n then nxt x 5 (eVE x + i + 60000) 60000 (ce x 30 (i + 60000) (ce x 40 k o)) else if 100000 < k then tell x 1 o else tool x 5 n o
def ended (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let n := g x 1;
  if g x 0 != 0 || 900000 + (if g x 41 == 2 then 0 else 1) < n then tell x 1 o else came x n (cp x (oUT x) (eVE x + 1) n o)
def meant (x : List UInt8) (o : List UInt8) : List UInt8 :=
  let k := rd x 384;
  let n := g x 1 - 1;
  if g x 0 != 0 || k == 0 then fail x (g x 10) o else
  if k == 2 then (if g x 32 < n then tell x 1 o else came x n (cp x (oUT x + 1) (eVE x + 1) n o)) else
  nxt x 11 (mAP x + 16 * rd x 385) 16 (cp x (oUT x + 3) (nAM x) (1 + 11 * rd x 387) (ce x 16 (rd x 385) (ce x 17 (rd x 386) (ce x 19 (rd x 387) o))))
def m (x : List UInt8) : List UInt8 :=
  let f := g x 4;
  let n := g x 1;
  if f == 13 then sect x [] else if f == 12 then got x [] else if f == 21 then sent x [] else
  if f == 0 then nxt x 1 (iNF x) 26 (cp x (fNT x) (iNF x + 24) 2 []) else
  if f == 1 then screen x [] else if f == 2 then device x [] else if f == 3 then volume x [] else
  if f == 4 then wants x [] else if f == 5 then lines x [] else if f == 6 then ended x [] else if f == 7 then show' x [] else if f == 9 then around x [] else if f == 20 then paint x [] else
  if f == 8 then (if g x 3 == 0 || 255 < g x 3 then key x [] else tell x (g x 3) []) else
  if f == 10 then meant x [] else
  if f == 11 then name x 0 (ce x 25 (g x 48) (ce x 24 (g x 49) [])) else
  if f == 14 then (if g x 0 == 0 && rd x 384 == 1 then name x (g x 18 + 1) [] else fail x (g x 10) []) else
  if f == 15 then (if g x 0 != 0 then fail x (g x 10) [] else if g x 13 < n then big x [] else found x n (cp x (oUT x) (g x 14) n [])) else
  if f == 16 then nxt x 17 0 0 (file 2100 x 390 (len x) 0 (rd x 385 * 512) (ce x 2 0 [])) else
  if f == 17 then (if g x 2 != 0 then fail x (g x 10 + 100000000) [] else if g x 13 < g x 46 then big x [] else found x (g x 46) []) else
  if f == 18 then (let k := upto (len' x) x 10 384 640 - 384; look x k 2 500000 (tXT x) (cp x (tOD x) (pTH x) k [])) else
  if f == 19 then part x [] else halt x []

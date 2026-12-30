-- SPDX-License-Identifier: GPL-2.0-only
-- step: one step of the command line. It is called again and again; `drive` keeps the state and does what it asks for.
-- Input: length of the event (4 bytes, high one first), the event, the state. Output: what is wanted (a byte), length of what belongs to it (4 bytes), that, the new state.
-- Wanted: 0 a key; with it the picture, `rows` rows of cells   1 a file: the most bytes it may have (4 bytes), its path   2 a tool: its number, its input   4 nothing, go on
-- Event: for 0 the key; for 1 a 0: no such file, a 1: too long, or a 2 and its bytes; for 2 a 1: output too long, or a 2 and its output; for 4 nothing
-- State: columns, rows, rows of the line typed last, phase; the line or its tape, 0; what will be said about statuses, 0; a text, its length first; rows of cells
--   While a key is wanted: the third byte is how many rows a page has, the text is where the page begins that was shown last (4 bytes), and the last output; or nothing
-- A row is columns + 2 cells of two bytes, a letter and its look: 0 nothing, 1 plain, 2 dim, 3 .. 6 the bars: typed, output, message, more
-- The tape: 3 and a tool, 1 and a word, 2 and the file behind `<`, for each command in the order they stand in the line
-- lib: Text Args Print Files
-- stdin: yes
def p4 (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o (a >>> 24)) (a >>> 16)) (a >>> 8)) a
/- ---- cells. c: columns, w: the bar's look, p: how many cells the line has so far -/
def cel (x : List UInt8) (c w p l k : UInt64) (o : List UInt8) : List UInt8 :=
  if p == 0 then put (put o l) k else if p % c == 0 then put (put (put (put (put (put o 43) 2) 0) w) l) k else put (put o l) k
def pad (x : List UInt8) (c p : UInt64) (o : List UInt8) : List UInt8 := if p == 0 then fill 512 x (2 * c + 2) 0 o else fill 512 x (2 * (c - (p - 1) % c)) 0 o
def hgt (c p : UInt64) : UInt64 := if p == 0 then 1 else (p - 1) / c + 1
def dash : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, w, p, o => o
  | n + 1, x, c, w, p, o => if p % 8 == 7 then cel x c w p 62 2 o else dash n x c w (p + 1) (cel x c w p 45 2 o)
def hexd (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
-- a byte as cells; t is 0 for a space at the end of a line
def byt (x : List UInt8) (c w p b t : UInt64) (o : List UInt8) : List UInt8 :=
  if b == 32 then (if t == 0 then cel x c w p 46 2 o else cel x c w p 32 1 o) else
  if 32 < b && b < 127 then cel x c w p b 1 o else
  if b == 9 then dash 8 x c w p o else
  if b == 13 then cel x c w (p + 1) 114 2 (cel x c w p 92 2 o) else
  cel x c w (p + 3) (hexd (b &&& 15)) 2 (cel x c w (p + 2) (hexd (b >>> 4)) 2 (cel x c w (p + 1) 120 2 (cel x c w p 92 2 o)))
def wid (p b : UInt64) : UInt64 := if b == 9 then 8 - p % 8 else if b == 13 then 2 else if 32 ≤ b && b < 127 then 1 else 4
def wide : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, p => p
  | n + 1, x, i, e, p => if i < e then wide n x (i + 1) e (p + wid p (rd x i)) else p
-- where the spaces at the end of i .. e - 1 begin
def solid : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, t => t
  | n + 1, x, i, e, t => if i < e then solid n x (i + 1) e (if rd x i == 32 then t else i + 1) else t
def drw : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, w, i, e, t, p, o => o
  | n + 1, x, c, w, i, e, t, p, o =>
    if i < e then drw n x c w (i + 1) e t (p + wid p (rd x i)) (byt x c w p (rd x i) (if i < t then 1 else 0) o) else o
-- the line i .. e - 1 as rows; k: a dim letter behind it, 0 for none; in front of the cursor, 95, no space is one at the end
def row (x : List UInt8) (c w i e k : UInt64) (o : List UInt8) : List UInt8 :=
  let p := wide (len' x) x i e 0;
  let q := drw (len' x) x c w i e (if k == 95 then e else solid (len' x) x i e i) 0 (put (put o 0) w);
  if k == 0 then pad x c p q else pad x c (p + 1) (cel x c w p k 2 q)
-- up to 8 letters of s from cell p on
def lit : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, w, p, s, o => o
  | n + 1, x, c, w, p, s, o => if s == 0 then o else lit n x c w (p + 1) (s >>> 8) (cel x c w p (s &&& 255) 1 o)
-- a message: the bytes i .. e - 1, then one of these
def lead (x : List UInt8) (c i e : UInt64) (o : List UInt8) : List UInt8 := drw (len' x) x c 5 i e e 0 (put (put o 0) 5)
def sayU (x : List UInt8) (c p : UInt64) (o : List UInt8) : List UInt8 := pad x c (p + 44) (lit 8 x c 5 (p + 40) 0x5d2e2e20 (lit 8 x c 5 (p + 32) 0x5344524f57204c4f (lit 8 x c 5 (p + 24) 0x4f54207c5b205d45 (lit 8 x c 5 (p + 16) 0x4c4946203c5b2053 (lit 8 x c 5 (p + 8) 0x44524f57204c4f4f (lit 8 x c 5 p 0x54203a6574697277 o))))))
def sayT (x : List UInt8) (c p : UInt64) (o : List UInt8) : List UInt8 := pad x c (p + 31) (lit 8 x c 5 (p + 24) 0x6d656874207374 (lit 8 x c 5 (p + 16) 0x73696c20706c6568 (lit 8 x c 5 (p + 8) 0x203b6c6f6f742068 (lit 8 x c 5 p 0x637573206f6e203a o))))
def sayF (x : List UInt8) (c p : UInt64) (o : List UInt8) : List UInt8 := pad x c (p + 65) (lit 8 x c 5 (p + 64) 0x48 (lit 8 x c 5 (p + 56) 0x5441502f3a31203a (lit 8 x c 5 (p + 48) 0x736b736964206c61 (lit 8 x c 5 (p + 40) 0x7265766573203b77 (lit 8 x c 5 (p + 32) 0x6f6c7320726f2064 (lit 8 x c 5 (p + 24) 0x6567616d6164202c (lit 8 x c 5 (p + 16) 0x6563697774206572 (lit 8 x c 5 (p + 8) 0x656874202c657265 (lit 8 x c 5 p 0x687420746f6e203a o)))))))))
def sayI (x : List UInt8) (c p : UInt64) (o : List UInt8) : List UInt8 := pad x c (p + 32) (lit 8 x c 5 (p + 24) 0x74692065726f6665 (lit 8 x c 5 (p + 16) 0x62207c206120726f (lit 8 x c 5 (p + 8) 0x202c454c4946203c (lit 8 x c 5 p 0x20736465656e203a o))))
def sayB (x : List UInt8) (c p : UInt64) (o : List UInt8) : List UInt8 := pad x c (p + 50) (lit 8 x c 5 (p + 48) 0x7365 (lit 8 x c 5 (p + 40) 0x6e696c2030303030 (lit 8 x c 5 (p + 32) 0x30312074726f7320 (lit 8 x c 5 (p + 24) 0x726f6620726f202c (lit 8 x c 5 (p + 16) 0x7365747962203030 (lit 8 x c 5 (p + 8) 0x30303039206e6168 (lit 8 x c 5 p 0x742065726f6d203a o)))))))
/- ---- output: as many lines as fit in n rows -/
def num : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, a, o => o
  | n + 1, x, a, o => if a < 10 then put (put o (48 + a)) 1 else put (put (num n x (a / 10) o) (48 + a % 10)) 1
def count : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then count n x (nextLine (lineEnd (len' x) x i e) e) e (a + 1) else a
-- a yellow line: how many lines are in i .. e - 1, a and b, which are t letters, how many bytes, `bytes: `, and z
def tally (x : List UInt8) (c i e a b t z : UInt64) (o : List UInt8) : List UInt8 :=
  let l := count (len' x) x i e 0;
  let p := digitCount 20 l;
  let q := p + t + digitCount 20 (e - i);
  let r := lit 8 x c 6 (p + 8) b (lit 8 x c 6 p a (num 20 x l (put (put o 0) 6)));
  pad x c (q + 14) (lit 8 x c 6 (q + 8) z (lit 8 x c 6 q 0x203a736574796220 (num 20 x (e - i) r)))
def more (x : List UInt8) (c i e : UInt64) (o : List UInt8) : List UInt8 := tally x c i e 0x696c2065726f6d20 0x202c73656e 13 0x462d6c727443 o
def early (x : List UInt8) (c i e : UInt64) (o : List UInt8) : List UInt8 := tally x c i e 0x622073656e696c20 0x202c65726f6665 15 0x422d6c727443 o
def out : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, i, e, n, o => o
  | k + 1, x, c, i, e, n, o =>
    if i < e then
      let j := lineEnd (len' x) x i e;
      let z : UInt64 := if j < e then 0 else 37;
      let h := hgt c (wide (len' x) x i j 0 + (if j < e then 0 else 1));
      if h ≤ n then out k x c (nextLine j e) e (n - h) (row x c 4 i j z o) else more x c i e o
    else o
-- where the page from i on ends; f: 1 if a line of it was there. A line that is higher than a page is left out
def stop : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e, n, f => i
  | k + 1, x, c, i, e, n, f =>
    if i < e then
      let j := lineEnd (len' x) x i e;
      let h := hgt c (wide (len' x) x i j 0 + (if j < e then 0 else 1));
      if h ≤ n then stop k x c (nextLine j e) e (n - h) 1 else if f == 0 then nextLine j e else i
    else i
-- where the page before the one at t begins; the first one is at i
def prior : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, t, e, n => i
  | k + 1, x, c, i, t, e, n => let j := stop (len' x) x c i e n 0; if j < t then prior k x c j t e n else i
/- ---- the line that was typed -> its tape. The state s: 1 inside quotes, 2 inside a word, 4 a `<` is allowed, 8 * (what the next word is: 1 a word, 2 a file, 3 a tool), 32 a mistake -/
def next (s b : UInt64) : UInt64 :=
  if s == 32 then 32 else
  if b == 39 then (if s &&& 2 == 0 then ((s &&& 5) ^^^ 1) + 10 else s ^^^ 1) else
  if s &&& 1 == 1 then s else
  if b == 32 then s &&& 29 else
  if b == 60 then (if s >>> 3 == 1 then (if s &&& 4 == 4 then 16 else 32) else 32) else
  if b == 124 then (if s >>> 3 == 1 then 24 else 32) else
  if s &&& 2 == 0 then (s &&& 5) + 10 else s
def scan : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, s => s
  | n + 1, x, i, s => if rd x i == 0 then s else scan n x (i + 1) (next s (rd x i))
-- 1 if the byte b, in state s, begins a word; 1 if it is a letter of one
def opens (s b : UInt64) : UInt64 := if s &&& 2 == 2 then 0 else if b == 39 then 1 else if b == 32 || b == 60 || b == 124 then 0 else 1
def inside (s b : UInt64) : UInt64 := if b == 39 then 0 else if s &&& 1 == 1 then 1 else if b == 32 || b == 60 || b == 124 then 0 else 1
def tape : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, s, o => o
  | n + 1, x, i, s, o =>
    let b := rd x i;
    if b == 0 then o else
    if opens s b == 1 then (if inside s b == 1 then tape n x (i + 1) (next s b) (put (put o (s >>> 3)) b) else tape n x (i + 1) (next s b) (put o (s >>> 3)))
    else if inside s b == 1 then tape n x (i + 1) (next s b) (put o b) else tape n x (i + 1) (next s b) o
/- ---- reading the tape: p is the place of a 1, 2 or 3, or of the 0 at the end -/
def past : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if rd x p < 4 then p else past n x (p + 1)
def after (x : List UInt8) (p : UInt64) : UInt64 := past (len' x) x (p + 1)
-- the first k (1 or 2) of this command, or where the command ends
def seek : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, k, p => p
  | n + 1, x, k, p => if rd x p == k || rd x p == 0 || rd x p == 3 then p else seek n x k (after x p)
def args : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, a => a
  | n + 1, x, p, a => let q := seek (len' x) x 1 p; if rd x q == 1 then args n x (after x q) (a + 1) else a
def size1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, a => a
  | n + 1, x, p, a => let q := seek (len' x) x 1 p; if rd x q == 1 then size1 n x (after x q) (a + (after x q - q)) else a
def word : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, o => o
  | n + 1, x, p, o => let q := seek (len' x) x 1 p; if rd x q == 1 then word n x (after x q) (put (copy (len' x) x (q + 1) (after x q) o) 0) else o
def named : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, s => 0
  | n + 1, x, p, s => if s == 0 then (if rd x p < 4 then 1 else 0) else if rd x p == s &&& 255 then named n x (p + 1) (s >>> 8) else 0
-- the number of the tool, 0 if there is none with this name
def tool (x : List UInt8) (p : UInt64) : UInt64 :=
  if named 8 x p 0x746163 == 1 then 1 else if named 8 x p 0x6f686365 == 1 then 2 else if named 8 x p 0x70657267 == 1 then 3 else
  if named 8 x p 0x64616568 == 1 then 4 else if named 8 x p 0x74726f73 == 1 then 5 else if named 8 x p 0x6377 == 1 then 6 else
  if named 8 x p 0x6c696174 == 1 then 7 else if named 8 x p 0x786568 == 1 then 8 else if rd x p == 115 && named 9 x (p + 1) 0x6d75733635326168 == 1 then 9 else
  if named 8 x p 0x73676e69727473 == 1 then 10 else if named 8 x p 0x706d63 == 1 then 11 else if named 8 x p 0x7564 == 1 then 12 else if named 8 x p 0x706c6568 == 1 then 13 else
  if named 9 x p 0x656d616e65736162 == 1 then 14 else
  if named 8 x p 0x6c6163 == 1 then 15 else
  if named 8 x p 0x656d616e726964 == 1 then 16 else
  if named 8 x p 0x72707865 == 1 then 17 else
  if named 8 x p 0x65736c6166 == 1 then 18 else
  if named 8 x p 0x74736574 == 1 then 19 else
  if named 8 x p 0x65757274 == 1 then 20 else
  if named 8 x p 0x617361 == 1 then 21 else
  if named 8 x p 0x6d75736b63 == 1 then 22 else
  if named 8 x p 0x747563 == 1 then 23 else
  if named 8 x p 0x6464 == 1 then 24 else
  if named 8 x p 0x646e61707865 == 1 then 25 else
  if named 8 x p 0x646c6f66 == 1 then 26 else
  if named 8 x p 0x766e6f6369 == 1 then 27 else
  if named 8 x p 0x6c6e == 1 then 28 else
  if named 8 x p 0x646f == 1 then 29 else
  if named 9 x p 0x646e617078656e75 == 1 then 30 else
  if named 8 x p 0x71696e75 == 1 then 31 else
  if named 9 x p 0x65646f636e657575 == 1 then 32 else
  if named 8 x p 0x736c == 1 then 254 else if named 8 x p 0x646e6966 == 1 then 255 else 0
-- the words of `cat` and `cmp` are files
def filed (t : UInt64) : UInt64 := if t == 1 || t == 11 then 1 else 0
/- ---- the state: s where it begins, a the line or tape, d the statuses, b the text's length, g the rows of cells -/
def ask (x : List UInt8) (k n : UInt64) (o : List UInt8) : List UInt8 := p4 x n (put o k)
def top (x : List UInt8) (s u f : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o (rd x s)) (rd x (s + 1))) u) f
def cells (x : List UInt8) (g : UInt64) (o : List UInt8) : List UInt8 := copy (len' x) x g (len x) o
-- an empty line, no statuses, no text; the rows; more rows come behind it, and then the picture is shown
def fresh (x : List UInt8) (s g : UInt64) (o : List UInt8) : List UInt8 := cells x g (p4 x 0 (put (put (top x s 0 5 (ask x 4 0 o)) 0) 0))
def keep (x : List UInt8) (a d : UInt64) (o : List UInt8) : List UInt8 := put (copy (len' x) x a d o) 0
-- the text and the rows as they are
def still (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 := copy (len' x) x b (len x) o
-- the text is now: where the page in it begins, 0, and the output i .. e - 1; n: rows of a page
def close (x : List UInt8) (s g i e n : UInt64) : List UInt8 := cells x g (copy (len' x) x i e (p4 x 0 (p4 x (4 + (e - i)) (put (put (top x s n 5 (ask x 4 0 [])) 0) 0))))
-- Ctrl-F and Ctrl-B: another page of the output, i .. g - 1
def turn (x : List UInt8) (s a b g k : UInt64) : List UInt8 :=
  let i := b + 8;
  let c := rd x s;
  let n := rd x (s + 2);
  let p := i + size x (b + 4);
  let q := if size x b < 5 then p else if k == 6 then stop (len' x) x c p g n 0 else prior (len' x) x c i p g n;
  let o := top x s n 5 (ask x 4 0 []);
  if q == p || g ≤ q then still x a o else
  let r := cells x g (copy (len' x) x i g (p4 x (q - i) (p4 x (4 + (g - i)) (copy (len' x) x a b o))));
  out (len' x) x c q g n (early x c i q r)
def key (x : List UInt8) (s a d b g : UInt64) : List UInt8 :=
  let k := rd x 4;
  let e := argEnd (len' x) x a;
  let c := rd x s;
  if k == 13 then
    let t := scan (len' x) x a 28;
    if t == 28 then row x c 3 a e 0 (fresh x s g []) else
    if t &&& 1 == 0 && t >>> 3 == 1 then
      row x c 3 a e 0 (cells x g (p4 x 0 (put (put (tape (len' x) x a 28 (top x s (hgt c (wide (len' x) x a e 0)) 1 (ask x 4 0 []))) 0) 0)))
    else sayU x c 0 (lead x c a a (row x c 3 a e 0 (fresh x s g [])))
  else if k == 6 || k == 2 then turn x s a b g k else
    let q := top x s (rd x (s + 2)) 5 (ask x 4 0 []);
    if k == 8 then still x (e + 1) (put (copy (len' x) x a (if a < e then e - 1 else e) q) 0) else
    if 32 ≤ k && k < 127 && e - a < 200 then still x (e + 1) (put (put (copy (len' x) x a e q) k) 0)
    else still x a q
-- the picture: the last rows of all, the line being typed is the last one
def show1 (x : List UInt8) (s a g : UInt64) : List UInt8 :=
  let e := argEnd (len' x) x a;
  let c := rd x s;
  let r := 2 * (c + 2);
  let z := rd x (s + 1) * r;
  let h := hgt c (wide (len' x) x a e 0 + 1);
  let i := len x - z;
  cells x i (copy (len' x) x (e + 1) g (keep x a e (top x s (rd x (s + 2)) 0 (row x c 3 a e 95 (cells x (i + h * r) (ask x 0 z []))))))
-- ask for a file: the word or file at q of the tape, at most n bytes; the new state has the bytes i .. j - 1 as its text and phase f
def file (x : List UInt8) (s a b g q n i j f : UInt64) : List UInt8 :=
  cells x g (copy (len' x) x i j (p4 x (j - i) (copy (len' x) x a b (top x s (rd x (s + 2)) f (copy (len' x) x (q + 1) (after x q) (p4 x n (ask x 1 (4 + (after x q - (q + 1))) [])))))))
-- the end of a line's commands: its output is the text i .. e - 1
def done (x : List UInt8) (s d i e g : UInt64) : List UInt8 :=
  let c := rd x s;
  let t := argEnd (len' x) x d;
  let p := wide (len' x) x d t 7;
  let u := rd x (s + 2) + 2 + (if d < t then hgt c p else 0);
  let n : UInt64 := if u < rd x (s + 1) then rd x (s + 1) - u else 0;
  let q := out (len' x) x c i e n (close x s g i e n);
  if d < t then pad x c p (drw (len' x) x c 5 d t t 7 (lit 8 x c 5 0 0x3a737574617473 (put (put q 0) 5))) else q
-- `ls` and `find`: the words and files at p, a / behind each word that has none, and for `find`, t = 15, one more; and the command as one of `cat`, without words: of / or //
def twice (x : List UInt8) (t : UInt64) (o : List UInt8) : List UInt8 := if t == 255 then put o 47 else o
def dirs : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, p, o => o
  | n + 1, x, t, p, o =>
    if rd x p == 1 then (if rd x (after x p - 1) == 47 then dirs n x t (after x p) (twice x t (copy (len' x) x p (after x p) o)) else dirs n x t (after x p) (twice x t (put (copy (len' x) x p (after x p) o) 47))) else
    if rd x p == 2 then dirs n x t (after x p) (copy (len' x) x p (after x p) o) else o
def ls (x : List UInt8) (t s n d q : UInt64) : List UInt8 :=
  let o := put (put (put (put (top x s (rd x (s + 2)) (rd x (s + 3)) (ask x 4 0 [])) 3) 99) 97) 116;
  cells x (d - 1) (copy (len' x) x (seek (len' x) x 3 n) (d - 1) (dirs (len' x) x t n (if rd x q == 1 then o else twice x t (put (put o 1) 47))))
-- a tool without an input takes its last word as the file: the 1 in front of it becomes a 2. p is the place of a word
def final : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if rd x (after x p) == 1 then final n x (after x p) else p
def named2 (x : List UInt8) (s a w : UInt64) : List UInt8 := cells x (w + 1) (put (copy (len' x) x a w (top x s (rd x (s + 2)) (rd x (s + 3)) (ask x 4 0 []))) 2)
-- the first command, if it takes an input and has none: `du DIR ..` becomes `find DIR ..` and `du`, `help` becomes `echo` and `help`. The items of the command begin at n
def begin (x : List UInt8) (t s a n d : UInt64) : List UInt8 :=
  let r := seek (len' x) x 3 n;
  let o := put (top x s (rd x (s + 2)) (rd x (s + 3)) (ask x 4 0 [])) 3;
  cells x (d - 1) (if t == 12 then copy (len' x) x r (d - 1) (put (put (put (copy (len' x) x n r (put (put (put (put o 102) 105) 110) 100)) 3) 100) 117) else copy (len' x) x a (d - 1) (put (put (put (put o 101) 99) 104) 111))
-- the command at a; h is 1 if there is an input for it: the text i .. e - 1
def cmd (x : List UInt8) (s a d b i e g h : UInt64) : List UInt8 :=
  if rd x a == 0 then done x s d i e g else
  let c := rd x s;
  let t := tool x (a + 1);
  let n := after x a;
  let q := seek (len' x) x 1 n;
  let r := seek (len' x) x 2 n;
  if 253 < t then ls x t s n d q else
  if h == 0 && 11 < t && t < 21 && rd x r != 2 then begin x t s a n d else
  if h == 0 && filed t == 0 && t != 2 && rd x r != 2 && rd x q == 1 then named2 x s a (final (len' x) x q) else
  if t == 0 then sayT x c (wide (len' x) x (a + 1) n 0) (lead x c (a + 1) n (fresh x s g [])) else
  if h == 0 && rd x r == 2 then file x s a b g r 900000 i i 3 else
  if filed t == 1 && rd x q == 1 then file x s a b g q 900000 0 1 4 else
  if t == 2 then cells x g (p4 x 0 (copy (len' x) x a b (top x s (rd x (s + 2)) 6 (word (len' x) x n (put (ask x 2 (1 + size1 (len' x) x n 0) []) 2))))) else
  if h == 0 then sayI x c (wide (len' x) x (a + 1) n 0) (lead x c (a + 1) n (fresh x s g [])) else
  if filed t == 1 then cells x g (p4 x 0 (copy (len' x) x a b (top x s (rd x (s + 2)) 6 (copy (len' x) x i e (p4 x (e - i) (put (put (ask x 2 (6 + (e - i)) []) t) 0)))))) else
  cells x g (p4 x 0 (copy (len' x) x a b (top x s (rd x (s + 2)) 6 (copy (len' x) x i e (word (len' x) x n (put (put (ask x 2 (2 + size1 (len' x) x n 0 + (e - i)) []) t) (args (len' x) x n 0)))))))
-- a file came: say what is wrong with the one at q, or go on
def came (x : List UInt8) (s a d b g : UInt64) : List UInt8 :=
  let c := rd x s;
  let n := after x a;
  let q := seek (len' x) x (if rd x (s + 3) == 3 then 2 else 1) n;
  let e := after x q;
  if rd x 4 == 0 then sayF x c (wide (len' x) x (q + 1) e 0) (lead x c (q + 1) e (fresh x s g [])) else
  if rd x 4 == 1 then sayB x c (wide (len' x) x (q + 1) e 0) (lead x c (q + 1) e (fresh x s g [])) else
  if rd x (s + 3) == 3 then cells x g (copy (len' x) x 5 s (p4 x (s - 5) (copy (len' x) x a b (top x s (rd x (s + 2)) 2 (ask x 4 0 []))))) else
  let y := size x b + s - 1;
  let r := seek (len' x) x 1 e;
  if rd x r == 1 then
    let w : UInt64 := if y < 900001 then 900001 - y else 0;
    cells x g (copy (len' x) x 5 s (p4 x (s - 5) (copy (len' x) x (b + 4) g (p4 x y (copy (len' x) x e b (copy (len' x) x a q (top x s (rd x (s + 2)) 4 (copy (len' x) x (r + 1) (after x r) (p4 x w (ask x 1 (4 + (after x r - (r + 1))) []))))))))))
  else cells x g (p4 x 0 (copy (len' x) x a b (top x s (rd x (s + 2)) 6 (copy (len' x) x 5 s (p4 x (s - 5) (copy (len' x) x (b + 4) g (put (ask x 2 (1 + y) []) (tool x (a + 1)))))))))
-- a tool's output came: it is the text now, and its command leaves the tape
def ran (x : List UInt8) (s a d b g : UInt64) : List UInt8 :=
  let c := rd x s;
  let n := after x a;
  if rd x 4 == 1 then sayB x c (wide (len' x) x (a + 1) n 0) (lead x c (a + 1) n (fresh x s g [])) else
  let i : UInt64 := if tool x (a + 1) == 2 then 5 else 6;
  let z : UInt64 := if i == 5 then 0 else rd x 5;
  let q := copy (len' x) x d (b - 1) (put (copy (len' x) x (seek (len' x) x 3 n) (d - 1) (top x s (rd x (s + 2)) 2 (ask x 4 0 []))) 0);
  if z == 0 then cells x g (copy (len' x) x i s (p4 x (s - i) (put q 0)))
  else cells x g (copy (len' x) x i s (p4 x (s - i) (put (dec 20 x z (put (copy (len' x) x (a + 1) n (put q 32)) 32)) 0)))
def m (x : List UInt8) : List UInt8 :=
  let s := 4 + size x 0;
  let f := rd x (s + 3);
  let a := s + 4;
  let d := argEnd (len' x) x a + 1;
  let b := argEnd (len' x) x d + 1;
  let g := b + 4 + size x b;
  if f == 0 then key x s a d b g else
  if f == 5 then show1 x s a g else
  if f == 1 then cmd x s a d b 0 0 g 0 else
  if f == 2 then cmd x s a d b (b + 4) g g 1 else
  if f == 6 then ran x s a d b g else came x s a d b g

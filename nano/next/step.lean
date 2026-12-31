-- SPDX-License-Identifier: GPL-2.0-only
-- step: the screen and the keys: the line that is typed, the rows above it, the pages. What they show is said in spec/Session.lean and spec/Prompt.lean. How it is called: lib/Brain
-- Events: 3 a key. From `shell`: 7 the script is not at its end, a line more is wanted; 6 it is, and what is seen says why it was stopped, if it was. From `call`: 8 a pipeline ran: its status, the work that is left; seen: the length of its output, that of its words, the words, the messages
--   from `step` itself: 9 the output of the pipeline is seen, 10 the last output is seen, and the number is the key: another page
-- State: columns, rows, rows of a page, and a sign: 1 the typed line is not among the rows yet, 2 the script goes on in this line; four numbers of 4 bytes: length of the last output, where its page begins, status and work of the pipeline that is shown just now
--   the line, 0; rows for the messages of that pipeline, their length first, 4 bytes; as many rows as the screen has
-- A row is columns + 2 cells of two bytes, a letter and its look: 0 nothing, 1 plain, 2 dim, 3 .. 8 the bars: typed, output, message, more, ran, goes on
-- lib: Text Args Print Records Brain
-- stdin: yes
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
/- ---- the same for bytes that are not in the input: what ran, a message -/
def wideB : Nat → Bytes → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, i, e, p => p
  | n + 1, b, i, e, p => if i < e then wideB n b (i + 1) e (p + wid p (rd b i)) else p
def solidB : Nat → Bytes → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, i, e, t => t
  | n + 1, b, i, e, t => if i < e then solidB n b (i + 1) e (if rd b i == 32 then t else i + 1) else t
def drwB : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, b, c, w, i, e, t, p, o => o
  | n + 1, x, b, c, w, i, e, t, p, o =>
    if i < e then drwB n x b c w (i + 1) e t (p + wid p (rd b i)) (byt x c w p (rd b i) (if i < t then 1 else 0) o) else o
-- as `row`; k: 0, or the cursor
def rowB (x : List UInt8) (c w k : UInt64) (b o : Bytes) : Bytes :=
  let e := len b
  let p := wideB (len' b) b 0 e 0
  let q := drwB (len' b) x b c w 0 e (if k == 95 then e else solidB (len' b) b 0 e 0) 0 (put (put o 0) w)
  if k == 0 then pad x c p q else pad x c (p + 1) (cel x c w p k 2 q)
/- ---- the line that says what ran: the words i .. e - 1, as `shell` keeps them -/
-- may it stand without quotes? up to its 15
def bare : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i =>
    let b := rd x i
    if b == 15 then 1 else if (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (43 ≤ b && b ≤ 47) || b == 95 || b == 58 || b == 61 || b == 37 || b == 64 || b == 94 then bare n x (i + 1) else 0
-- 34 if there is a 39 in it, else 39
def quote : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 39
  | n + 1, x, i => if rd x i == 15 then 39 else if rd x i == 39 then 34 else quote n x (i + 1)
-- q: the quote of the word that is open, 1: it has none, 0: no word is open; f: 0 at the beginning
def ran : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, q, f, o => o
  | n + 1, x, i, e, q, f, o =>
    let b := rd x i
    if e ≤ i then o else
    if q == 0 then
      if b == 21 then ran n x (i + 1) e 0 0 (if f == 0 then o else puts o " | ") else
      if b == 11 then ran n x (i + 1) e 0 0 (puts o " < ") else
      let o := if f == 0 then o else put o 32
      let k : UInt64 := if b != 15 && bare (len' x) x i == 1 then 1 else quote (len' x) x i
      ran n x i e k 1 (if k == 1 then o else put o k)
    else if b == 15 then ran n x (i + 1) e 0 1 (if q == 1 then o else put o q) else ran n x (i + 1) e q 1 (put o b)
/- ---- the messages: a row for each line that is not empty -/
def says : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, c, i, e, o => o
  | n + 1, x, c, i, e, o =>
    if i < e then
      let j := lineEnd (len' x) x i e
      says n x c (j + 1) e (if i == j then o else row x c 5 i j 0 o)
    else o
/- ---- the state -/
def cut : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then cut n x (i + 1) e (put o (rd x i)) else o
-- the state is on its way to its place, and n is the program that it is for: 0, or the one that is asked
def kept (n : UInt64) : Bytes := who 0 n rAW 0 (cp bODY sTA n [])
-- the first numbers: u rows of a page, sign f, l length of the last output, p where its page begins, t status, w work
def top (x : List UInt8) (u f l p t w : UInt64) : Bytes := w4 w (w4 t (w4 p (w4 l (put (put (put (put [] (rd x 8)) (rd x 9)) u) f))))
-- the last z bytes of the rows from g on and the new ones b
def rows (x : List UInt8) (g z : UInt64) (b o : Bytes) : Bytes :=
  let n := len b
  if n < z then app (len' b) b 0 n (cut (len' x) x (g + n) (g + z) o) else app (len' b) b (n - z) n o
-- a key is wanted: b is the state up to the line l; r: new rows
def show1 (x : List UInt8) (g z : UInt64) (l r b : Bytes) : List UInt8 :=
  let c := rd x 8
  let s := rows x g z r (w4 0 (put (app (len' l) l 0 (len l) b) 0))
  let n := len s
  let q := rowB x c 3 95 l []
  let k := len q
  answer (nxt 7 0x1350000 (65536 + z) (ce 38 0 (cp (bODY + (n + k - z)) 0x1360000 z (kept n)))) (app (len' q) q 0 k s)
/- ---- the events. a, d: the typed line; g: the rows; z: their length; v: where begins what is seen -/
def same (x : List UInt8) (f : UInt64) : Bytes := top x (rd x 10) f (l4 x 12) (l4 x 16) 0 0
def line (x : List UInt8) (a d : UInt64) : Bytes := cut (len' x) x a d []
def key (x : List UInt8) (k a d g z : UInt64) : List UInt8 :=
  let f := rd x 11
  let n := len x
  if k == 13 then      -- `shell` gets the line. It stays here until it is known whether the script goes on
    answer (tell 53 5 0 0 (bODY + (a - 8)) (d - a) (kept (n - 8))) (cut (len' x) x 12 n (put (cut (len' x) x 8 11 []) (f ||| 1))) else
  if k == 3 && (f != 0 || a < d) then
    let r := rowB x (rd x 8) 5 0 (puts [] "forgotten") (row x (rd x 8) 3 a d 0 [])
    let b := rows x g z r (w4 0 (put (same x 0) 0))
    let n := len b
    answer (tell 53 4 0 0 rAW 0 (kept n)) b else
  if (k == 6 || k == 2) && l4 x 12 != 0 then answer (tell 0 10 k 0 pAP (l4 x 12) (kept (n - 8))) (cut (len' x) x 8 n []) else
  show1 x g z (if k == 8 then line x a (if a < d then d - 1 else d) else if 32 ≤ k && k < 127 && d - a < 200 then put (line x a d) k else line x a d) [] (same x f)
-- the typed line, if it is not among the rows yet
def first (x : List UInt8) (a d : UInt64) : Bytes := if rd x 11 &&& 1 == 1 then row x (rd x 8) 3 a d 0 [] else []
-- a pipeline ran: t is its status, w the work that is left
def shown (x : List UInt8) (t w a d g z v : UInt64) : List UInt8 :=
  let c := rd x 8
  let i := v + 8 + l4 x (v + 4)
  let s := ran 262144 x (v + 8) i 0 0 []      -- each word takes one round more than it has bytes, and there are up to 60000 bytes
  let s := if t == 0 then s else dec 3 x t (puts s "   status ")
  let u := rowB x c 7 0 s []
  let y := says (len' x) x c i (len x) []
  let h := (len u + len y) / (2 * c + 4) + 2
  let k := if len y < z then 0 else len y - z
  let b := w4 (len y - k) (put (top x (if h < rd x 9 then rd x 9 - h else 0) 0 (l4 x v) 0 t w) 0)
  let b := rows x g z (app (len' u) u 0 (len u) (first x a d)) (app (len' y) y k (len y) b)
  answer (tell 0 9 0 0 rES (l4 x v) (kept (len b))) b
-- its output, from v on; the messages are rows already, m .. g - 1
def output (x : List UInt8) (i g z v : UInt64) : List UInt8 :=
  let l := l4 x 12
  let o := out (len' x) x (rd x 8) v (len x) (rd x 10) []
  let b := rows x g z (cut (len' x) x i g o) (w4 0 (put (same x 0) 0))
  answer (tell 53 1 (l4 x 20) (l4 x 24) rAW 0 (cp rES pAP l (kept (len b)))) b
-- Ctrl-F and Ctrl-B: another page of the last output, which is seen
def turn (x : List UInt8) (k a d g z v : UInt64) : List UInt8 :=
  let c := rd x 8
  let n := rd x 10
  let e := len x
  let p := v + l4 x 16
  let q := if k == 6 then stop (len' x) x c p e n 0 else prior (len' x) x c v p e n
  if q == p || e ≤ q then show1 x g z (line x a d) [] (same x (rd x 11)) else
  show1 x g z (line x a d) (out (len' x) x c q e n (early x c v q [])) (top x n (rd x 11) (l4 x 12) (q - v) 0 0)
def m (x : List UInt8) : List UInt8 :=
  let k := rd x 0
  let d := argEnd (len' x) x 28
  let i := d + 5
  let g := i + l4 x (d + 1)
  let z := rd x 9 * (2 * rd x 8 + 4)
  let v := g + z
  if k == 3 then key x (l4 x 4) 28 d g z else
  if k == 7 then show1 x g z [] (row x (rd x 8) 8 28 d 0 []) (same x 2) else
  if k == 8 then shown x (rd x 1) (l4 x 4) 28 d g z v else
  if k == 9 then output x i g z v else
  if k == 10 then turn x (rd x 1) 28 d g z v else
  show1 x g z [] (if v < len x then row x (rd x 8) 5 v (len x) 0 (first x 28 d) else first x 28 d) (same x 0)

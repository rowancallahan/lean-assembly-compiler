-- SPDX-License-Identifier: GPL-2.0-only
-- shell: runs a script: follows the tape of `parse` (spec/ShellTape.lean) from left to right. What a script means is said in spec/Shell.lean. How it is called: lib/Brain
-- Events: 5 a line was typed, it is what is seen; 4 forget the lines so far; 1 the program or the file that was asked for; from `step` 1: a pipeline ran, its status and the work that is left; from `call` 0: it was too much work
-- State, numbers of 4 bytes: 0 phase, 1 status, 2 tools so far, 3 work, 4 how much the open `for`s hold, 5 length of the script, 6 place on the tape, 7 where in the row the word begins that has a `*`, 8 the place of the `for` whose words are made, 9 .. 12 the lengths of what follows:
--   the variables, the newest first: NAME 4 VALUE 15; the open `for`s, the last one first: the words that are left, each with a 15 behind it, 14, the place of the `for`, how much it holds, 4 bytes each; the row; the tape, or, if no script runs, the lines so far
-- The row: for each tool 21, its words, each with a 15, and 11 and the file; or the words of a `for`. In a word that is not ready 1 and 2 are * and ?
-- Phase: 0 none, 1 parse, 2 a directory, 3 glob, 4 sort, 5 a pipeline
-- lib: Text Print Records Brain
-- stdin: yes
structure S where
  st : UInt64
  tl : UInt64
  wk : UInt64
  hd : UInt64
  p : UInt64
  q : UInt64
  c : UInt64
  ex : UInt64      -- why it does not go on: 0 it does, 1 the end, 2 a directory, 3 a pipeline; from 4 on a reason to stop
  v : Bytes
  s : Bytes
  r : Bytes
/- ---- pieces of bytes -/
def cut : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then cut n x (i + 1) e (put o (rd x i)) else o
-- the first c from i on; there is one
def upto : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, c => i
  | n + 1, x, i, c => if rd x i == c then i else upto n x (i + 1) c
-- the same in a list that was built; or its end
def find : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, b, i, c => i
  | n + 1, b, i, c => if i < len b then (if rd b i == c then i else find n b (i + 1) c) else i
/- ---- variables -/
-- is the name at i on the tape, up to its 4, the one at j?
def same : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64
  | 0, x, i, v, j => 0
  | n + 1, x, i, v, j => if rd x i == rd v j then (if rd x i == 4 then 1 else same n x (i + 1) v (j + 1)) else 0
-- where the entry of this name begins, or the end
def entry : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64
  | 0, x, i, v, j => j
  | n + 1, x, i, v, j => if j < len v then (if same (len' x) x i v j == 1 then j else entry n x i v (find (len' v) v j 15 + 1)) else j
-- up to the first c of the list b
def value : Nat → Bytes → UInt64 → UInt64 → Bytes → Bytes
  | 0, b, i, c, o => o
  | n + 1, b, i, c, o => if i < len b then (if rd b i == c then o else value n b (i + 1) c (put o (rd b i))) else o
def valueOf (x : List UInt8) (i : UInt64) (v o : Bytes) : Bytes :=
  let j := entry (len' v) x i v 0
  if j < len v then value (len' v) v (find (len' v) v j 4 + 1) 15 o else o
-- the variables with a new value w for the name at i
def store (x : List UInt8) (i : UInt64) (w v : Bytes) : Bytes :=
  let j := entry (len' v) x i v 0
  let e := upto (len' x) x i 4
  let o := put (app (len' w) w 0 (len w) (cut (len' x) x i (e + 1) [])) 15
  if j < len v then app (len' v) v (find (len' v) v j 15 + 1) (len v) (app (len' v) v 0 j o) else app (len' v) v 0 (len v) o
def room : UInt64 := 60000
/- ---- a word: from i on up to its 15, behind o. It ends early when o is too long -/
structure W where
  o : Bytes
  i : UInt64
  f : UInt64      -- 1: there is a * or ? in it
def word : Nat → List UInt8 → UInt64 → UInt64 → Bytes → UInt64 → Bytes → W
  | 0, x, i, st, v, f, o => { o := o, i := i, f := f }
  | n + 1, x, i, st, v, f, o =>
    let b := rd x i
    if b == 15 || room < len o then { o := o, i := i + 1, f := f } else
    if b == 3 then word n x (upto (len' x) x i 4 + 1) st v f (valueOf x (i + 1) v o) else
    if b == 5 then word n x (i + 1) st v f (dec 3 x st o) else
    word n x (i + 1) st v (if b == 1 || b == 2 then 1 else f) (put o b)
/- ---- work -/
def most : UInt64 := 67108864
def pay (k : UInt64) (s : S) : S := if most < s.wk + k then { s with ex := 9 } else { s with wk := s.wk + k }
/- ---- the words of a pipeline or of a `for`: from the place on the tape on, up to 22 or 31 -/
def row : Nat → List UInt8 → S → S
  | 0, x, s => s
  | n + 1, x, s =>
    let b := rd x s.p
    if b == 22 || b == 31 then { s with ex := 0 } else
    if b != 12 then (let r := put s.r b
                     if room < len r then { s with ex := 5, r := r } else row n x { s with p := s.p + 1, r := r }) else
    let q := len s.r
    let w := word (len' x) x (s.p + 1) s.st s.v 0 s.r
    if room < len w.o + 1 then { s with ex := 5, r := w.o } else
    if w.f == 1 then { s with p := w.i, q := q, ex := 2, r := w.o } else
    row n x { s with p := w.i, r := put w.o 15 }
def tools : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, k => k
  | n + 1, x, i, k => if rd x i == 22 then k else tools n x (i + 1) (if rd x i == 21 then k + 1 else k)
/- ---- the signs -/
-- behind the end that belongs to a beginning before i; with w = 1 also behind its 28
def skip : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, d, w => i
  | n + 1, x, i, d, w =>
    let b := rd x i
    if b == 27 || b == 20 then (if d == 0 then i + 1 else skip n x (i + 1) (d - 1) w) else
    if b == 28 && d == 0 && w == 1 then i + 1 else
    if b == 24 || b == 25 || b == 26 || b == 30 then skip n x (i + 1) (d + 1) w else skip n x (i + 1) d w
-- a new value w for the name at i; it counts z besides
def assign (x : List UInt8) (i z : UInt64) (w : Bytes) (s : S) : S :=
  let v := store x i w s.v
  if room < len v then { s with ex := 6 } else
  let k := 1000 + len v + z
  if most < s.wk + k then { s with ex := 9 } else { s with wk := s.wk + k, v := v }
def b4 (b : Bytes) (i : UInt64) : UInt64 := rd b i + rd b (i + 1) * 256 + rd b (i + 2) * 65536 + rd b (i + 3) * 16777216
-- the next round of the last `for`, or its end; t: where the tape begins, l: length of the script
def round (x : List UInt8) (t l : UInt64) (s : S) : S :=
  let q := s.s
  if rd q 0 == 14 then { s with hd := s.hd - b4 q 5, p := s.p + 1, s := app (len' q) q 9 (len q) [] } else
  let j := find (len' q) q 0 15
  let i := t + b4 q (find (len' q) q 0 14 + 1)
  assign x (i + 1) (l + s.hd) (app (len' q) q 0 j []) { s with p := upto (len' x) x i 31 + 1, s := app (len' q) q (j + 1) (len q) [] }
-- the words of a `for` are ready
def loop (x : List UInt8) (t l : UInt64) (s : S) : S :=
  let k := len s.r
  let s := pay (1000 + k) s
  if s.ex != 0 then s else
  if k == 0 then { s with st := 0, p := skip (len' x) x (s.p + 1) 0 0 } else
  if room < s.hd + (k + 9) then { s with ex := 5 } else
  let q := s.s
  let r := s.r
  round x t l { s with hd := s.hd + (k + 9), s := app (len' q) q 0 (len q) (w4 (k + 9) (w4 (s.c - t) (put r 14))), r := [] }
-- the words are ready, if nothing else was wanted
def rowed (x : List UInt8) (t l : UInt64) (s : S) : S :=
  if s.ex != 0 then s else if rd x s.p == 31 then loop x t l s else
  let s := pay (len s.r) { s with p := s.p + 1 }
  if s.ex != 0 then s else { s with ex := 3 }
-- one sign of the tape
def sign (x : List UInt8) (t l : UInt64) (s : S) : S :=
  let b := rd x s.p
  let i := s.p + 1
  if b == 21 then
    let k := s.tl + tools (len' x) x s.p 0
    if 1000 < k then { s with ex := 4 } else rowed x t l (row (len' x) x { s with tl := k, r := [] })
  else if b == 23 then
    let a := upto (len' x) x i 4
    let w := word (len' x) x (a + 2) s.st s.v 0 []
    if room < len w.o then { s with ex := 6 } else assign x i 0 w.o { s with st := 0, p := w.i }
  else if b == 24 then (if s.st == 0 then { s with p := i } else { s with p := skip (len' x) x i 0 0 })
  else if b == 25 then (if s.st == 0 then { s with p := skip (len' x) x i 0 0 } else { s with p := i })
  else if b == 26 then (if s.st == 0 then { s with p := i } else { s with p := skip (len' x) x i 0 1 })
  else if b == 28 then { s with p := skip (len' x) x i 0 0 }
  else if b == 29 then { s with st := 0, p := i }
  else if b == 30 then rowed x t l (row (len' x) x { s with p := upto (len' x) x i 4 + 1, c := s.p, r := [] })
  else if b == 20 then round x t l s
  else { s with p := i }
-- along the tape, up to its end e, until something from outside is wanted. Each round of a `for` is work, so this ends long before n is 0
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → S → S
  | 0, x, t, e, l, s => s
  | n + 1, x, t, e, l, s => if s.ex != 0 then s else if e ≤ s.p then { s with ex := 1 } else go n x t e l (sign x t l s)
/- ---- the word with a * -/
-- behind the last / of b from q on
def slash : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, b, i, k => k
  | n + 1, b, i, k => if i < len b then slash n b (i + 1) (if rd b i == 47 then i + 1 else k) else k
-- it found nothing: it stays as it was typed
def typed : Nat → Bytes → UInt64 → Bytes → Bytes
  | 0, b, i, o => o
  | n + 1, b, i, o => if i < len b then typed n b (i + 1) (put o (if rd b i == 1 then 42 else if rd b i == 2 then 63 else rd b i)) else o
-- the names i .. e - 1
def names : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then names n x (i + 1) e (put o (if rd x i == 10 then 15 else rd x i)) else o
def alone (s : S) : S := let r := s.r
                         { s with r := put (typed (len' r) r s.q (app (len' r) r 0 s.q [])) 15 }
/- ---- the answers -/
def nums (h l t n : UInt64) (s : S) : Bytes := w4 n (w4 (len s.r) (w4 (len s.s) (w4 (len s.v) (w4 (s.c - t) (w4 s.q (w4 (s.p - t) (w4 l (w4 s.hd (w4 s.wk (w4 s.tl (w4 s.st (w4 h []))))))))))))
-- the state in phase h; the tape is i .. e - 1, and a byte more if y is 1
def state (x : List UInt8) (h l t i e y : UInt64) (s : S) : Bytes :=
  let v := s.v
  let q := s.s
  let r := s.r
  cut (len' x) x i e (app (len' r) r 0 (len r) (app (len' q) q 0 (len q) (app (len' v) v 0 (len v) (nums h l t (e - i + y) s))))
def why (k : UInt64) (o : Bytes) : Bytes :=
  if k == 4 then puts o "more than 1000 tools for one script" else if k == 5 then puts o "too many words" else if k == 6 then puts o "too much in the variables" else
  if k == 7 then puts o "a directory is too large for * and ?" else if k == 8 then puts o "a name that begins with - was found; write /* for *" else if k == 9 then puts o "too much work for one script" else puts o "too long"
def save (n : UInt64) : Bytes := cp bODY sSH n []
-- the script is at its end, or it stopped: k is why
def ends (x : List UInt8) (k : UInt64) (s : S) : List UInt8 :=
  let b := state x 0 0 0 0 0 0 { s with st := if k == 1 then s.st else 2, hd := 0, s := [], r := [] }
  let n := len b
  let b := if k == 1 then b else why k b
  answer (tell 0 6 0 0 (bODY + n) (len b - n) (who 53 n rAW 0 (save n))) b
-- what comes next; t, e: the tape
def on (x : List UInt8) (t e l : UInt64) (s : S) : List UInt8 :=
  let r := s.r
  let k := s.ex
  let y := s.wk
  if k == 3 then
    let b := state x 5 l t t e 0 s
    answer (tell 54 5 0 (most - y) (bODY + (len b - (e - t) - len r)) (len r) (ce 32 0 (who 53 (len b) rAW 0 (save (len b))))) b else      -- `call` begins anew, without a state
  if k == 2 then
    let a := s.q
    let b := state x 2 l t t e 0 s
    let n := len b
    let b := app (len' r) r a (slash (len' r) r a a) b
    let b := if len b == n then put b 47 else b
    answer (want (len b - n) cOL (cp (bODY + n) pTH (len b - n) (who 53 n rAW 0 (save n)))) b else
  ends x k s
def goes (x : List UInt8) (t e l : UInt64) (s : S) : List UInt8 := on x t e l (go 536870912 x t e l s)
-- after the word with a *: the rest of the words
def rest (x : List UInt8) (t e l : UInt64) (s : S) : List UInt8 :=
  if room < len s.r then ends x 5 s else goes x t e l (rowed x t l (row (len' x) x s))
-- the lines so far, t .. e - 1, and the new one behind them: `parse` is asked what they mean
def named : Nat → Bytes → UInt64 → Bytes → Bytes
  | 0, b, i, o => put o 0
  | n + 1, b, i, o => if i < len b then named n b (find (len' b) b i 15 + 1) (put (value (len' b) b i 4 o) 0) else put o 0
def nil0 : Nat → Bytes → UInt64 → Bytes → Bytes
  | 0, b, i, o => put o 0
  | n + 1, b, i, o => if i < len b then nil0 n b (i + 1) (put o (if rd b i == 32 then 0 else rd b i)) else put o 0
def ours : Bytes := puts [] "ls find asa basename cal cat cksum cmp comm cut dd diff dirname du echo expand expr false fold grep head help hex iconv join nl od paste patch printf sed sha256sum sort strings tail test tr true tsort unexpand uniq uuencode wc "
def line (x : List UInt8) (t : UInt64) (s : S) : List UInt8 :=
  let v := s.v
  let l := len x - t + 1
  if room < l then ends x 10 s else
  let a := ours
  let b := put (state x 1 l t t (len x) 1 { s with tl := 0, wk := 0 }) 10      -- the tape is l bytes: the text and the new line
  let n := len b
  let b := put (cut (len' x) x t (len x) (named (len' v) v 0 (nil0 (len' a) a 0 b))) 10
  answer (exec 51 (len b - n) (cp (bODY + n) 0 (len b - n) (who 53 n rAW 360003 (save n)))) b
-- `parse` said no: its reason is i .. e - 1. Or it wants a line more: the text, t .. e - 1, is kept
def refused (x : List UInt8) (i e : UInt64) (s : S) : List UInt8 :=
  let b := state x 0 0 0 0 0 0 { s with st := 2 }
  let n := len b
  answer (tell 0 6 0 0 (bODY + n) (e - i) (who 53 n rAW 0 (save n))) (cut (len' x) x i e b)
def more (x : List UInt8) (t e : UInt64) (s : S) : List UInt8 :=
  let b := state x 0 0 t t e 0 s
  answer (tell 0 7 0 0 rAW 0 (who 53 (len b) rAW 0 (save (len b)))) b
-- the directory is there, n bytes at cOL: which names fit?
def fits (x : List UInt8) (t e l n : UInt64) (s : S) : List UInt8 :=
  let r := s.r
  let a := s.q
  let c := slash (len' r) r a a
  let b := state x 3 l t t e 0 s
  let k := len b
  let b := put (app (len' r) r c (len r) (put (app (len' r) r a c b) 0)) 0
  let g := len b - k
  answer (exec 52 (g + n) (cp cOL g n (cp (bODY + k) 0 g (who 53 k rAW 1 (save k))))) b
-- the names, n - 1 bytes behind the first one at rAW: in order
def sorts (x : List UInt8) (t e l n : UInt64) (s : S) : List UInt8 :=
  let b := state x 4 l t t e 0 s
  answer (exec 5 n (cp (rAW + 1) 1 (n - 1) (pk 0 0 (who 53 (len b) rAW 60001 (save (len b)))))) b
def m (x : List UInt8) : List UInt8 :=
  let k := rd x 0
  let n := l4 x 4
  let h := l4 x 8
  let l := l4 x 28
  let a := 60 + l4 x 44
  let c := a + l4 x 48
  let t := c + l4 x 52
  let e := t + l4 x 56
  let s : S := { st := l4 x 12, tl := l4 x 16, wk := l4 x 20, hd := l4 x 24, p := t + l4 x 32, q := l4 x 36, c := t + l4 x 40, ex := 0, v := cut (len' x) x 60 a [], s := cut (len' x) x a c [], r := cut (len' x) x c t [] }
  if h == 0 then (if k == 5 then line x t s else ends x 1 s) else
  if h == 1 then
    if k == 1 && rd x e == 0 then goes x (e + 1) (e + n) l { s with p := e + 1, c := e + 1 } else
    if k == 1 && rd x e == 1 then refused x (e + 1) (e + n) s else more x t e s
  else if h == 2 then
    if k == 3 then ends x 7 s else
    let s := pay (if k == 1 then 65536 + 8 * n else 65536) s
    if s.ex != 0 then ends x 9 s else if k == 1 then fits x t e l n s else rest x t e l (alone s)
  else if h == 3 then
    if k == 1 && rd x e == 0 then sorts x t e l n s else
    if k == 1 && rd x e == 1 then rest x t e l (alone s) else ends x (if rd x e == 2 then 8 else 5) s
  else if h == 4 then
    let r := s.r
    rest x t e l { s with r := names (len' x) x (e + 1) (e + n) (app (len' r) r 0 s.q []) }
  else if k == 1 then goes x t e l { s with st := rd x 1, wk := most - n } else ends x 9 s

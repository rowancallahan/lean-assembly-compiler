-- SPDX-License-Identifier: GPL-2.0-only
-- call: runs a pipeline: each tool with its words, its files and its input. What it has to give is said in spec/Prompt.lean (`tool`), spec/Operands.lean (`gave`) and spec/Shell.lean (`pipe`). How it is called: lib/Brain
-- Events: from `shell` 5: the work that is allowed, and the words of the pipeline as `shell` makes them; 4: on with the next tool; 1, 2, 3: the file or the program that was asked for; 6: the disk of that file was taken out, then the whole pipeline gives nothing but this message
-- State: 12 numbers of 4 bytes, in the order of the structure `C`, then the lengths of the other two; the words; some text of its own: for `grep` and `sed` the names of the files that are there, for `wc` 16 bytes for each: where its name is, and three counts
-- Phase: 0 a tool begins, 1 the file behind `<`, 2 a run on nothing: are the options right? 3 a file, all go into one run, 5 a file, each has its run, 6 this run, 7 a directory, 8 the last tool is ready, 9 it is too much work
--   4 the only run. What becomes of its status? 4 it is the tool's; 14 the same, and the input has the name `-`; 24 not all files were there; 34 it does not count
-- lib: Text Print Records Brain
-- stdin: yes
structure C where
  ph : UInt64
  lf : UInt64      -- the work that is left
  a : UInt64       -- where in the words the tool begins
  ni : UInt64      -- 0, or there is an input, at iNP, one byte shorter
  ne : UInt64      -- length of what the tool has given so far, at rES. Above 900000 nothing more is kept, only counted
  ng : UInt64      -- of the messages, at mSG
  g0 : UInt64      -- and where those of this tool begin
  cu : UInt64      -- where the name of the file begins that was asked for; 0: it is that of `ls` without a word
  mi : UInt64      -- how many files are not there
  th : UInt64      -- how many are
  co : UInt64      -- how many bytes they have
  st : UInt64      -- the status
  e : Bytes
  o : Bytes        -- records of this answer
  b : Bytes        -- bytes they copy from
/- ---- the tools. A line: name; H: what it does with its words, see below; the status if a file is not there; where its own status stands in what it gives: f in front, l behind, n nowhere; its program; the letters of its options without and with a value
   H: W only words, I only an input, L ls, F find, D du; the files are one input: b behind each other, c the same for cat, o only one file, l each ends a line, a the same, and none may be missing; each file has its run: e, t with a title, n, s with its name behind, w with a sum;
   the tool gets the files as they are: g and their names, h, v two, u two and their names, p one, and the input is the patch; f one, in front of the name -/
def table : Bytes :=
  let o := puts [] "asa e1f30//\nbasename W0f23//\ncal W0f24//\ncat c1f01//\ncksum n1f31//\ncmp v2f20//\ncomm v1f42/123/\ncut e1f32/s/bcfd\ndd I0f33//\ndiff u2l43/aduq/U\ndirname W0f25//\ndu D0f21//\necho W0n02//\nexpand b1f34//t\nexpr W0f26//\nfalse W0f27//\nfind F0f00//\n"
  let o := puts o "fold e1f35/bs/w\ngrep g2l03/EFGHchilnqsvwx/e\nhead t1f04//nc\nhelp W0f22//\nhex e1f17//\niconv e1f36//ft\njoin v1f44//tav\nls L0f00//\nnl l1f37//bwsvi\nod b1f38/bcv/At\npaste v1f45/s/d\npatch p2l46/nsu/o\nprintf W0f47//\nsed h2l48/nErs/e\n"
  puts o "sha256sum s1f18//\nsort a2f05/ru/\nstrings e1f19/a/n\ntail t1f07//nc\ntest W0f28//\ntr I0f49//\ntrue W0f29//\ntsort I0f50//\nunexpand b1f39/a/t\nuniq o1f40/cdu/\nuuencode f1f41/m/\nwc w1f06/lwcm/\n"
def find : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, b, i, c => i
  | n + 1, b, i, c => if i < len b then (if rd b i == c then i else find n b (i + 1) c) else i
-- does the word at i, up to its 15, stand at j, with a space behind it?
def same : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64
  | 0, x, i, t, j => 0
  | n + 1, x, i, t, j => if rd x i == 15 then (if rd t j == 32 then 1 else 0) else if rd x i == rd t j then same n x (i + 1) t (j + 1) else 0
-- the line for the word at i: its H, or the end
def line : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64
  | 0, x, i, t, j => j
  | n + 1, x, i, t, j => if j < len t then (if same (len' x) x i t j == 1 then find (len' t) t j 32 + 1 else line n x i t (find (len' t) t j 10 + 1)) else j
-- is c one of the letters from j up to a sign that is none?
def among : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, j, c => 0
  | n + 1, t, j, c => if rd t j == 47 || rd t j == 10 then 0 else if rd t j == c then 1 else among n t (j + 1) c
/- ---- words -/
def cut : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then cut n x (i + 1) e (put o (rd x i)) else o
-- where the word at i ends: at its 15
def ending : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 15 then i else ending n x (i + 1)
def past (x : List UInt8) (i : UInt64) : UInt64 := ending (len' x) x i + 1
-- the words from i on: up to a file or the next tool
def last : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && rd x i != 11 && rd x i != 21 then last n x (i + 1) e else i
def count : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, k => k
  | n + 1, x, i, e, k => if i < e then count n x (i + 1) e (if rd x i == 15 then k + 1 else k) else k
-- the words i .. e - 1, as a tool wants them: with a 0 behind each
def words : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then words n x (i + 1) e (put o (if rd x i == 15 then 0 else rd x i)) else o
-- 1 if one of them begins with `-`
def minus : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 0
  | n + 1, x, i, e => if i < e then (if rd x i == 45 then 1 else minus n x (past x i) e) else 0
def bit (c : UInt64) : UInt64 := if c == 101 then 1 else if c == 113 then 2 else if c == 108 then 4 else if c == 119 then 8 else if c == 109 then 16 else if c == 99 then 32 else 0
-- the options from i on, before z, as getopt reads them; j: where the table has the letters without a value, w: with one; s is 1 inside of a word; r: the letters so far. Where the other words begin, 0: a wrong option; and the letters
structure Opt where
  ops : UInt64
  xt : UInt64
def opts : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Opt
  | 0, x, t, i, z, j, w, s, r => { ops := 0, xt := r }
  | n + 1, x, t, i, z, j, w, s, r =>
    let c := rd x i
    if s == 0 then
      (if i < z && c == 45 && rd x (i + 1) != 15 then
        (if rd x (i + 1) == 45 && rd x (i + 2) == 15 then { ops := i + 3, xt := r } else opts n x t (i + 1) z j w 1 r)
      else { ops := i, xt := r })
    else if c == 15 then opts n x t (i + 1) z j w 0 r
    else if among (len' t) t j c == 1 then opts n x t (i + 1) z j w 1 (r ||| bit c)
    else if among (len' t) t w c == 1 then
      let p : UInt64 := if rd x (i + 1) == 15 then i + 2 else i + 1
      if p < z then opts n x t (past x p) z j w 0 (r ||| bit c) else { ops := 0, xt := r }
    else { ops := 0, xt := r }
/- ---- what is known of the tool: its line in the table, its words, its files; a list of numbers -/
def kIND (g : Buf) : UInt64 := bget g 0
def bAD (g : Buf) : UInt64 := bget g 1
def pLACE (g : Buf) : UInt64 := bget g 2     -- where its status is
def pROG (g : Buf) : UInt64 := bget g 3
def fROM (g : Buf) : UInt64 := bget g 4      -- its words behind the name: from here
def tO (g : Buf) : UInt64 := bget g 5        -- to here
def oPS (g : Buf) : UInt64 := bget g 6       -- behind the options; 0 if they are wrong
def oWN (g : Buf) : UInt64 := bget g 7       -- the end of the options that it gets
def lET (g : Buf) : UInt64 := bget g 8       -- the letters e q l w m c among the options: 1 2 4 8 16 32
def fST (g : Buf) : UInt64 := bget g 9       -- the files: from here
def lST (g : Buf) : UInt64 := bget g 10      -- to here
def mANY (g : Buf) : UInt64 := bget g 11     -- how many
-- of `uuencode`, whose other words begin at r: where the last one begins; or the end, if there is only one
def but1 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, r, z => z
  | n + 1, x, r, z => if r < z then (if past x r < z then but1 n x (past x r) z else r) else z
def about (x : List UInt8) (a e : UInt64) : Buf :=
  let t := table
  let j := line (len' t) x (a + 1) t 0
  let h := rd t j
  let i := past x a
  let z := last (len' x) x i e
  let w := find (len' t) t (j + 6) 47 + 1
  let q := opts (len' x) x t i z (j + 6) w 0 0
  let r := q.ops
  let l := q.xt
  let y : UInt64 := if h == 102 then but1 (len' x) x r z else z
  let g : UInt64 := if h == 103 || h == 104 then (if l &&& 1 == 1 || z ≤ r then r else past x r) else r
  let c : UInt64 := if h == 102 && y == r then 0 else count (len' x) x g y 0
  let b := bpush (bpush (bpush (bpush (bpush bnew h) (rd t (j + 1) - 48)) (rd t (j + 2))) ((rd t (j + 3) - 48) * 10 + (rd t (j + 4) - 48))) i
  bpush (bpush (bpush (bpush (bpush (bpush (bpush b z) r) (if w == j + 7 && rd t w == 10 then i else r)) l) g) (if c == 0 then g else y)) c
/- ---- what is done with it. R is where the words begin in the input, e where they end -/
def wORDS : UInt64 := 64
def app4 (n : UInt64) (o : Bytes) : Bytes := put (put (put (put o (n >>> 24)) (n >>> 16)) (n >>> 8)) n
-- a message: the bytes i .. j - 1, and one of these
def says (k : UInt64) (o : Bytes) : Bytes :=
  if k == 10 then puts o ": this disk was taken out or changed; restart to read it\n" else
  if k == 0 then puts o ": not there, there twice, damaged or slow; several disks: 1:/PATH\n" else if k == 1 then puts o ": more than 900000 bytes\n" else
  if k == 2 then puts o "more than 250 words for one tool\n" else if k == 3 then puts o "no name may begin with - here: write /NAME, or < FILE for the input\n" else if k == 4 then puts o "an input is wanted: a file, or |\n" else
  if k == 5 then puts o "two files are wanted\n" else if k == 6 then puts o "one file is wanted, and the patch as the input\n" else if k == 7 then puts o "only one file\n" else
  if k == 8 then puts o "printf: more than 1000 bytes of words\n" else puts o "an input is wanted: < FILE, or |\n"
def say (x : List UInt8) (i j k : UInt64) (s : C) : C :=
  let n := len s.b
  let b := says k (cut (len' x) x i j s.b)
  let l := len b - n
  { s with ng := s.ng + l, o := cp (bODY + n) (mSG + s.ng) l s.o, b := b }
def nums (s : C) : Bytes := w4 s.st (w4 s.co (w4 s.th (w4 s.mi (w4 s.cu (w4 s.g0 (w4 s.ng (w4 s.ne (w4 s.ni (w4 s.a (w4 s.lf (w4 s.ph [])))))))))))
def state (x : List UInt8) (e : UInt64) (s : C) : Bytes :=
  let y := s.e
  app (len' y) y 0 (len y) (cut (len' x) x wORDS e (w4 (len y) (w4 (e - wORDS) (nums s))))
-- what comes next, if the work is not too much. k 0: on with the next tool; 1: file or directory of n bytes, its name is at pTH, wanted at t; 2: run program t on the n bytes at 0
def goon (p k t n : UInt64) (o : Bytes) : Bytes :=
  if p == 9 then tell 53 0 0 0 rAW 0 o else if k == 0 then tell 54 4 0 0 rAW 0 o else if k == 1 then want n t o else exec t n o
def out (x : List UInt8) (e k t n : UInt64) (s : C) : List UInt8 :=
  let c := state x e s
  let l := len c
  answer (goon s.ph k t n (who 54 l rAW 64 (cp (bODY + len s.b) sCA l s.o))) (app (len' c) c 0 l s.b)
def pay (n : UInt64) (s : C) : C := if s.lf < n then { s with ph := 9 } else { s with lf := s.lf - n }
-- where the next tool begins, or the end
def next (x : List UInt8) (a e : UInt64) : UInt64 :=
  let z := last (len' x) x (past x a) e
  if z < e && rd x z == 11 then past x z else z
def cap (x : List UInt8) (s : C) : C :=
  let i := wORDS + s.a
  if 900000 < s.ne then say x (i + 1) (past x i - 1) 1 { s with ne := 0, ng := s.g0, st := 2 } else s
-- the pipeline is ready: what `step` needs for the line above the output, and for the messages
def whole (x : List UInt8) (e : UInt64) (s : C) : List UInt8 :=
  let b := cut (len' x) x wORDS e (w4 (e - wORDS) (w4 (s.ni - 1) []))
  let l := len b
  answer (tell 0 8 s.st s.lf rOW (l + s.ng) (cp mSG (rOW + l) s.ng (cp bODY rOW l []))) b
-- this tool is ready, with status s.st and s.ne bytes at rES; its messages, if there is one in this answer, go to their place first
def after (x : List UInt8) (e y : UInt64) (s : C) : List UInt8 :=
  let n := s.ne
  out x e 0 0 0 (pay n { s with ph := if y < e then 0 else 8, a := y - wORDS, ni := n + 1, o := if y < e then cp rES iNP n s.o else s.o })
def ready (x : List UInt8) (e : UInt64) (s : C) : List UInt8 := after x e (next x (wORDS + s.a) e) (cap x s)
-- it gives nothing but a message
def no (x : List UInt8) (e k : UInt64) (s : C) : List UInt8 := ready x e (say x 0 0 k { s with ne := 0, st := 2 })
-- nothing, with status k
def none' (x : List UInt8) (e k : UInt64) (s : C) : List UInt8 := ready x e { s with ne := 0, st := k }
-- too much for one run, or in the end; `cap` says so
def big (x : List UInt8) (e : UInt64) (s : C) : List UInt8 := ready x e { s with ne := 900001 }
-- program p on the words i .. j - 1, and n bytes from r on. h: the phase; w: 110 if it does not want to know how many words there are, 4 if it wants to know how many bytes
def runs (x : List UInt8) (e p i j r n h w : UInt64) (s : C) : List UInt8 :=
  let c := len s.b
  let b := words (len' x) x i j (if w == 110 then s.b else put s.b (count (len' x) x i j 0))
  let b := if w == 4 then app4 n b else b
  let l := len b - c
  out x e 2 p (l + n) { s with ph := h, o := cp r l n (cp (bODY + c) 0 l s.o), b := b }
-- the file whose name begins at i is wanted at t; w: 0, or how many `/` come behind it, 1 for `ls`, 2 for `find`; i is 0 for `ls` without a word
def file (x : List UInt8) (e i t w h : UInt64) (s : C) : List UInt8 :=
  let c := len s.b
  let j := if i == 0 then 0 else past x i - 1
  let b := cut (len' x) x i j s.b
  let b := if w == 0 || (i < j && rd x (j - 1) == 47) then b else put b 47
  let b := if w == 2 then put b 47 else b
  let l := len b - c
  out x e 1 t l { s with ph := h, cu := i, o := path (bODY + c) l s.o, b := b }
/- ---- how a tool begins. v: 0, or there is an input, one byte shorter -/
-- where the next file goes: with 4 bytes in front, for its length, or right behind the one before. If they are too long already, it is only counted
def place (h c k : UInt64) : UInt64 :=
  let c := if 900000 < c then 0 else c
  if h == 103 || h == 104 || h == 117 || h == 118 || h == 112 then cOL + 4 + c + 4 * k else cOL + c
def one (h : UInt64) : UInt64 := if h == 101 || h == 116 || h == 110 || h == 115 || h == 119 then 5 else 3
-- no file is named: the tool gets the input
def input (x : List UInt8) (e v : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let h := kIND g
  if h == 103 || h == 104 then
    if oPS g == tO g && lET g &&& 1 == 0 then runs x e (pROG g) (fROM g) (tO g) iNP 0 4 0 s else      -- not even a pattern: it says so itself
    if v == 0 then no x e 4 s else
    runs x e (pROG g) (fROM g) (tO g) iNP (v - 1) 4 4 s
  else if v == 0 then no x e 4 s else
  if h == 99 then ready x e { s with ne := v - 1, st := 0, o := cp iNP rES (v - 1) s.o } else
  runs x e (pROG g) (fROM g) (if h == 102 then tO g else oWN g) iNP (v - 1) (if h == 115 then 14 else 4) 0 s
-- its options are right, its words are not too many, and none of its files is `-`
def reads (x : List UInt8) (e v : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let h := kIND g
  let c := mANY g
  if (h == 118 || h == 117) && c != 2 then no x e 5 s else
  if h == 112 && c != 1 then no x e 6 s else
  if h == 102 && 1 < c then no x e 7 s else
  if c == 0 then input x e v g s else
  if h == 103 || h == 104 || h == 117 || h == 118 || h == 112 || h == 99 || h == 102 then file x e (fST g) (place h 0 0) 0 3 s else
  runs x e (pROG g) (fROM g) (oWN g) iNP 0 2 0 s
def start (x : List UInt8) (e v : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let h := kIND g
  let i := fROM g
  let z := tO g
  if h == 76 || h == 70 || (h == 68 && (i < z || v == 0)) then file x e (if i < z then i else 0) rES (if h == 76 then 1 else 2) 7 s else
  if h == 68 then runs x e 21 i i iNP (v - 1) 4 0 s else
  if h == 73 && v == 0 then no x e 9 s else
  if h == 87 || h == 73 || oPS g == 0 then
    if 250 < count (len' x) x i z 0 then no x e 2 s else
    if pROG g == 47 && 1000 < z - i then no x e 8 s else if h == 99 then none' x e 1 s else runs x e (pROG g) i z iNP (if h == 73 then v - 1 else 0) 4 (pLACE g) s
  else
  if 250 < count (len' x) x i (if h == 103 || h == 104 || h == 112 || h == 102 then z else oWN g) 0 then no x e 2 s else
  if minus (len' x) x (fST g) (lST g) == 1 then no x e 3 s else reads x e v g s
/- ---- all files for one run were asked for -/
-- `grep` and `sed`: -H if there are several, the words up to the first file, the names of those that are there, and these; or an empty one
def head (x : List UInt8) (h k : UInt64) (g : Buf) (y b : Bytes) : Bytes :=
  let b := put b (h + count (len' x) x (fROM g) (fST g) 0 + k)
  let b := app (len' y) y 0 (len y) (words (len' x) x (fROM g) (fST g) (if h == 1 then put (puts b "-H") 0 else b))
  if k == 0 then app4 0 b else b
def finds (x : List UInt8) (e : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let c := len s.b
  let k := s.th
  let b := head x (if kIND g == 103 && 1 < mANY g then 1 else 0) k g s.e s.b
  let l := len b - c
  let n := if k == 0 then 0 else s.co + 4 * k
  out x e 2 (pROG g) (l + n) { s with ph := if s.mi == 0 then 4 else 24, e := [], o := cp cOL l n (cp (bODY + c) 0 l s.o), b := b }
-- `patch`: the file with its length, and the patch, n bytes
def both (x : List UInt8) (e n : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let c := len s.b
  let b := words (len' x) x (fROM g) (tO g) (put s.b (count (len' x) x (fROM g) (tO g) 0))
  let l := len b - c
  let k := s.co + 4
  out x e 2 (pROG g) (l + k + n) { s with ph := 4, o := cp iNP (l + k) n (cp cOL l k (cp (bODY + c) 0 l s.o)), b := b }
-- `uuencode`: its options and the name, without the file in front of it
def named (x : List UInt8) (e : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let c := len s.b
  let b := put s.b (count (len' x) x (fROM g) (oPS g) 0 + count (len' x) x (lST g) (tO g) 0)
  let b := words (len' x) x (lST g) (tO g) (words (len' x) x (fROM g) (oPS g) b)
  let l := len b - c
  let n := s.co
  out x e 2 (pROG g) (l + n) { s with ph := 4, o := cp cOL l n (cp (bODY + c) 0 l s.o), b := b }
def collected (x : List UInt8) (e v : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let h := kIND g
  let w : UInt64 := if s.mi == 0 then 0 else bAD g
  if h == 103 || h == 104 then (if 900000 < s.co then big x e s else finds x e g s) else
  if s.mi != 0 && (h == 118 || h == 117 || h == 112 || h == 102 || h == 97) then none' x e w s else
  if h == 112 && v == 0 then no x e 4 s else
  if 900000 < s.co + (if h == 112 then v - 1 else 0) then big x e s else
  if h == 112 then both x e (v - 1) g s else if h == 102 then named x e g s else
  if h == 118 || h == 117 then runs x e (pROG g) (fROM g) (if h == 117 then tO g else oWN g) cOL (s.co + 8) 4 0 s else
  if s.th == 0 then none' x e w s else
  if h == 99 then ready x e { s with ne := s.co, st := w, o := cp cOL rES s.co s.o } else
  runs x e (pROG g) (fROM g) (oWN g) cOL s.co 34 0 { s with st := w }
/- ---- `wc`: the numbers of a file, and in the end the lines -/
-- the number at i, and where it ends
structure N where
  v : UInt64
  i : UInt64
def num : Nat → List UInt8 → UInt64 → UInt64 → N
  | 0, x, i, v => { v := v, i := i }
  | n + 1, x, i, v => if 48 ≤ rd x i && rd x i ≤ 57 then num n x (i + 1) (v * 10 + (rd x i - 48)) else { v := v, i := i }
def blank : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 32 then blank n x (i + 1) else i
-- three numbers with blanks in front
def three (x : List UInt8) (i : UInt64) (o : Bytes) : Bytes :=
  let a := num 20 x (blank (len' x) x i) 0
  let b := num 20 x (blank (len' x) x a.i) 0
  let c := num 20 x (blank (len' x) x b.i) 0
  w4 c.v (w4 b.v (w4 a.v o))
def b4 (b : Bytes) (i : UInt64) : UInt64 := rd b i + rd b (i + 1) * 256 + rd b (i + 2) * 65536 + rd b (i + 3) * 16777216
-- the sum of the numbers at i, i + 16, ..
def sum : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, b, i, a => a
  | n + 1, b, i, a => if i < len b then sum n b (i + 16) (a + b4 b i) else a
-- one number v, if its letter is asked for; f: the letters in front of it that are; w: at least so wide
def col (x : List UInt8) (f y w v : UInt64) (o : Bytes) : Bytes := if y == 0 then o else decPad x v w (if f == 0 then o else put o 32)
def lines : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, y, i, l, w, o => o
  | n + 1, x, y, i, l, w, o =>
    if i < len y then
      let k := b4 y i
      let c := b4 y (i + 12)
      let o := col x (l &&& 28) (l &&& 32) w c (col x (l &&& 12) (l &&& 16) w c (col x (l &&& 4) (l &&& 8) w (b4 y (i + 8)) (col x 0 (l &&& 4) w (b4 y (i + 4)) o)))
      let o := put o 32
      lines n x y (i + 16) l w (put (if k == 0 then puts o "total" else cut (len' x) x k (past x k - 1) o) 10)
    else o
def counts (x : List UInt8) (e : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let l := if lET g &&& 60 == 0 then 44 else lET g &&& 60
  let y := s.e
  let t := sum (len' y) y 12 0
  let w := if mANY g < 2 && (l == 4 || l == 8 || l == 16 || l == 32) then 1 else digitCount 20 t
  let u := if mANY g < 2 then y else w4 t (w4 (sum (len' y) y 8 0) (w4 (sum (len' y) y 4 0) (w4 0 y)))
  let c := len s.b
  let b := lines (len' u) x u 0 l w s.b
  let n := len b - c
  ready x e { s with ne := n, st := if s.mi == 0 then 0 else bAD g, e := [], o := cp (bODY + c) rES n s.o, b := b }
/- ---- the next file, or there is none -/
def follow (x : List UInt8) (e v h : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let k := past x s.cu
  if h == 7 then
    let w := kIND g
    if s.cu != 0 && k < tO g then file x e k (rES + (if 900000 < s.ne then 0 else s.ne)) (if w == 76 then 1 else 2) 7 s else
    if s.mi != 0 then (if w == 68 then none' x e 2 s else ready x e { s with st := 2 }) else
    if w == 68 && s.ne < 900001 then runs x e 21 e e rES s.ne 34 0 { s with st := 0 } else ready x e { s with st := 0 }
  else if k < lST g then file x e k (if h == 5 then cOL else place (kIND g) s.co s.th) 0 h s else
  if h == 3 then collected x e v g s else if kIND g == 119 then counts x e g s else ready x e { s with st := if s.mi == 0 then 0 else bAD g }
-- it is not there, k is 2, or too long, 3
def lacks (x : List UInt8) (k : UInt64) (s : C) : C := say x s.cu (if s.cu == 0 then 0 else past x s.cu - 1) (k - 2) { s with mi := s.mi + 1 }
-- one of several for one run is there: n bytes, its last one is l
def adds (x : List UInt8) (h n l : UInt64) (s : C) : C :=
  let c := len s.b
  let t := place h s.co s.th
  let k := s.co + n
  if h == 103 || h == 104 || h == 117 || h == 118 || h == 112 then
    { s with th := s.th + 1, co := k, e := if h == 103 || h == 104 then words (len' x) x s.cu (past x s.cu) s.e else s.e, o := cp (bODY + c) (t - 4) 4 s.o, b := app4 n s.b }
  else if (h == 108 || h == 97) && n != 0 && l != 10 then { s with th := s.th + 1, co := k + 1, o := cp (bODY + c) (t + n) 1 s.o, b := put s.b 10 }
  else { s with th := s.th + 1, co := k }
/- ---- what a run gave: at rAW -/
-- n bytes from r on, behind what is there
def puts' (r n : UInt64) (s : C) : C := { s with ne := s.ne + n, o := if 900000 < s.ne then s.o else cp r (rES + s.ne) n s.o }
-- one of several runs: n bytes, the first one is the status; q: where the input of `call` has them
def part (x : List UInt8) (n q : UInt64) (g : Buf) (s : C) : C :=
  let h := kIND g
  let c := len s.b
  if h == 119 then { s with th := s.th + 1, e := three x (q + 1) (w4 s.cu s.e) } else
  if h == 116 && 1 < mANY g then
    let b := puts (if s.th == 0 then s.b else put s.b 10) "==> "
    let b := puts (cut (len' x) x s.cu (past x s.cu - 1) b) " <==\n"
    let l := len b - c
    puts' (rAW + 1) (n - 1) (puts' (bODY + c) l { s with th := s.th + 1, b := b })
  else if h == 110 || h == 115 then
    let b := put (cut (len' x) x s.cu (past x s.cu - 1) (if h == 115 then puts s.b "  " else puts s.b " ")) 10
    let l := len b - c
    puts' (bODY + c) l (puts' (rAW + 1) (n - 2) { s with th := s.th + 1, b := b })
  else puts' (rAW + 1) (n - 1) { s with th := s.th + 1 }
-- the only run is over, in phase h; n bytes, the last one is l, the first one is at q in the input
def gives (x : List UInt8) (e h n l q : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let p := if kIND g == 76 || kIND g == 70 then 102 else pLACE g
  let t := if p == 102 then rd x q else if p == 108 then l else 0
  let r := if p == 102 then rAW + 1 else rAW
  let k := if p == 110 then n else n - 1
  if h == 14 && t == 0 then
    let c := len s.b
    ready x e { s with ne := k + 3, st := 0, o := cp (bODY + c) (rES + (k - 1)) 4 (cp r rES (k - 1) s.o), b := puts s.b "  -\n" } else
  let w := if h == 34 then s.st else if h == 24 && t < 2 && (t == 1 || kIND g != 103 || lET g &&& 2 == 0) then bAD g else t
  if h == 24 && s.th == 0 && t < 2 && (t == 1 || kIND g != 103 || lET g &&& 2 == 0) then none' x e w s else
  ready x e { s with ne := k, st := w, o := cp r rES k s.o }
/- ---- the events. e: the end of the words; k: what came, n: how much, l: its last byte -/
def look : UInt64 := 65536
-- a tool begins: the file behind `<`, or its input
def tool (x : List UInt8) (e : UInt64) (s : C) : List UInt8 :=
  let a := wORDS + s.a
  let z := last (len' x) x (past x a) e
  if z < e && rd x z == 11 then file x e (z + 1) iNP 0 1 { s with ne := 0, g0 := s.ng, mi := 0, th := 0, co := 0, st := 0, e := [] } else
  start x e s.ni (about x a e) { s with ne := 0, g0 := s.ng, mi := 0, th := 0, co := 0, st := 0, e := [] }
def cost (h k n v : UInt64) : UInt64 := if h == 0 then look + (if v == 0 then 0 else v - 1) else if h == 1 || h == 3 || h == 5 then (if k == 1 then look + 9 * n else look) else if h == 7 then (if k == 1 then look + 8 * n else look) else 0
def event (x : List UInt8) (e k n l h : UInt64) (g : Buf) (s : C) : List UInt8 :=
  let v := s.ni
  if s.ph == 9 then out x e 0 0 0 s else
  if k == 6 then after x e e (say x s.cu (if s.cu == 0 then 0 else past x s.cu - 1) 10 { s with ne := 0, ng := 0, st := 2 }) else
  if h == 0 then tool x e s else
  if h == 1 then (if k == 1 then start x e (n + 1) g { s with ni := n + 1 } else none' x e 1 (lacks x k s)) else
  if h == 7 then (if k == 1 then follow x e v 7 g { s with ne := s.ne + n } else follow x e v 7 g (lacks x k s)) else
  if h == 3 then (if k == 1 then follow x e v 3 g (adds x (kIND g) n l s) else follow x e v 3 g (lacks x k s)) else
  if h == 5 then (if k == 1 then runs x e (pROG g) (fROM g) (if kIND g == 119 then fROM g else oWN g) cOL n 6 0 s else follow x e v 5 g (lacks x k s)) else
  if h == 8 then whole x e s else
  let q := e + l4 x 60
  if h == 6 then (if k == 1 then follow x e v 5 g (part x n q g s) else follow x e v 5 g { s with ne := s.ne + 900001, th := s.th + 1 }) else
  if k != 1 then big x e s else
  if h == 2 && rd x q == 0 then (if kIND g == 111 && 1 < mANY g then no x e 7 s else file x e (fST g) cOL 0 (one (kIND g)) s) else
  gives x e h n l q g s
def m (x : List UInt8) : List UInt8 :=
  let k := rd x 0
  let n := l4 x 4
  if k == 5 then
    let b := cut (len' x) x 8 (len x) (w4 0 (w4 (len x - 8) (nulls 40 40 (w4 n (w4 0 [])))))
    answer (tell 54 4 0 0 rAW 0 (who 54 (len b) rAW 64 (cp bODY sCA (len b) []))) b
  else
    let e := wORDS + l4 x 56
    let h := l4 x 8
    let s : C := { ph := h, lf := l4 x 12, a := l4 x 16, ni := l4 x 20, ne := l4 x 24, ng := l4 x 28, g0 := l4 x 32, cu := l4 x 36, mi := l4 x 40, th := l4 x 44, co := l4 x 48, st := l4 x 52, e := cut (len' x) x e (e + l4 x 60) [], o := [], b := [] }
    event x e k n (rd x 1) h (about x (wORDS + s.a) e) (pay (cost h k n s.ni) s)

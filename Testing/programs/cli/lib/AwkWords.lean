-- awk: the text of a program into words. A word is three numbers: what it is, and two more
--   1 a number a, 2 a text a .. b - 1, 3 the name number a, 4 the function a, from 16 on a sign or a word of the language; 0 is the end
-- 0 the program is wrong, 1 fine, 2 something this awk does not have yet, 3 too much text
structure Cut3 where
  h : Buf
  t : UInt64
  i : UInt64
  ok : UInt64
def isLet (c : UInt64) : UInt64 := if 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || c == 95 then 1 else 0
def isName (c : UInt64) : UInt64 := if isLet c == 1 || isDig c == 1 then 1 else 0
def nameEnd : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => i
  | n + 1, h, i, e => if i < e && isName (bget h i) == 1 then nameEnd n h (i + 1) e else i
def isOct (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 55 then 1 else 0
-- the number in up to three digits 0 .. 7
structure Oct where
  k : UInt64
  to : UInt64
def octAt (h : Buf) (i e : UInt64) : Oct :=
  if !(i < e && isOct (bget h i) == 1) then { k := 0, to := i } else
  let a : UInt64 := bget h i - 48
  if !(i + 1 < e && isOct (bget h (i + 1)) == 1) then { k := a, to := i + 1 } else
  let b : UInt64 := a * 8 + (bget h (i + 1) - 48)
  if !(i + 2 < e && isOct (bget h (i + 2)) == 1) then { k := b, to := i + 2 } else { k := b * 8 + (bget h (i + 2) - 48), to := i + 3 }
-- the byte that \c stands for, 0 if none
def slashByte (c : UInt64) : UInt64 :=
  if c == 110 then 10 else if c == 116 then 9 else if c == 114 then 13 else if c == 97 then 7 else if c == 98 then 8 else if c == 102 then 12 else if c == 118 then 11 else if c == 92 || c == 34 || c == 47 then c else 0
-- the text from i on, up to the next quote (q is 1) or to e, goes to t; i is then behind it
def unquote : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Cut3
  | 0, q, i, e, t, h => { h := h, t := t, i := i, ok := 0 }
  | n + 1, q, i, e, t, h =>
    if !(i < e) then { h := h, t := t, i := i, ok := if q == 1 then 0 else 1 } else
    if bsize h ≤ t then { h := h, t := t, i := i, ok := 3 } else
    let c := bget h i
    if q == 1 && c == 34 then { h := h, t := t, i := i + 1, ok := 1 } else
    if q == 1 && c == 10 then { h := h, t := t, i := i, ok := 0 } else
    if c == 92 then
      let o := octAt h (i + 1) e
      if o.k != 0 && o.k < 256 then unquote n q o.to e (t + 1) (bset h t o.k) else
      if !(i + 1 < e) then { h := h, t := t, i := i, ok := 0 } else
      let d := slashByte (bget h (i + 1))
      if d == 0 then { h := h, t := t, i := i, ok := 0 } else unquote n q (i + 2) e (t + 1) (bset h t d)
    else unquote n q (i + 1) e (t + 1) (bset h t c)
-- up to 8 bytes as one number
def packName : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, i, e, a => a
  | n + 1, h, i, e, a => if i < e then packName n h (i + 1) e (a * 256 + bget h i) else a
-- what a name is, from its first 8 bytes a and the next 8 b: 0 a name of the program's own, 1 one this awk does not have, 2 not yet, 16 .. a word of the language, 64 .. a function, 100 .. one of awk's own variables
def shortWord (a : UInt64) : UInt64 :=
  if a == 284630141262 then 17 else  -- BEGIN
  if a == 4542020 then 18 else  -- END
  if a == 26982 then 19 else  -- if
  if a == 1701606245 then 20 else  -- else
  if a == 512852847717 then 21 else  -- while
  if a == 25711 then 22 else  -- do
  if a == 6713202 then 23 else  -- for
  if a == 26990 then 2 else  -- in
  if a == 422826041707 then 25 else  -- break
  if a == 7165066978433856869 then 26 else  -- continue
  if a == 1852143732 then 27 else  -- next
  if a == 1702390132 then 28 else  -- exit
  if a == 110386773062757 then 2 else  -- delete
  if a == 482955849332 then 30 else  -- print
  if a == 123636697429094 then 2 else  -- printf
  if a == 119182899770472 then 64 else  -- length
  if a == 126948000101490 then 65 else  -- substr
  if a == 452823639416 then 66 else  -- index
  if a == 495807392116 then 2 else  -- split
  if a == 7566690 then 2 else  -- sub
  if a == 1735619938 then 2 else  -- gsub
  if a == 469786452840 then 2 else  -- match
  if a == 32773608815682930 then 67 else  -- tolower
  if a == 32773647486707058 then 68 else  -- toupper
  if a == 32493259019154534 then 2 else  -- sprintf
  if a == 6909556 then 69 else  -- int
  if a == 7382928537577680750 then 1 else  -- function
  if a == 1718972003 then 1 else  -- func
  if a == 29103473310658149 then 1 else  -- getline
  if a == 7954896758149573733 then 1 else  -- nextfile
  if a == 126965465245037 then 1 else  -- system
  if a == 427021005669 then 1 else  -- close
  if a == 112590092333928 then 1 else  -- fflush
  if a == 1918987876 then 1 else  -- rand
  if a == 495840226916 then 1 else  -- srand
  if a == 7563630 then 1 else  -- sin
  if a == 6516595 then 1 else  -- cos
  if a == 418564369970 then 1 else  -- atan2
  if a == 6649968 then 1 else  -- exp
  if a == 7106407 then 1 else  -- log
  if a == 1936814708 then 1 else  -- sqrt
  if a == 125780071117422 then 1 else  -- return
  if a == 19507905897320270 then 1 else  -- ENVIRON
  if a == 1095911235 then 1 else  -- ARGC
  if a == 1095911254 then 1 else  -- ARGV
  if a == 21075 then 1 else  -- RS
  if a == 21076 then 1 else  -- RT
  if a == 1179664724 then 1 else  -- FPAT
  if a == 18657949116220485 then 1 else  -- BINMODE
  if a == 1279872596 then 1 else  -- LINT
  if a == 5787775621535778383 then 1 else  -- PROCINFO
  if a == 91643014562114 then 1 else  -- SYMTAB
  if a == 19797042995151170 then 1 else  -- FUNCTAB
  if a == 297733869135 then 1 else  -- ERRNO
  if a == 71821639110212 then 1 else  -- ARGIND
  if a == 126956707537768 then 1 else  -- switch
  if a == 1667330917 then 1 else  -- case
  if a == 28258988067220596 then 1 else  -- default
  if a == 6385252 then 1 else  -- and
  if a == 28530 then 1 else  -- or
  if a == 7892850 then 1 else  -- xor
  if a == 427071205484 then 1 else  -- compl
  if a == 119242928776820 then 1 else  -- lshift
  if a == 125839998543476 then 1 else  -- rshift
  if a == 113685342418274 then 1 else  -- gensub
  if a == 418548511348 then 1 else  -- asort
  if a == 107148418905193 then 1 else  -- asorti
  if a == 8319400196025445733 then 1 else  -- strftime
  if a == 32503159102991717 then 1 else  -- systime
  if a == 120308281994597 then 1 else  -- mktime
  if a == 8319400256071431533 then 1 else  -- strtonum
  if a == 8097881644145076596 then 1 else  -- patsplit
  if a == 128064925560678 then 1 else  -- typeof
  if a == 29681734923739513 then 1 else  -- isarray
  if a == 29676245855069285 then 1 else  -- include
  if a == 1819238756 then 1 else  -- load
  if a == 20038 then 100 else  -- NF
  if a == 20050 then 101 else  -- NR
  if a == 4607570 then 102 else  -- FNR
  if a == 18003 then 103 else  -- FS
  if a == 5195347 then 104 else  -- OFS
  if a == 5198419 then 105 else  -- ORS
  if a == 91625650079056 then 106 else  -- SUBSEP
  if a == 5064663116504190277 then 107 else  -- FILENAME
  if a == 90517849330260 then 108 else  -- RSTART
  if a == 23164808640025672 then 109 else  -- RLENGTH
  if a == 18946021313105236 then 110 else  -- CONVFMT
  if a == 1330007380 then 111 else  -- OFMT
  0
def longWord (a b : UInt64) : UInt64 :=
  if a == 5064655449821235524 && b == 5523539 then 1 else  -- FIELDWIDTHS
  if a == 5280275190704849729 && b == 21317 then 1 else  -- IGNORECASE
  if a == 6072356791525526849 && b == 18766 then 1 else  -- TEXTDOMAIN
  if a == 7233739111930291576 && b == 116 then 1 else  -- dcgettext
  if a == 7233746816849966181 && b == 30836 then 1 else  -- dcngettext
  if a == 7091320466000148596 && b == 110429739247982 then 1 else  -- bindtextdomain
  if a == 7953758699408875875 && b == 101 then 1 else  -- namespace
  0
def nameCode (h : Buf) (i e : UInt64) : UInt64 :=
  if 16 < e - i then 0 else
  if 8 < e - i then longWord (packName 8 h i (i + 8) 0) (packName 8 h (i + 8) e 0) else shortWord (packName 8 h i e 0)
-- the names of the program's own are 12, 13, ..; w: two numbers for each, where it stands
def nameAt : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, h, i, e, k, w => k
  | n + 1, h, i, e, k, w => if k < bsize w then (if equalAt h i e (bget w k) (bget w (k + 1)) == 1 then k else nameAt n h i e (k + 2) w) else k
-- the sign at c, d and the length of it; 2 for one that is not there yet, 0 for none
structure Sig where
  k : UInt64
  to : UInt64
def signAt (c d i : UInt64) : Sig :=
  if c == 42 && d == 42 || c == 62 && d == 62 then { k := 0, to := i } else
  if c == 38 then (if d == 38 then { k := 33, to := i + 2 } else { k := 0, to := i }) else
  if c == 124 then (if d == 124 then { k := 34, to := i + 2 } else { k := 66, to := i + 1 }) else
  if c == 43 then (if d == 43 then { k := 35, to := i + 2 } else if d == 61 then { k := 37, to := i + 2 } else { k := 55, to := i + 1 }) else
  if c == 45 then (if d == 45 then { k := 36, to := i + 2 } else if d == 61 then { k := 38, to := i + 2 } else { k := 56, to := i + 1 }) else
  if c == 42 then (if d == 61 then { k := 39, to := i + 2 } else { k := 57, to := i + 1 }) else
  if c == 47 then (if d == 61 then { k := 40, to := i + 2 } else { k := 58, to := i + 1 }) else
  if c == 37 then (if d == 61 then { k := 41, to := i + 2 } else { k := 59, to := i + 1 }) else
  if c == 94 then (if d == 61 then { k := 42, to := i + 2 } else { k := 60, to := i + 1 }) else
  if c == 61 then (if d == 61 then { k := 43, to := i + 2 } else { k := 71, to := i + 1 }) else
  if c == 60 then (if d == 61 then { k := 44, to := i + 2 } else { k := 62, to := i + 1 }) else
  if c == 62 then (if d == 61 then { k := 45, to := i + 2 } else { k := 63, to := i + 1 }) else
  if c == 33 then (if d == 61 then { k := 46, to := i + 2 } else if d == 126 then { k := 2, to := i } else { k := 61, to := i + 1 }) else
  if c == 123 then { k := 47, to := i + 1 } else
  if c == 125 then { k := 48, to := i + 1 } else
  if c == 40 then { k := 49, to := i + 1 } else
  if c == 41 then { k := 50, to := i + 1 } else
  if c == 59 then { k := 53, to := i + 1 } else
  if c == 44 then { k := 54, to := i + 1 } else
  if c == 63 then { k := 67, to := i + 1 } else
  if c == 58 then { k := 68, to := i + 1 } else
  if c == 36 then { k := 70, to := i + 1 } else
  if c == 93 then { k := 52, to := i + 1 } else
  if c == 91 || c == 126 then { k := 2, to := i } else { k := 0, to := i }
-- behind these a / divides
def valueEnds (p a : UInt64) : UInt64 := if p == 1 || p == 2 || p == 3 || p == 4 && a == 0 || p == 50 || p == 52 || p == 70 || p == 35 || p == 36 then 1 else 0
def lineStop : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, h, i, e => i
  | n + 1, h, i, e => if i < e && bget h i != 10 then lineStop n h (i + 1) e else i
structure Wds where
  h : Buf
  t : UInt64
  w : Buf
  nm : Buf
  ok : UInt64
def word3 (w : Buf) (c a b : UInt64) : Buf := bpush (bpush (bpush w c) a) b
def words3 : Nat → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf → Wds
  | 0, i, e, t, h, w, nm => { h := h, t := t, w := w, nm := nm, ok := 0 }
  | n + 1, i, e, t, h, w, nm =>
    if !(i < e) then { h := h, t := t, w := w, nm := nm, ok := 1 } else
    if 2000000 < bsize w || 2000000 < bsize nm then { h := h, t := t, w := w, nm := nm, ok := 3 } else
    let c := bget h i
    let d : UInt64 := if i + 1 < e then bget h (i + 1) else 0
    if c == 32 || c == 9 then words3 n (i + 1) e t h w nm else
    if c == 10 then words3 n (i + 1) e t h (word3 w 16 0 0) nm else
    if c == 35 then words3 n (lineStop 1099511627776 h (i + 1) e) e t h w nm else
    if c == 92 then (if d == 10 then words3 n (i + 2) e t h w nm else { h := h, t := t, w := w, nm := nm, ok := 0 }) else
    if c == 34 then
      let r := unquote 1099511627776 1 (i + 1) e t h
      let k := r.ok
      let u := r.t
      let j := r.i
      if k != 1 then { h := r.h, t := u, w := w, nm := nm, ok := k } else words3 n j e u r.h (word3 w 2 t u) nm
    else if isLet c == 1 then
      let j := nameEnd 1099511627776 h i e
      let k := nameCode h i j
      if k == 1 then { h := h, t := t, w := w, nm := nm, ok := 0 } else
      if k == 2 then { h := h, t := t, w := w, nm := nm, ok := 2 } else
      if k != 0 && k < 64 then words3 n j e t h (word3 w k 0 0) nm else
      if 64 ≤ k && k < 100 then words3 n j e t h (word3 w 4 (k - 64) 0) nm else
      if j < e && bget h j == 40 then { h := h, t := t, w := w, nm := nm, ok := 0 } else
      if 100 ≤ k then words3 n j e t h (word3 w 3 (k - 100) 0) nm else
      let p := nameAt 1099511627776 h i j 0 nm
      let nm := if p < bsize nm then nm else bpush (bpush nm i) j
      words3 n j e t h (word3 w 3 (p / 2 + 12) 0) nm
    else
      let r := plainNum h i e
      if r.got == 1 then
        if c == 48 && (d == 120 || d == 88) || r.why != 0 then { h := h, t := t, w := w, nm := nm, ok := 0 } else words3 n r.to e t h (word3 w 1 r.k 0) nm
      else
      if c == 47 && (if 0 < bsize w then valueEnds (bget w (bsize w - 3)) (bget w (bsize w - 2)) else 0) == 0 then { h := h, t := t, w := w, nm := nm, ok := 2 } else
      let s := signAt c d i
      if s.k == 0 || s.k == 2 then { h := h, t := t, w := w, nm := nm, ok := s.k } else words3 n s.to e t h (word3 w s.k 0 0) nm

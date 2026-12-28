-- tr [-cds] SET1 [SET2] < FILE: characters of SET1 become those of SET2; -d: they go; -s: equal ones in a row become one; -c: SET1 is all other characters.
-- SET: characters, a-z, \n \t \\ \a \b \f \r \v \NNN (octal), [:alpha:] and the other classes.
-- lib: Text Args Opts Lit
-- stdin: yes
-- args: count
-- status: first
structure Chr where
  c : UInt64
  to : UInt64
def octal (c : UInt64) : UInt64 := if 48 ≤ c && c ≤ 55 then 1 else 0
def named (c : UInt64) : UInt64 := if c == 110 then 10 else if c == 116 then 9 else if c == 97 then 7 else if c == 98 then 8 else if c == 102 then 12 else if c == 114 then 13 else if c == 118 then 11 else c
-- the character at i and the place after it
def one (x : List UInt8) (i : UInt64) : Chr :=
  let a : UInt64 := rd x (i + 1)
  if rd x i != 92 || a == 0 then { c := rd x i, to := i + 1 } else
  if octal a == 0 then { c := named a, to := i + 2 } else
  let b : UInt64 := rd x (i + 2)
  if octal b == 0 then { c := a - 48, to := i + 2 } else
  let d : UInt64 := rd x (i + 3)
  if octal d == 0 || 51 < a then { c := (a - 48) * 8 + (b - 48), to := i + 3 } else { c := ((a - 48) * 8 + (b - 48)) * 8 + (d - 48), to := i + 4 }
-- which class `[:name:]` stands at i; 0: none
def classAt (x : List UInt8) (i : UInt64) : UInt64 :=
  if lit 8 x i 0x3a5b == 0 then 0 else
  if lit 8 x (i + 2) 0x5d3a6168706c61 == 1 then 1 else if lit 8 x (i + 2) 0x5d3a7469676964 == 1 then 2 else if lit 8 x (i + 2) 0x5d3a6d756e6c61 == 1 then 3 else
  if lit 8 x (i + 2) 0x5d3a7265707075 == 1 then 4 else if lit 8 x (i + 2) 0x5d3a7265776f6c == 1 then 5 else if lit 8 x (i + 2) 0x5d3a6563617073 == 1 then 6 else
  if lit 8 x (i + 2) 0x5d3a6b6e616c62 == 1 then 7 else if lit 8 x (i + 2) 0x5d3a74636e7570 == 1 then 8 else if lit 8 x (i + 2) 0x5d3a746e697270 == 1 then 9 else
  if lit 8 x (i + 2) 0x5d3a6870617267 == 1 then 10 else if lit 8 x (i + 2) 0x5d3a6c72746e63 == 1 then 11 else if lit 8 x (i + 2) 0x5d3a746967696478 == 1 then 12 else 0
-- 1 if c is in the class k
def inClass (k c : UInt64) : UInt64 :=
  let d : UInt64 := if 48 ≤ c && c ≤ 57 then 1 else 0
  let u : UInt64 := if 65 ≤ c && c ≤ 90 then 1 else 0
  let l : UInt64 := if 97 ≤ c && c ≤ 122 then 1 else 0
  let g : UInt64 := if 33 ≤ c && c ≤ 126 then 1 else 0
  if k == 1 then u + l else if k == 2 then d else if k == 3 then u + l + d else if k == 4 then u else if k == 5 then l else
  if k == 6 then (if c == 32 || 9 ≤ c && c ≤ 13 then 1 else 0) else if k == 7 then (if c == 32 || c == 9 then 1 else 0) else
  if k == 8 then g - (u + l + d) else if k == 9 then (if c == 32 then 1 else g) else if k == 10 then g else if k == 11 then (if c < 32 || c == 127 then 1 else 0) else
  if d == 1 || 65 ≤ c && c ≤ 70 || 97 ≤ c && c ≤ 102 then 1 else 0
-- append the characters c .. in class k
def classAll : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, k, c, b => b
  | n + 1, k, c, b => if inClass k c == 1 then classAll n k (c + 1) (bpush b c) else classAll n k (c + 1) b
-- append c .. d
def range : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, c, d, b => b
  | n + 1, c, d, b => if c ≤ d then range n (c + 1) d (bpush b c) else b
-- append the characters of the SET at i; 999 last if it is wrong
def expand : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b =>
    if rd x i == 0 then b else
    let k : UInt64 := classAt x i
    if k != 0 then expand n x (if k == 12 then i + 10 else i + 9) (classAll 256 k 0 b) else
    let p := one x i
    if rd x p.to == 45 && rd x (p.to + 1) != 0 then
      let q := one x (p.to + 1)
      if q.c < p.c then bpush b 999 else expand n x q.to (range 256 p.c q.c b)
    else expand n x p.to (bpush b p.c)
-- 1 if c is in the buffer
def has1 : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, c, k, a => 0
  | n + 1, x, c, k, a => if k < bsize a then (if bget a k == c then 1 else has1 n x c (k + 1) a) else 0
-- the characters that are not in a
def others : Nat → List UInt8 → UInt64 → Buf → Buf → Buf
  | 0, x, c, a, b => b
  | n + 1, x, c, a, b => if has1 65536 x c 0 a == 1 then others n x (c + 1) a b else others n x (c + 1) a (bpush b c)
-- c with SET1 a and SET2 b: the character of b at the last place where c is in a; the last one of b, if b is too short
def change : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf → UInt64 → UInt64
  | 0, x, c, k, a, b, r => r
  | n + 1, x, c, k, a, b, r =>
    if k < bsize a then change n x c (k + 1) a b (if bget a k == c then bget b (if k < bsize b then k else bsize b - 1) else r) else r
-- d: 1 if the characters of a go, t: 1 if they become those of b, s: 2 if equal characters of a in a row become one, 1 if those of b, 0 if none; p is the character before (256: none)
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, d, t, s, a, b, i, e, p, o => o
  | n + 1, x, d, t, s, a, b, i, e, p, o =>
    if i < e then
      if d == 1 && has1 65536 x (rd x i) 0 a == 1 then go n x d t s a b (i + 1) e p o else
      let c : UInt64 := if t == 1 then change 65536 x (rd x i) 0 a b (rd x i) else rd x i
      if s != 0 && c == p && (if s == 1 then has1 65536 x c 0 b else has1 65536 x c 0 a) == 1 then go n x d t s a b (i + 1) e p o else go n x d t s a b (i + 1) e c (put o c)
    else o
-- 1 if the last number is 999
def wrong1 (a : Buf) : UInt64 := if bsize a == 0 then 0 else if bget a (bsize a - 1) == 999 then 1 else 0
def flag (x : List UInt8) (q : UInt64) : UInt64 := if (optOf x 0x73644363 0 q).val == 0 then 0 else 1
-- SET2, if there is one
def second (x : List UInt8) (two q : UInt64) (b : Buf) : Buf := if two == 1 then expand (len' x) x q b else b
-- the characters that are not in a, if c is not 0
def turned (x : List UInt8) (c : UInt64) (a : Buf) (b : Buf) : Buf := if c == 0 then a else others 256 x 0 a b
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x73644363 0 0).ops
  if p == 0 || p == e then put [] 1 else
  let q : UInt64 := argEnd (len' x) x p + 1
  let two : UInt64 := if q == e then 0 else 1
  if two == 1 && argEnd (len' x) x q + 1 != e then put [] 1 else
  let d : UInt64 := flag x 100
  let s : UInt64 := flag x 115
  if two == 0 && d == s || two == 1 && d == 1 && s == 0 then put [] 1 else
  let t : UInt64 := if two == 1 && d == 0 then 1 else 0
  let a1 := expand (len' x) x p bnew
  let b := second x two q bnew
  if wrong1 a1 == 1 || wrong1 b == 1 || 65536 < bsize a1 || 65536 < bsize b || t == 1 && bsize b == 0 then put [] 1 else
  go (len' x) x d t (if s == 0 then 0 else 2 - two) (turned x (flag x 99 + flag x 67) a1 bnew) b e (len x) 256 (put [] 0)

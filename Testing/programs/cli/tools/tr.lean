-- tr [-cds] SET1 [SET2] < FILE: characters of SET1 become those of SET2; -d: they go; -s: equal ones in a row become one; -c: SET1 is all other characters.
-- SET: characters, a-z, \n \t \\ \a \b \f \r \v \NNN (octal), [:alpha:] and the other classes, [=c=] for c; in SET2
-- also [c*n] (c n times, n at most 65536, octal behind 0), and once, when translating, [c*] (as often as SET1 needs).
-- lib: Text Args Opts Lit Class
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
-- append the characters c .. in class k
def classAll : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, k, c, b => b
  | n + 1, k, c, b => if inClass k c == 1 then classAll n k (c + 1) (bpush b c) else classAll n k (c + 1) b
-- append c .. d
def range : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, c, d, b => b
  | n + 1, c, d, b => if c ≤ d then range n (c + 1) d (bpush b c) else b
-- the digits of a number to base b at i; more than 65536 stays more
def count : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Chr
  | 0, x, b, i, w => { c := w, to := i }
  | n + 1, x, b, i, w =>
    if 48 ≤ rd x i && rd x i < 48 + b then
      let u : UInt64 := w * b + (rd x i - 48)
      count n x b (i + 1) (if 100000 < u then 100000 else u)
    else { c := w, to := i }
-- k: 1 [=c=], 2 [c*n], 0 neither
structure Br where
  k : UInt64
  c : UInt64
  n : UInt64
  to : UInt64
def repeated (x : List UInt8) (i : UInt64) : Br :=
  let p := one x (i + 1)
  if rd x i != 91 || rd x (i + 1) == 0 || rd x p.to != 42 then { k := 0, c := 0, n := 0, to := 0 } else
  let d := count (len' x) x (if rd x (p.to + 1) == 48 then 8 else 10) (p.to + 1) 0
  if rd x d.to != 93 then { k := 0, c := 0, n := 0, to := 0 } else { k := 2, c := p.c, n := d.c, to := d.to + 1 }
def bracket (x : List UInt8) (i : UInt64) : Br :=
  let p := one x (i + 2)
  if rd x i == 91 && rd x (i + 1) == 61 && rd x (i + 2) != 0 && rd x p.to == 61 && rd x (p.to + 1) == 93 then { k := 1, c := p.c, n := 1, to := p.to + 2 } else repeated x i
-- append k times c
def copies : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, c, k, b => b
  | n + 1, x, c, k, b => if k == 0 then b else copies n x c (k - 1) (bpush b c)
def lowers : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if 97 ≤ rd x i && rd x i ≤ 122 then lowers n x (i + 1) else i
-- 1 if `[:`, small letters and `:]` stand at i
def strange (x : List UInt8) (i : UInt64) : UInt64 :=
  if rd x i != 91 || rd x (i + 1) != 58 then 0 else
  let j : UInt64 := lowers (len' x) x (i + 2)
  if rd x j == 58 && rd x (j + 1) == 93 then 1 else 0
-- append the characters of the SET at i; 999 last if it is wrong. r: 0 no [c*n], 1 all, 2 no [c*]; [c*] stays as 1000 + c
def expand : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, r, b => b
  | n + 1, x, i, r, b =>
    if rd x i == 0 then b else
    let k : UInt64 := classAt x i
    if k != 0 then expand n x (if k == 12 then i + 10 else i + 9) r (classAll 256 k 0 b) else
    if strange x i == 1 then bpush b 999 else
    let t := bracket x i
    if t.k == 1 then expand n x t.to r (bpush b t.c) else
    if t.k == 2 then
      if r == 0 || 65536 < t.n || t.n == 0 && r != 1 then bpush b 999 else
      if t.n == 0 then expand n x t.to 2 (bpush b (1000 + t.c)) else expand n x t.to r (copies 65536 x t.c t.n b)
    else
    let p := one x i
    if rd x p.to == 45 && rd x (p.to + 1) != 0 then
      let q := one x (p.to + 1)
      if q.c < p.c then bpush b 999 else expand n x q.to r (range 256 p.c q.c b)
    else expand n x p.to r (bpush b p.c)
-- append the numbers of b from j on; in place of 1000 + c, k times c
def fill : Nat → List UInt8 → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, x, j, b, k, o => o
  | n + 1, x, j, b, k, o =>
    if j < bsize b then
      let w : UInt64 := bget b j
      if 1000 ≤ w then fill n x (j + 1) b k (copies 65536 x (w - 1000) k o) else fill n x (j + 1) b k (bpush o w)
    else o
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
def second (x : List UInt8) (two q r : UInt64) (b : Buf) : Buf := if two == 1 then expand (len' x) x q r b else b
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
  let a1 := expand (len' x) x p 0 bnew
  let b := second x two q (2 - t) bnew
  if wrong1 a1 == 1 || wrong1 b == 1 || 65536 < bsize a1 || 65536 < bsize b then put [] 1 else
  let a := turned x (flag x 99 + flag x 67) a1 bnew
  let f := fill 65536 x 0 b (if bsize b - 1 < bsize a then bsize a - (bsize b - 1) else 0) bnew
  if t == 1 && bsize f == 0 then put [] 1 else
  go (len' x) x d t (if s == 0 then 0 else 2 - two) a f e (len x) 256 (put [] 0)

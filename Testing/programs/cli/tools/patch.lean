-- patch -o - [-lnsuR] FILE <PATCH: FILE as the patch wants it, to stdout. A patch is what diff writes, in the normal or the unified form (-n, -u: only this one); lines before its first piece are passed over. A piece must fit exactly at its place (-l: a run of blanks fits any run of blanks), else status 1 and no output; status 2 for a patch that is none. -R: the patch is read the other way round, from the new file to the old.
-- lib: Text Args Opts Print Same Alike Files
-- stdin: yes
-- args: count
-- files: 1
-- names: yes
-- status: last
-- behind the signs of s (packed, the first one lowest), if the bytes i .. e - 1 begin with them, else 0
def begins : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, s => i
  | n + 1, x, i, e, s => if s == 0 then i else if i < e && rd x i == s &&& 255 then begins n x (i + 1) e (s >>> 8) else 0
def digitsEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && 48 ≤ rd x i && rd x i ≤ 57 then digitsEnd n x (i + 1) e else i
-- the number i .. e - 1; from 2^40 on it counts as 2^40
def value : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a =>
    if i < e then
      let b : UInt64 := a * 10 + (rd x i - 48)
      value n x (i + 1) e (if b < 1099511627776 then b else 1099511627776)
    else a
-- `7` or `7,9` at i: n numbers (0: there is none), j is behind them
structure Span where
  n : UInt64
  a : UInt64
  b : UInt64
  j : UInt64
def noSpan (i : UInt64) : Span := { n := 0, a := 0, b := 0, j := i }
def span (x : List UInt8) (i e : UInt64) : Span :=
  let j : UInt64 := digitsEnd (len' x) x i e
  if j == i then noSpan i else
  let a : UInt64 := value (len' x) x i j 0
  if j < e && rd x j == 44 then
    let k : UInt64 := digitsEnd (len' x) x (j + 1) e
    if k == j + 1 then noSpan i else { n := 2, a := a, b := value (len' x) x (j + 1) k 0, j := k }
  else { n := 1, a := a, b := 0, j := j }
-- the first line of a piece: a lines of FILE stand before it, g lines go or stay, c lines come or stay, s = 1 if there is a line --- between
structure Head where
  ok : UInt64
  a : UInt64
  g : UInt64
  c : UInt64
  s : UInt64
def noHead (i : UInt64) : Head := { ok := 0, a := 0, g := 0, c := 0, s := i }
-- rv = 1: the two sides change places
def unifiedHead (x : List UInt8) (i e rv : UInt64) : Head :=
  let i : UInt64 := begins 8 x i e 0x2d204040
  if i == 0 then noHead 0 else
  let p := span x i e
  if p.n == 0 then noHead 0 else
  let i : UInt64 := begins 8 x p.j e 0x2b20
  if i == 0 then noHead 0 else
  let q := span x i e
  if q.n == 0 || begins 8 x q.j e 0x404020 == 0 || rd x (e - 1) != 10 then noHead 0 else
  let pn : UInt64 := if p.n == 1 then 1 else p.b
  let qn : UInt64 := if q.n == 1 then 1 else q.b
  let a : UInt64 := if rv == 1 then q.a else p.a
  let g : UInt64 := if rv == 1 then qn else pn
  let c : UInt64 := if rv == 1 then pn else qn
  if g == 0 then { ok := 1, a := a, g := 0, c := c, s := 0 } else
  if a == 0 then noHead 0 else { ok := 1, a := a - 1, g := g, c := c, s := 0 }
def normalHead (x : List UInt8) (i e rv : UInt64) : Head :=
  let p := span x i e
  if p.n == 0 || !(p.j < e) then noHead 0 else
  let k : UInt64 := rd x p.j
  let q := span x (p.j + 1) e
  if q.n == 0 || !(q.j < e) || rd x q.j != 10 then noHead 0 else
  let a : UInt64 := p.a
  let b : UInt64 := if p.n == 1 then a else p.b
  let c : UInt64 := q.a
  let d : UInt64 := if q.n == 1 then c else q.b
  if k == 97 then (if p.n == 2 || d < c then noHead 0 else if rv == 0 then { ok := 1, a := a, g := 0, c := d - c + 1, s := 0 } else
    if c == 0 then noHead 0 else { ok := 1, a := c - 1, g := d - c + 1, c := 0, s := 0 }) else
  if a == 0 || b < a then noHead 0 else
  if k == 100 then (if q.n == 2 then noHead 0 else if rv == 0 then { ok := 1, a := a - 1, g := b - a + 1, c := 0, s := 0 } else { ok := 1, a := c, g := 0, c := b - a + 1, s := 0 }) else
  if k != 99 || d < c then noHead 0 else if rv == 0 then { ok := 1, a := a - 1, g := b - a + 1, c := d - c + 1, s := 1 } else
  if c == 0 then noHead 0 else { ok := 1, a := c - 1, g := d - c + 1, c := b - a + 1, s := 1 }
-- k = 1: unified
def head (x : List UInt8) (k i e rv : UInt64) : Head := if k == 1 then unifiedHead x i e rv else normalHead x i e rv
-- a line of the patch from i on: its text ends at z, the next line begins at j. A line \ behind it takes its newline away
structure Row where
  z : UInt64
  j : UInt64
def row (x : List UInt8) (i e : UInt64) : Row :=
  let q : UInt64 := nextLine (lineEnd (len' x) x i e) e
  if q < e && rd x q == 92 then { z := q - 1, j := nextLine (lineEnd (len' x) x q e) e } else { z := q, j := q }
-- what the line is for: 32 it stays, 45 it goes, 43 it comes; r is behind the sign, 0 if there is none
structure Sign where
  t : UInt64
  r : UInt64
def flipped (t rv : UInt64) : UInt64 := if rv == 1 && t == 43 then 45 else if rv == 1 && t == 45 then 43 else t
def sign (x : List UInt8) (k i e rv : UInt64) : Sign :=
  if k == 1 then (if i < e then { t := flipped (rd x i) rv, r := i + 1 } else { t := 0, r := 0 }) else
  let g : UInt64 := begins 8 x i e 0x203c
  if g != 0 then { t := flipped 45 rv, r := g } else { t := flipped 43 rv, r := begins 8 x i e 0x203e }
-- behind the next k lines, 0 if there are not so many
def pass : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, k => i
  | n + 1, x, i, e, k => if k == 0 then i else if i < e then pass n x (nextLine (lineEnd (len' x) x i e) e) e (k - 1) else 0
-- 1 if o has a last line without a newline: nothing may come behind it
def isOpen (x : List UInt8) (o : List UInt8) : UInt64 := if len o == 0 then 0 else if rd o (len o - 1) == 10 then 0 else 1
-- i: how many lines of FILE are behind us, f is the place there and d its end; p the place in the patch and e its end; g, c, s: what the piece still has to bring, as in Head
def run : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, d, e, k, l, rv, f, p, i, g, c, s, o => o
  | n + 1, x, d, e, k, l, rv, f, p, i, g, c, s, o =>
    let q : UInt64 := isOpen x o
    if p == e then (if g != 0 || c != 0 then put [] 2 else if q == 1 && f != d then put [] 1 else put (copy (len' x) x f d o) 0) else
    let w := row x p e
    let z := w.z
    let j := w.j
    if g == 0 && c == 0 then
      let h := head x k p z rv
      if h.ok == 0 then put [] 2 else
      let a := h.a
      let u : UInt64 := if a < i then 0 else pass (len' x) x f d (a - i)
      if u == 0 || q == 1 && f != u then put [] 1 else run n x d e k l rv u j a h.g h.c h.s (copy (len' x) x f u o)
    else if (if rv == 1 then c else g) == 0 && s == 1 then (if begins 8 x p z 0x0a2d2d2d == 0 then put [] 2 else run n x d e k l rv f j i g c 0 o) else
    let y := sign x k p z rv
    let t := y.t
    let r := y.r
    if r == 0 || r == z then put [] 2 else
    if t == 43 then (if c == 0 || k != 1 && rv == 0 && g != 0 then put [] 2 else if q == 1 then put [] 1 else run n x d e k l rv f j i g (c - 1) s (copy (len' x) x r z o)) else
    if t != 45 && t != 32 || g == 0 || t == 32 && c == 0 || k != 1 && rv == 1 && c != 0 then put [] 2 else
    let u : UInt64 := nextLine (lineEnd (len' x) x f d) d
    if f == d || (if l == 1 then alike 1099511627776 x f u r z else same (len' x) x f u r z) == 0 then put [] 1 else
    if t == 32 && q == 1 then put [] 1 else
    if t == 32 then run n x d e k l rv u j (i + 1) (g - 1) (c - 1) s (copy (len' x) x f u o) else run n x d e k l rv u j (i + 1) (g - 1) c s o
-- the first line that begins a piece, in the unified form (k = 1) or the normal one (k = 2). k = 0: there is none, or before it stands a line with @, < or > in front, which looks like a damaged piece
structure Start where
  k : UInt64
  p : UInt64
def start : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Start
  | 0, x, u, w, rv, p, e => { k := 0, p := p }
  | n + 1, x, u, w, rv, p, e =>
    if p == e then { k := 0, p := p } else
    let r := row x p e
    if u == 1 && (unifiedHead x p r.z rv).ok == 1 then { k := 1, p := p } else
    if w == 1 && (normalHead x p r.z rv).ok == 1 then { k := 2, p := p } else
    if p < r.z && (rd x p == 64 || rd x p == 60 || rd x p == 62) then { k := 0, p := p } else start n x u w rv r.j e
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := argsEnd x
  let y := optOf x 0x526c75736e 0x6f 111
  let r : UInt64 := y.ops
  if r == 0 || r == s then put [] 2 else
  if argEnd (len' x) x r + 1 != s || y.val == 0 then put [] 2 else
  if rd x y.val != 45 || rd x (y.val + 1) != 0 then put [] 2 else
  let u : UInt64 := if (optOf x 0x526c75736e 0x6f 117).val == 0 then 0 else 1
  let w : UInt64 := if (optOf x 0x526c75736e 0x6f 110).val == 0 then 0 else 1
  if u == 1 && w == 1 then put [] 2 else
  let rv : UInt64 := if (optOf x 0x526c75736e 0x6f 82).val == 0 then 0 else 1
  let lf : UInt64 := if (optOf x 0x526c75736e 0x6f 108).val == 0 then 0 else 1
  let d : UInt64 := s + 4 + size x s
  let e : UInt64 := len x
  if d == e then put (copy (len' x) x (s + 4) d []) 0 else
  if rd x (e - 1) != 10 then put [] 2 else
  let g := start (len' x) x (1 - w) (1 - u) rv d e
  let k := g.k
  if k == 0 then put [] 2 else run (len' x) x d e k lf rv (s + 4) g.p 0 0 0 0 []

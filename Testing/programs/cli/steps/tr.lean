-- tr as a step. The state: the last character that came out, if there was one.
structure Out where
  o : List UInt8
  p : UInt64
def goOn : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf → UInt64 → UInt64 → UInt64 → List UInt8 → Out
  | 0, x, d, t, s, a, b, i, e, p, o => { o := o, p := p }
  | n + 1, x, d, t, s, a, b, i, e, p, o =>
    if i < e then
      if d == 1 && has1 65536 x (rd x i) 0 a == 1 then goOn n x d t s a b (i + 1) e p o else
      let c : UInt64 := if t == 1 then change 65536 x (rd x i) 0 a b (rd x i) else rd x i
      if s != 0 && c == p && (if s == 1 then has1 65536 x c 0 b else has1 65536 x c 0 a) == 1 then goOn n x d t s a b (i + 1) e p o else goOn n x d t s a b (i + 1) e c (put o c)
    else { o := o, p := p }
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  let p : UInt64 := (optOf x 0x73644363 0 0).ops
  if p == 0 || p == e then close x 0 1 [] else
  let q : UInt64 := argEnd (len' x) x p + 1
  let two : UInt64 := if q == e then 0 else 1
  if two == 1 && argEnd (len' x) x q + 1 != e then close x 0 1 [] else
  let d : UInt64 := flag x 100
  let s : UInt64 := flag x 115
  if two == 0 && d == s || two == 1 && d == 1 && s == 0 then close x 0 1 [] else
  let t : UInt64 := if two == 1 && d == 0 then 1 else 0
  let a1 := expand (len' x) x p 0 bnew
  let b := second x two q (2 - t) bnew
  if wrong1 a1 == 1 || wrong1 b == 1 || 65536 < bsize a1 || 65536 < bsize b then close x 0 1 [] else
  let a := turned x (flag x 99 + flag x 67) a1 bnew
  let f := fill 65536 x 0 b (if bsize b - 1 < bsize a then bsize a - (bsize b - 1) else 0) bnew
  if t == 1 && bsize f == 0 then close x 0 1 [] else
  let i : UInt64 := pieceAt x e
  let r := goOn (len' x) x d t (if s == 0 then 0 else 2 - two) a f i (len x) (if i == e + 5 then 256 else rd x (e + 5)) []
  let c : UInt64 := r.p
  if c == 256 then close x 0 0 r.o else close x 1 0 (put r.o c)

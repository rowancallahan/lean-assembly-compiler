def mx (h v : UInt64) : UInt64 := (h * 1099511628211 + v) &&& 4294967295

def sd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i =>
    let c := rd x i;
    if len x < i + 1 then i else if c < 48 then sd n x (i + 1) else if 57 < c then sd n x (i + 1) else i

def pn : Nat → List UInt8 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, x, i, v => (v, i)
  | n + 1, x, i, v =>
    let c := rd x i;
    if c < 48 then (v, i) else if 57 < c then (v, i) else pn n x (i + 1) (v * 10 + c - 48)

def nd (x : List UInt8) (i : UInt64) : UInt64 × UInt64 := pn 25 x (sd 1048576 x i) 0

def sc : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, c => i
  | n + 1, x, i, c => if len x < i + 1 then i else if rd x i == c then i else sc n x (i + 1) c

def fk : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, a, b, c => i
  | n + 1, x, i, a, b, c =>
    if len x < i + 1 then i
    else if rd x i == 34 then (if rd x (i + 1) == a then (if rd x (i + 2) == b then (if rd x (i + 3) == c then i else fk n x (i + 1) a b c) else fk n x (i + 1) a b c) else fk n x (i + 1) a b c)
    else fk n x (i + 1) a b c

def ec (c : UInt64) : UInt64 :=
  if c == 110 then 10 else if c == 116 then 9 else if c == 114 then 13 else if c == 98 then 8 else if c == 102 then 12
  else if c == 117 then 18446744073709551615 else c

def hs : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, h => h
  | n + 1, x, i, h =>
    let c := rd x i;
    if c == 34 then h else if c == 92 then hs n x (i + 2) (mx h (ec (rd x (i + 1)))) else hs n x (i + 1) (mx h c)

def hl : Nat → List UInt8 → UInt64 → Buf → UInt64 → UInt64
  | 0, x, i, t, h => h
  | n + 1, x, i, t, h =>
    let c := rd x i;
    if c == 93 then h else if c == 44 then hl n x (i + 1) t h
    else (let (u, j) := pn 25 x i 0; hl n x j t (mx h (bget t u)))

def gn (x : List UInt8) (s : UInt64) (a : Buf) : Buf :=
  let (k, j) := nd x s;
  if rd x (j + 2) == 115 then
    (let (p, j2) := nd x j; (let y := mx (mx 1 (bget a p)) (hs 1048576 x (j2 + 8) 5381); bpush a y))
  else (let (v, j2) := nd x j; let (p, j3) := nd x j2; (let y := mx (mx 2 (bget a p)) v; bpush a y))

def gl (x : List UInt8) (s : UInt64) (a : Buf) (b : Buf) : Buf :=
  let (k, j) := nd x s;
  let t := rd x (j + 2);
  let (u, j2) := nd x j;
  if t == 115 then (let y := mx 3 (bget b u); bpush b y)
  else if t == 112 then (let y := mx 11 (bget a u); bpush b y)
  else (let (v, j3) := nd x j2; (let y := mx (mx (if t == 109 then 5 else 7) (bget b u)) (bget b v); bpush b y))

def ge (x : List UInt8) (s : UInt64) (a : Buf) (b : Buf) (c : Buf) : Buf :=
  let t := rd x (s + 2);
  if t == 97 then (let (p, j) := nd x s; let (f, j2) := nd x j; (let y := mx (mx 23 (bget c f)) (bget c p); bpush c y))
  else if t == 98 then (let (p, j) := nd x s; (let y := mx 13 p; bpush c y))
  else if t == 99 then (let (p, j) := nd x s; (let y := hl 1048576 x (j + 7) b (mx 19 (bget a p)); bpush c y))
  else if t == 102 then (let (p, j) := nd x s; let (q, j2) := nd x j; let (r, j3) := nd x j2; (let y := mx (mx 31 (bget c r)) (bget c p); bpush c y))
  else (
    let (k, j) := nd x s;
    let u := rd x (j + 2);
    let w := rd x (j + 3);
    if u == 115 then (if w == 111 then (let (p, j2) := nd x j; (let y := mx 17 (bget b p); bpush c y)) else (let y := mx 43 (hs 1048576 x (j + 11) 5381); bpush c y))
    else if u == 110 then (let y := mx 41 (hs 1048576 x (j + 11) 5381); bpush c y)
    else if u == 112 then (let (p, j2) := nd x j; let (q, j3) := nd x j2; let (r, j4) := nd x j3; (let y := mx (mx (mx 47 (bget a r)) p) (bget c q); bpush c y))
    else if w == 97 then (let (p, j2) := nd x j; let (q, j3) := nd x j2; let (r, j4) := nd x j3; (let y := mx (mx 29 (bget c r)) (bget c p); bpush c y))
    else (let (p, j2) := nd x j; let (q, j3) := nd x j2; let (r, j4) := nd x j3; let (v, j5) := nd x j4; (let y := mx (mx (mx 37 (bget c r)) (bget c v)) (bget c p); bpush c y)))

def pw (x : List UInt8) (o : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put o v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)

def gd (x : List UInt8) (s : UInt64) (g : UInt64) (a : Buf) (c : Buf) (o : List UInt8) : List UInt8 :=
  let p := fk 1048576 x s 108 101 118;
  let h := hl 1048576 x (p + 15) a 3;
  let p2 := fk 1048576 x p 110 97 109;
  let (q, j) := nd x p2;
  let p3 := fk 1048576 x j 116 121 112;
  let (r, j2) := nd x p3;
  let p4 := fk 1048576 x j2 118 97 108;
  let (w, j3) := nd x p4;
  let v := (if g == 1 then 0 else if g == 5 then 0 else bget c w);
  pw x (pw x (pw x (pw x (put o g) (bget a q)) h) (bget c r)) v

def ki (x : List UInt8) (s : UInt64) (t : UInt64) : UInt64 :=
  if t == 105 then (let (k, j) := nd x s; k) else (let p := fk 1048576 x s 105 101 34; let (k, j) := nd x p; k)

def r4 (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24)

def p4 (x : List UInt8) (o : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put o v) (v >>> 8)) (v >>> 16)) (v >>> 24)

def ld : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, k, a => a
  | n + 1, x, i, k, a => if k < i + 1 then a else ld n x (i + 4) k (bpush a (r4 x i))

def dp : Nat → List UInt8 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, i, a, o => o
  | n + 1, x, i, a, o => if bsize a < i + 1 then o else dp n x (i + 1) a (p4 x o (bget a i))

def fin (x : List UInt8) (a : Buf) (b : Buf) (c : Buf) (o : List UInt8) : List UInt8 :=
  p4 x (p4 x (p4 x (dp 1048576 x 0 c (dp 1048576 x 0 b (dp 1048576 x 0 a o))) (bsize a)) (bsize b)) (bsize c)

def lp : Nat → List UInt8 → UInt64 → Buf → Buf → Buf → List UInt8 → List UInt8
  | 0, x, s, a, b, c, o => o
  | n + 1, x, s, a, b, c, o =>
    if len x < s + 1 then fin x a b c o else (
      let e := sc 1048576 x s 10 + 1;
      let t := rd x (s + 2);
      let w := rd x (s + 3);
      let z := rd x (s + 4);
      if t == 105 then (
        if w == 110 then (if z == 34 then (if ki x s t == bsize a then lp n x e (gn x s a) b c o else put (pw x o (ki x s t)) 254) else lp n x e a b c (put o 6))
        else if w == 108 then (if ki x s t == bsize b then lp n x e a (gl x s a b) c o else put (pw x o (ki x s t)) 253)
        else (if ki x s t == bsize c then lp n x e a b (ge x s a b c) o else put (pw x o (ki x s t)) 252))
      else if t == 97 then (
        if w == 120 then lp n x e a b c (gd x s 1 a c o)
        else (if ki x s t == bsize c then lp n x e a b (ge x s a b c) o else put (pw x o (ki x s t)) 252))
      else if t == 98 then (if ki x s t == bsize c then lp n x e a b (ge x s a b c) o else put (pw x o (ki x s t)) 252)
      else if t == 99 then (if ki x s t == bsize c then lp n x e a b (ge x s a b c) o else put (pw x o (ki x s t)) 252)
      else if t == 102 then (if ki x s t == bsize c then lp n x e a b (ge x s a b c) o else put (pw x o (ki x s t)) 252)
      else if t == 100 then lp n x e a b c (gd x s 2 a c o)
      else if t == 116 then lp n x e a b c (gd x s 3 a c o)
      else if t == 111 then lp n x e a b c (gd x s 4 a c o)
      else if t == 113 then lp n x e a b c (gd x s 5 a c o)
      else if t == 109 then lp n x e a b c o
      else put o 255)

def m (x : List UInt8) : List UInt8 :=
  let i := 12 + 4 * r4 x 0;
  let j := i + 4 * r4 x 4;
  let k := j + 4 * r4 x 8;
  let a := ld (len' x) x 12 i bnew;
  let b := ld (len' x) x i j bnew;
  let c := ld (len' x) x j k bnew;
  lp (len' x) x k a b c []

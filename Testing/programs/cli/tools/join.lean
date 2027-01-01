-- join [-t C] [-a N | -v N] .. [-1 F] [-2 F] [-o LIST] [-e TEXT] FILE1 FILE2: each line of FILE1 with each line of FILE2
-- that has the same join field. -a 1, -a 2: also the lines of that file without a partner; -v: only those. The output is in
-- the order of the keys (right if each file is sorted by its join field).
-- lib: Text Args AllOpts Files Same Order Num
-- stdin: no
-- args: count
-- files: 2
-- status: first
-- all options take a value: the letters t a v e o 1 2. b: for every option its letter and where its value is
def readOpts : Nat → List UInt8 → UInt64 → UInt64 → Buf → Given
  | 0, x, p, e, b => { b := b, ops := 0 }
  | n + 1, x, p, e, b =>
    if p < e && rd x p == 45 && rd x (p + 1) != 0 then
      let c : UInt64 := rd x (p + 1)
      if c == 45 && rd x (p + 2) == 0 then { b := b, ops := p + 3 } else
      if c == 116 || c == 97 || c == 118 || c == 101 || c == 111 || c == 49 || c == 50 then
        let v : UInt64 := if rd x (p + 2) == 0 then p + 3 else p + 2
        if v < e then readOpts n x (argEnd (len' x) x v + 1) e (bpush (bpush b c) v) else { b := b, ops := 0 }
      else { b := b, ops := 0 }
    else { b := b, ops := p }
-- where the value of the last option c is (r: none so far)
def placeOf : Nat → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, c, k, r, a => r
  | n + 1, c, k, r, a => if k < bsize a then placeOf n c (k + 2) (if bget a k == c then bget a (k + 1) else r) a else r
-- -a and -v: bit 0, 1: file 1, 2 was named; bit 2: there is a -a; bit 3: a -v; 16: a value that is not 1 or 2
def scan : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, s, a => s
  | n + 1, x, k, s, a =>
    if k < bsize a then
      let c : UInt64 := bget a k
      if c == 97 || c == 118 then
        let v : UInt64 := bget a (k + 1)
        let d : UInt64 := rd x v
        let f : UInt64 := if rd x (v + 1) != 0 then 16 else if d == 49 then 1 else if d == 50 then 2 else 16
        scan n x (k + 2) (s ||| f ||| (if c == 97 then 4 else 8)) a
      else scan n x (k + 2) s a
    else s
def blank (c : UInt64) : UInt64 := if c == 32 || c == 9 then 1 else 0
-- where the digits from i on end, and their number (2 ^ 40 for all above)
def digitsEnd : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if 48 ≤ rd x i && rd x i ≤ 57 then digitsEnd n x (i + 1) else i
def digitsFrom : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, v => v
  | n + 1, x, i, v =>
    if 48 ≤ rd x i && rd x i ≤ 57 then digitsFrom n x (i + 1) (if 1099511627776 < v * 10 + (rd x i - 48) then 1099511627776 else v * 10 + (rd x i - 48)) else v
-- the items of one LIST of -o from p on, appended to g as file and field (`0`: file 0); ops is 1 if the list is right
def items : Nat → List UInt8 → UInt64 → Buf → Given
  | 0, x, p, g => { b := g, ops := 0 }
  | n + 1, x, p, g =>
    let c : UInt64 := rd x p
    let d : UInt64 := if c == 49 || c == 50 then p + 2 else p + 1
    let q : UInt64 := if c == 48 then p + 1 else digitsEnd (len' x) x d
    let v : UInt64 := if c == 48 then 0 else digitsFrom (len' x) x d 0
    let ok : UInt64 := if c == 48 then 1 else if (c == 49 || c == 50) && rd x (p + 1) == 46 && d < q && v != 0 then 1 else 0
    if ok == 0 then { b := g, ops := 0 } else
    let h := bpush (bpush g (if c == 48 then 0 else c - 48)) v
    if rd x q == 0 then { b := h, ops := 1 }
    else if rd x q == 44 || blank (rd x q) == 1 then items n x (q + 1) h
    else { b := h, ops := 0 }
-- all -o
def lists : Nat → List UInt8 → UInt64 → Buf → Buf → Given
  | 0, x, k, a, g => { b := g, ops := 0 }
  | n + 1, x, k, a, g =>
    if k < bsize a then
      (if bget a k == 111 then
        let r := items (len' x) x (bget a (k + 1)) g
        if r.ops == 0 then r else lists n x (k + 2) a r.b
      else lists n x (k + 2) a g)
    else { b := g, ops := 1 }
-- g: 0 the separator (256: blanks), 1 and 2 the join field of file 1 and 2, 3 where -e TEXT is (0: none), 4 and 5: 1 to
-- write the lines of file 1, 2 without a partner, 6: 1 to write the pairs, from 7 on the items of -o
def isSep (c b : UInt64) : UInt64 := if b == c || c == 256 && (b == 32 || b == 9) then 1 else 0
-- where the first field starts and ends, in the line i .. j - 1
def fieldStart : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, j => i
  | n + 1, x, c, i, j => if c == 256 && i < j && isSep c (rd x i) == 1 then fieldStart n x c (i + 1) j else i
def fieldEnd : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, j => i
  | n + 1, x, c, i, j => if i < j && isSep c (rd x i) == 0 then fieldEnd n x c (i + 1) j else i
-- where the field behind the one that ends at q starts
def following (x : List UInt8) (c q j : UInt64) : UInt64 := if c == 256 then fieldStart (len' x) x c q j else q + 1
-- where the m-th field from the one at i starts; j if there is none
def nth : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, j, m => j
  | n + 1, x, c, i, j, m =>
    if m < 2 then i else
    let q : UInt64 := fieldEnd (len' x) x c i j
    if q < j then nth n x c (following x c q j) j (m - 1) else j
def fieldAt (x : List UInt8) (c i j m : UInt64) : UInt64 := nth (len' x) x c (fieldStart (len' x) x c i j) j m
-- the fields from the one at i on (its number is m), each behind the byte s; without the field f
def others : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, s, i, j, m, f, o => o
  | n + 1, x, c, s, i, j, m, f, o =>
    let q : UInt64 := fieldEnd (len' x) x c i j
    let o1 := if m == f then o else copy (len' x) x i q (put o s)
    if q < j then
      others n x c s (following x c q j) j (m + 1) f o1
    else o1
def rest (x : List UInt8) (c s i j f : UInt64) (o : List UInt8) : List UInt8 :=
  let p : UInt64 := fieldStart (len' x) x c i j
  if p < j then others (len' x) x c s p j 1 f o else o
def outSep (g : Buf) : UInt64 := if bget g 0 == 256 then 32 else bget g 0
-- one field of -o, from p to q; if it is empty, TEXT
def shown (x : List UInt8) (p q t : UInt64) (o : List UInt8) : List UInt8 :=
  if p < q then copy (len' x) x p q o else if t == 0 then o else copy (len' x) x t (argEnd (len' x) x t) o
-- the items of -o from the h-th number on; i .. j - 1 is the line of file 1, k .. l - 1 of file 2, p .. q - 1 the key
def listed : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, h, i, j, k, l, p, q, g, o => o
  | n + 1, x, h, i, j, k, l, p, q, g, o =>
    if h < bsize g then
      let w : UInt64 := bget g h
      let m : UInt64 := bget g (h + 1)
      let c : UInt64 := bget g 0
      let a : UInt64 := if w == 0 then p else if w == 1 then fieldAt x c i j m else fieldAt x c k l m
      let b : UInt64 := if w == 0 then q else if w == 1 then fieldEnd (len' x) x c a j else fieldEnd (len' x) x c a l
      let o1 := if h == 7 then o else put o (outSep g)
      listed n x (h + 2) i j k l p q g (shown x a b (bget g 3) o1)
    else o
-- one output line
def row (x : List UInt8) (i j k l p q : UInt64) (g : Buf) (o : List UInt8) : List UInt8 :=
  if bsize g == 7 then
    let s : UInt64 := outSep g
    let c : UInt64 := bget g 0
    put (rest x c s k l (bget g 2) (rest x c s i j (bget g 1) (copy (len' x) x p q o))) 10
  else put (listed (len' x) x 7 i j k l p q g o) 10
-- the lines k .. f - 1 whose join field is p .. q - 1, each with the line i .. j - 1
def pairs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, i, j, p, q, k, f, g, o => o
  | n + 1, x, i, j, p, q, k, f, g, o =>
    if !(k < f) then o else
    let l : UInt64 := lineEnd (len' x) x k f
    let c : UInt64 := bget g 0
    let r : UInt64 := fieldAt x c k l (bget g 2)
    let s : UInt64 := fieldEnd (len' x) x c r l
    pairs n x i j p q (nextLine l f) f g (if same (len' x) x p q r s == 1 then row x i j k l p q g o else o)
-- is there a line in k .. f - 1 whose m-th field is p .. q - 1
def found : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, m, p, q, k, f => 0
  | n + 1, x, c, m, p, q, k, f =>
    if !(k < f) then 0 else
    let l : UInt64 := lineEnd (len' x) x k f
    let r : UInt64 := fieldAt x c k l m
    if same (len' x) x p q r (fieldEnd (len' x) x c r l) == 1 then 1 else found n x c m p q (nextLine l f) f
-- where the next line from i on starts whose m-th field is the w-th of no line in k .. f - 1; e if there is none
def lone : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, c, i, e, m, k, f, w => i
  | n + 1, x, c, i, e, m, k, f, w =>
    if !(i < e) then i else
    let j : UInt64 := lineEnd (len' x) x i e
    let p : UInt64 := fieldAt x c i j m
    if found (len' x) x c w p (fieldEnd (len' x) x c p j) k f == 0 then i else lone n x c (nextLine j e) e m k f w
def after (x : List UInt8) (i e : UInt64) : UInt64 := nextLine (lineEnd (len' x) x i e) e
-- is the key of the line at k (file 2) before that of the line at i (file 1)
def sooner (x : List UInt8) (i e k f : UInt64) (g : Buf) : UInt64 :=
  let c : UInt64 := bget g 0
  let j : UInt64 := lineEnd (len' x) x i e
  let p : UInt64 := fieldAt x c i j (bget g 1)
  let l : UInt64 := lineEnd (len' x) x k f
  let r : UInt64 := fieldAt x c k l (bget g 2)
  if order (len' x) x r (fieldEnd (len' x) x c r l) p (fieldEnd (len' x) x c p j) == 0 then 1 else 0
-- file 1 is a .. e - 1, what is left of it from i on; file 2 is b .. f - 1, left from k on
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, a, i, e, b, k, f, g, o => o
  | n + 1, x, a, i, e, b, k, f, g, o =>
    let c : UInt64 := bget g 0
    let h : UInt64 := if bget g 5 == 1 then lone (len' x) x c k f (bget g 2) a e (bget g 1) else f
    if h < f && (!(i < e) || sooner x i e h f g == 1) then
      let l : UInt64 := lineEnd (len' x) x h f
      let r : UInt64 := fieldAt x c h l (bget g 2)
      go n x a i e b (after x h f) f g (row x h h h l r (fieldEnd (len' x) x c r l) g o)
    else if i < e then
      let j : UInt64 := lineEnd (len' x) x i e
      let p : UInt64 := fieldAt x c i j (bget g 1)
      let q : UInt64 := fieldEnd (len' x) x c p j
      let o1 := if bget g 6 == 1 then pairs (len' x) x i j p q b f g o else o
      go n x a (nextLine j e) e b h f g (if bget g 4 == 1 && found (len' x) x c (bget g 2) p q b f == 0 then row x i j j j p q g o1 else o1)
    else o
-- -1, -2: the number, 1 without the option
def fieldNumber (x : List UInt8) (p : UInt64) : UInt64 := if p == 0 then 1 else num x p
def m (x : List UInt8) : List UInt8 :=
  let b : UInt64 := argsEnd x
  let y := readOpts (len' x) x 1 b bnew
  if y.ops != b then put [] 1 else
  let a := y.b
  let t : UInt64 := placeOf (len' x) 116 0 0 a
  let c : UInt64 := if t == 0 then 256 else if rd x t == 0 || rd x (t + 1) != 0 then 0 else rd x t
  let s : UInt64 := scan (len' x) x 0 0 a
  let one : UInt64 := fieldNumber x (placeOf (len' x) 49 0 0 a)
  let two : UInt64 := fieldNumber x (placeOf (len' x) 50 0 0 a)
  if c == 0 || s &&& 16 != 0 || s &&& 12 == 12 || one == 0 || 1099511627776 < one || two == 0 || 1099511627776 < two then put [] 1 else
  let g := bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew c) one) two) (placeOf (len' x) 101 0 0 a)) (s &&& 1)) ((s >>> 1) &&& 1)) (if s &&& 8 == 0 then 1 else 0)
  let z := lists (len' x) x 0 a g
  if z.ops == 0 then put [] 1 else
  let e : UInt64 := b + 4 + size x b
  go (len' x) x (b + 4) (b + 4) e (e + 4) (e + 4) (e + 4 + size x e) z.b (put [] 0)

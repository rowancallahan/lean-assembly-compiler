-- tsort [-w] < FILE: the words of the input are pairs `A B`: A comes before B. The words, each once, in an order that respects all pairs.
-- If there is none, a cycle is reported to stderr and broken, and so on until every word is written; status 1, with -w the number of cycles (at most 124).
-- Status 1 and no output for an odd number of words.
-- lib: Text Args Opts Same
-- stdin: yes
-- args: count
-- status: both
def blank (b : UInt64) : UInt64 := if b == 32 || b == 9 || b == 10 then 1 else 0
-- behind the blanks, and behind the word, at i
def pastBlanks : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && blank (rd x i) == 1 then pastBlanks n x (i + 1) e else i
def pastWord : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => i
  | n + 1, x, i, e => if i < e && blank (rd x i) == 0 then pastWord n x (i + 1) e else i
-- The buffer: where the c words start; for each word the number of the first one like it; for each word 1 if it is in the order already; the order, as numbers of words
def words1 : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, b => b
  | n + 1, x, i, e, b =>
    let j : UInt64 := pastBlanks (len' x) x i e
    if j < e then words1 n x (pastWord (len' x) x j e) e (bpush b j) else b
def firstLike : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, i, j, k, e, b => k
  | n + 1, x, i, j, k, e, b => if same (len' x) x i j (bget b k) (pastWord (len' x) x (bget b k) e) == 1 then k else firstLike n x i j (k + 1) e b
def firsts : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, k, c, e, b => b
  | n + 1, x, k, c, e, b => if k < c then firsts n x (k + 1) c e (bpush b (firstLike (len' x) x (bget b k) (pastWord (len' x) x (bget b k) e) 0 e b)) else b
def zeros1 : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, k, b => b
  | n + 1, x, k, b => if k == 0 then b else zeros1 n x (k - 1) (bpush b 0)
-- 1 if all that must come before word k is in the order; from pair j on
def ready : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, j, c, b => 1
  | n + 1, x, k, j, c, b =>
    if !(j < c) then 1 else
    if bget b (c + j + 1) == k && bget b (c + j) != k && bget b (c + c + bget b (c + j)) == 0 then 0 else ready n x k (j + 2) c b
-- all words from k on that are ready go to the order
def pass : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, k, c, b => b
  | n + 1, x, k, c, b =>
    if !(k < c) then b else
    if bget b (c + k) == k && bget b (c + c + k) == 0 && ready (len' x) x k 0 c b == 1 then pass n x (k + 1) c (bpush (bset b (c + c + k) 1) k) else pass n x (k + 1) c b
def passes : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, c, b => b
  | n + 1, x, c, b =>
    let z : UInt64 := bsize b
    let b1 := pass (len' x) x 0 c b
    if bsize b1 == z then b1 else passes n x c b1
-- the first word from k on that is not in the order; c if all are
def left : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, c, b => c
  | n + 1, x, k, c, b => if !(k < c) then c else if bget b (c + k) == k && bget b (c + c + k) == 0 then k else left n x (k + 1) c b
-- a word that is not in the order and comes directly before k, from pair j on; c if there is none
def pred : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, j, c, b => c
  | n + 1, x, k, j, c, b =>
    if !(j < c) then c else
    if bget b (c + j + 1) == k && bget b (c + j) != k && bget b (c + c + bget b (c + j)) == 0 then bget b (c + j) else pred n x k (j + 2) c b
-- i steps back from k
def walk : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, i, c, b => k
  | n + 1, x, k, i, c, b => if i == 0 then k else walk n x (pred (len' x) x k 0 c b) (i - 1) c b
-- the words from k back to v go to r
def ring : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, x, k, v, c, b, r => r
  | n + 1, x, k, v, c, b, r =>
    let p : UInt64 := pred (len' x) x k 0 c b
    if p == v then bpush r k else ring n x p v c b (bpush r k)
-- the buffer with the order; the cycles, each followed by c; their number
structure Done where
  b : Buf
  r : Buf
  w : UInt64
-- as long as words are left: c steps back from one of them lead into a cycle; it is noted, and one of its words goes to the order
def rounds : Nat → List UInt8 → UInt64 → Buf → Buf → UInt64 → Done
  | 0, x, c, b, r, w => { b := b, r := r, w := w }
  | n + 1, x, c, b, r, w =>
    let b1 := passes (len' x) x c b
    let k : UInt64 := left (len' x) x 0 c b1
    if k == c then { b := b1, r := r, w := w } else
    let v : UInt64 := walk (len' x) x k c c b1
    let r1 := bpush (ring (len' x) x v v c b1 r) c
    rounds n x c (bpush (bset b1 (c + c + v) 1) v) r1 (w + 1)
def print : Nat → List UInt8 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, k, e, b, o => o
  | n + 1, x, k, e, b, o =>
    if !(k < bsize b) then o else
    let i : UInt64 := bget b (bget b k)
    print n x (k + 1) e b (put (copy (len' x) x i (pastWord (len' x) x i e) o) 10)
-- the cycles from place k of r on, a line for each
def tell : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf → List UInt8 → List UInt8
  | 0, x, k, c, e, b, r, o => o
  | n + 1, x, k, c, e, b, r, o =>
    if !(k < bsize r) then o else
    let v : UInt64 := bget r k
    if v == c then tell n x (k + 1) c e b r (put o 10) else
    let i : UInt64 := bget b v
    let o1 := if k == 0 || bget r (k - 1) == c then puts o "tsort: cycle:" else o
    tell n x (k + 1) c e b r (copy (len' x) x i (pastWord (len' x) x i e) (put o1 32))
-- status 1 and nothing else written
def refuse (x : List UInt8) : List UInt8 := put (put [] 0) 1
def m (x : List UInt8) : List UInt8 :=
  let a : UInt64 := argsEnd x
  if (optOf x 0x77 0 0).ops != a then refuse x else
  let e : UInt64 := len x
  let b1 := words1 (len' x) x a e bnew
  let c : UInt64 := bsize b1
  if c % 2 == 1 then refuse x else
  let d := rounds (len' x) x c (zeros1 (len' x) x c (firsts (len' x) x 0 c e b1)) bnew 0
  let o := tell 9223372036854775807 x 0 c e d.b d.r (put (print (len' x) x (c + c + c) e d.b []) 0)
  put o (if d.w == 0 then 0 else if (optOf x 0x77 0 119).val == 0 then 1 else if d.w < 124 then d.w else 124)

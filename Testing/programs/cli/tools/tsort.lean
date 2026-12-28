-- tsort < FILE: the words of the input are pairs `A B`: A comes before B. The words, each once, in an order that respects all pairs. Status 1 and no output if there is none, or for an odd number of words.
-- lib: Text Same
-- stdin: yes
-- args: count
-- status: first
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
-- 1 if a word from k on is not in the order
def left : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, k, c, b => 0
  | n + 1, x, k, c, b => if !(k < c) then 0 else if bget b (c + k) == k && bget b (c + c + k) == 0 then 1 else left n x (k + 1) c b
def print : Nat → List UInt8 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, k, e, b, o => o
  | n + 1, x, k, e, b, o =>
    if !(k < bsize b) then o else
    let i : UInt64 := bget b (bget b k)
    print n x (k + 1) e b (put (copy (len' x) x i (pastWord (len' x) x i e) o) 10)
def m (x : List UInt8) : List UInt8 :=
  if rd x 0 != 0 then put [] 1 else
  let e : UInt64 := len x
  let b1 := words1 (len' x) x 1 e bnew
  let c : UInt64 := bsize b1
  if c % 2 == 1 then put [] 1 else
  let b2 := passes (len' x) x c (zeros1 (len' x) x c (firsts (len' x) x 0 c e b1))
  if left (len' x) x 0 c b2 == 1 then put [] 1 else print (len' x) x (c + c + c) e b2 (put [] 0)

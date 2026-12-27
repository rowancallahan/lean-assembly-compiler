/- Nano/Parser/NumLC: the code of the number rule (`NumLoc.numOkP`, Nano/Parser/NumLoc.lean).  Input: the serialized program
`ParSpec.serialize p`; output: the same Buf if every def passes, else the EMPTY Buf.  `k40` walks a def's body in order, one step at a
time.  Types: 0 num, 1 ar, 2 nat, 3 u, 4 um (`NumLoc.T`), 5 rejected.  The state: m = 0: the node at c is next, the surroundings ask
for v; m = 1: the last node had the type v, the top task says what to do with it.  Tasks (`t`, `tt` records of 3 words: kind, a, b):
  0 FIT a          the type asked for is a
  1 OP1 a          after the left operand (2, 3, 4: the kind of the task that follows)
  2, 3, 4 OP2 p i  after the right operand (operator, comparison, shift; p: the left type, i: where the right one starts)
  6 IF1 a, 7 IF2 a, 8 IF3 p i     after the comparison, the then-branch, the else-branch
  9 LET s a        after the value of slot s
  10 SEQ k a       after a field or argument, k more to come
  11 CNT           after a loop's counter
`b`: the Nat slots, this def's from word `lo` on.  `w`: where the last shift or `let` stands. -/
import Nano.Parser.NumC
set_option linter.unusedVariables false
namespace C

-- slot s is among the words lo..j of b (1; 0 no, 2 out of fuel)
def k15 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, lo, j, s => 2
  | n + 1, b, lo, j, s => if j == lo then 0 else if bget b (j - 1) == s then 1 else k15 n b lo (j - 1) s

-- `fit`
def k2 (x t : UInt64) : UInt64 :=
  if x == 0 then t else if x == 2 then (if t == 0 then 2 else if t == 2 then 2 else 5)
  else if t == 2 then 5 else if t < 5 then 3 else 5

-- `join` (e: 1 if the right operand holds a shift or a let)
def k3 (e p q : UInt64) : UInt64 :=
  if p == 2 then (if q == 2 then 2 else if q == 0 then 2 else 5)
  else if q == 2 then (if p == 0 then 2 else 5)
  else if p < 2 then (if q < 2 then (if p == 0 then q else 1) else if e == 1 then 5 else 4)
  else if p == 3 then (if q == 3 then 3 else 4)
  else if e == 1 then 5 else 4

-- the next state: task (k, a, e) pushed, then the node at c, asked for v
def k4 (t : Buf) (tt k a e : UInt64) (b : Buf) (c v w : UInt64) : Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64))))) :=
  (u27 t tt k a e, (tt + 1, (b, (c, (0, (v, w))))))

-- the next state: the type v goes to the top task
def k5 (t : Buf) (tt : UInt64) (b : Buf) (c v w : UInt64) : Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64))))) :=
  (t, (tt, (b, (c, (1, (v, w))))))

-- the next state: n fields or arguments from c on, each asked for y; then the type 3 (rejected if a Nat is asked for: x)
def k6 (t : Buf) (tt : UInt64) (b : Buf) (c w n x y : UInt64) : Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64))))) :=
  if x == 2 then k5 t tt b c 5 w else k5 (u27 t tt 10 n y) (tt + 1) b c 3 w

-- a call's arguments: a loop's counter comes first
def k7 (x d t : Buf) (tt : UInt64) (b : Buf) (c v w : UInt64) : Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64))))) :=
  if bget d (bget x (c + 1)) == 1 then
    (if v == 2 then k5 t tt b c 5 w else if bget x (c + 2) == 0 then k5 t tt b c 5 w
     else k4 (u27 t tt 10 (bget x (c + 2) - 1) 3) (tt + 1) 11 0 0 b (c + 3) 2 w)
  else k6 t tt b (c + 3) w (bget x (c + 2)) v 3

-- the node at c, asked for v
def k8 (x d t : Buf) (tt : UInt64) (b : Buf) (lo c v w : UInt64) : Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64))))) :=
  let g := bget x c;
  if g == 1 then k5 t tt b (c + 2) (k2 v 0) w
  else if g == 2 then
    (let r := k15 16777216 b lo (bsize b) (bget x (c + 1));
     k5 t tt b (c + 3) (if r == 0 then k2 v 3 else if r == 1 then k2 v 2 else 5) w)
  else if g == 3 then
    (if u34 x c == 1 then k4 (u27 t tt 0 v 0) (tt + 1) 1 4 0 b (c + 2) 0 c
     else k4 (u27 t tt 0 v 0) (tt + 1) 1 2 0 b (c + 2) 0 w)
  else if g == 4 then k4 (u27 t tt 6 v 0) (tt + 1) 1 3 0 b (c + 2) 0 w
  else if g == 5 then (if v == 0 then k5 t tt b c 5 w else k4 t tt 9 (bget x (c + 1)) v b (c + 3) 0 c)
  else if g == 6 then k6 t tt b (c + 2) w (bget x (c + 1)) v v
  else if g == 8 then k7 x d t tt b c v w
  else if g == 9 then
    (if bget x (c + 1) == 1 then k5 t tt b (c + 2) (k2 v 2) w else k6 t tt b (c + 2) w (g33 (bget x (c + 1))) v 3)
  else if g == 10 then k6 t tt b (c + 1) w 2 v 3
  else if g == 11 then k6 t tt b (c + 1) w 1 v 3
  else k5 t tt b c 5 w

-- the task (k, a, e), taken from the stack: the last node had the type v and ends at c
def k9 (t : Buf) (tt k a e : UInt64) (b : Buf) (c v w : UInt64) : Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64))))) :=
  if k == 0 then k5 t tt b c (k2 a v) w
  else if k == 1 then k4 t tt a v c b c 0 w
  else if k == 2 then
    (let j := k3 (if e < w + 1 then 1 else 0) a v;
     k5 t tt b c (if j == 0 then 1 else if j == 2 then 5 else j) w)
  else if k == 3 then k5 t tt b c (if k3 (if e < w + 1 then 1 else 0) a v == 1 then 5 else k3 (if e < w + 1 then 1 else 0) a v) w
  else if k == 4 then k5 t tt b c (if a < 3 then 5 else if v == 2 then 5 else 3) w
  else if k == 6 then k4 t tt 7 a 0 b c a w
  else if k == 7 then (if a == 0 then k4 t tt 8 v c b c 0 w else (t, (tt, (b, (c, (0, (a, w)))))))
  else if k == 8 then
    (let j := k3 (if a < 2 then (if e < w + 1 then 1 else 0) else 0) a v;
     k5 t tt b c (if j == 4 then 3 else j) w)
  else if k == 9 then
    (if v == 1 then k5 t tt b c 5 w
     else if v < 3 then (t, (tt, (bpush b a, (c, (0, (e, w))))))
     else (t, (tt, (b, (c, (0, (e, w)))))))
  else if k == 10 then (if v < 3 then k5 t tt b c 5 w else if a == 0 then k5 t tt b c 3 w else k4 t tt 10 (a - 1) e b c e w)
  else k5 t tt b c 3 w

-- the walk: (ok, (the end of the body, (t, b)))
def k10 : Nat → Buf → Buf → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × (UInt64 × (Buf × Buf))
  | 0, x, d, t, tt, b, lo, c, m, v, w => (0, (c, (t, b)))
  | n + 1, x, d, t, tt, b, lo, c, m, v, w =>
    if bsize t < 1099511627776 then
      (if bsize b < 1099511627776 then
        (if m == 1 then
          (if 4 < v then (0, (c, (t, b)))
           else if tt == 0 then (1, (c, (t, b)))
           else
             (let (t1, z) := k9 t (tt - 1) (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) b c v w;
              let (tt1, z1) := z;
              let (b1, z2) := z1;
              let (c1, z3) := z2;
              let (m1, z4) := z3;
              let (v1, w1) := z4;
              k10 n x d t1 tt1 b1 lo c1 m1 v1 w1))
         else
           (let (t1, z) := k8 x d t tt b lo c v w;
            let (tt1, z1) := z;
            let (b1, z2) := z1;
            let (c1, z3) := z2;
            let (m1, z4) := z3;
            let (v1, w1) := z4;
            k10 n x d t1 tt1 b1 lo c1 m1 v1 w1))
       else (0, (c, (t, b))))
    else (0, (c, (t, b)))

-- each def's kind, from the def at i on: (d, 1), ok 0 on error
def k11 : Nat → Buf → Buf → UInt64 → Buf × UInt64
  | 0, x, d, i => (d, 0)
  | n + 1, x, d, i =>
    if i < bsize x then
      (if bget x i == 20 then
        (let e := u15 x (i + 6);
         if e == 0 then (d, 0)
         else if bget x e == 21 then k11 n x (bpush d (bget x (i + 4))) (e + 1)
         else (d, 0))
       else (d, 0))
    else (d, 1)

-- every def from i on: (ok, the Nat slots of the defs, each def's list closed by 2^32)
def k12 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 × Buf
  | 0, x, d, t, b, i => (0, b)
  | n + 1, x, d, t, b, i =>
    if i < bsize x then
      (let lo := bsize b;
       let (ok, z) := k10 1073741824 x d t 0 (if bget x (i + 4) == 1 then bpush b 0 else b) lo (i + 6) 0 3 0;
       let (e, z1) := z;
       let (t1, b1) := z1;
       if ok == 1 then
         (if bget x e == 21 then (if u96 16777216 x (i + 6) 1 == 1 then k12 n x d t1 (bpush b1 4294967296) (e + 1) else (0, b1)) else (0, b1))
       else (0, b1))
    else (1, b)

-- the Nat slots of the program x, ok 0: rejected
def k13 (x : Buf) : UInt64 × Buf :=
  if bget x 0 == 2 then
    (if bsize x < 8388608 then
      (let (d, ok) := k11 16777216 x bnew 1;
       if ok == 1 then k12 16777216 x d bnew bnew 1 else (0, bnew))
     else (0, bnew))
  else (0, bnew)

/-- **the number rule**: the AST back if `NumLoc.numOkP`, else empty -/
def k14 (x : Buf) : Buf :=
  let (ok, b) := k13 x;
  if ok == 1 then x else bnew

end C

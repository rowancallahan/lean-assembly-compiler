/- Nano/Parser/NumC: the code of the number rule (`NumSpec.numOkP`, Nano/Parser/NumSpec.lean).  Input: the serialized program
`ParSpec.serialize p`; output: the same Buf if every def passes, else the EMPTY Buf.  `k10` walks a def's body in order, one step at a
time.  Types: 0 num, 1 ar, 3 u, 4 um (`NumSpec.T`), 5 rejected.  The state: m = 0: the node at c is next, the surroundings ask
for v; m = 1: the last node had the type v, the top task says what to do with it.  Tasks (`t`, `tt` records of 3 words: kind, a, b):
  0 FIT a          the type asked for is a
  1 OP1 a          after the left operand (2, 3, 4: the kind of the task that follows)
  2, 3, 4 OP2 p i  after the right operand (operator, comparison, shift; p: the left type, i: where the right one starts)
  6 IF1 a, 7 IF2 a, 8 IF3 p i     after the comparison, the then-branch, the else-branch
  9 LET a          after the value; the body is asked for a
  10 SEQ k a       after a field or argument, k more to come
`w`: where the last shift or `let` stands. -/
import Nano.Codegen.Gen
set_option linter.unusedVariables false
namespace C

-- set word j (j ≤ size)
def u20 (b : Buf) (j v : UInt64) : Buf := if j < bsize b then bset b j v else bpush b v

-- the end of k consecutive nodes from position i (0: error)
def u12 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, k => 0
  | n + 1, x, i, k =>
    if k == 0 then i
    else
      let t := bget x i;
      if t == 1 then u12 n x (i + 2) (k - 1)
      else if t == 2 then u12 n x (i + 3) (k - 1)
      else if t == 3 then u12 n x (i + 2) (k + 1)
      else if t == 4 then u12 n x (i + 2) (k + 3)
      else if t == 5 then u12 n x (i + 3) (k + 1)
      else if t == 6 then u12 n x (i + 2) (k - 1 + bget x (i + 1))
      else if t == 8 then u12 n x (i + 3) (k - 1 + bget x (i + 2))
      else if t == 9 then u12 n x (i + 2) (k - 1 + g33 (bget x (i + 1)))
      else if t == 10 then u12 n x (i + 1) (k + 1)
      else if t == 11 then u12 n x (i + 1) k
      else 0

-- the end of the node at i (0: error)
def u15 (x : Buf) (i : UInt64) : UInt64 := if i == 0 then 0 else u12 16777216 x i 1

-- the node at q is a shift (1)
def u34 (x : Buf) (q : UInt64) : UInt64 :=
  if bget x q == 3 then (if bget x (q + 1) == 6 then 1 else if bget x (q + 1) == 7 then 1 else 0) else 0

-- task record n := (k, a, c)
def u27 (t : Buf) (n k a c : UInt64) : Buf := u20 (u20 (u20 t (3 * n) k) (3 * n + 1) a) (3 * n + 2) c

-- the next position and pending count after the node at i (k pending nodes, it included)
def u77 (x : Buf) (i k : UInt64) : UInt64 × UInt64 :=
  let t := bget x i;
  if t == 1 then (i + 2, k - 1)
  else if t == 2 then (i + 3, k - 1)
  else if t == 3 then (i + 2, k + 1)
  else if t == 4 then (i + 2, k + 3)
  else if t == 5 then (i + 3, k + 1)
  else if t == 6 then (i + 2, k - 1 + bget x (i + 1))
  else if t == 8 then (i + 3, k - 1 + bget x (i + 2))
  else if t == 9 then (i + 2, k - 1 + g33 (bget x (i + 1)))
  else if t == 10 then (i + 1, k + 1)
  else if t == 11 then (i + 1, k)
  else (i, 0)

-- the node at i is `[]` (`isNil`: 1)
def u97 (x : Buf) (i : UInt64) : UInt64 :=
  if bget x i == 9 then (if bget x (i + 1) == 5 then 1 else 0) else 0

-- `[]` among the result leaves (`rl`) of the next k nodes from i: 1 (0 none, 2 error)
def u95 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, k => 2
  | n + 1, x, i, k =>
    if k == 0 then 0
    else if bget x i == 4 then (let q := u15 x (u15 x (i + 2)); if q == 0 then 2 else u95 n x q (k + 1))
    else if bget x i == 5 then (let q := u15 x (i + 3); if q == 0 then 2 else u95 n x q k)
    else if bget x i == 6 then u95 n x (i + 2) (k - 1 + bget x (i + 1))
    else if u97 x i == 1 then 1
    else (let q := u15 x i; if q == 0 then 2 else u95 n x q (k - 1))

-- the prim at i has slot s as its buffer operand (`bufAt`): 1
def u116 (x : Buf) (i s : UInt64) : UInt64 :=
  if bget x i == 9 then
    (if 5 < bget x (i + 1) then
       (if bget x (i + 1) < 10 then
          (if bget x (i + 2) == 2 then (if bget x (i + 3) == s then 1 else 0) else 0)
        else 0)
     else 0)
  else 0

-- a `bufAt` node among the next k nodes from i (pre-order): 1 (0 none, 2 out of fuel)
def u115 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, k, s => 2
  | n + 1, x, i, k, s =>
    if k == 0 then 0
    else if u116 x i s == 1 then 1
    else (let (i1, k1) := u77 x i k; u115 n x i1 k1 s)

-- the node at i as a branch: 1 `[]`, 2 `known`, 0 another
def u129 (x : Buf) (i : UInt64) : UInt64 :=
  if bget x i == 2 then 2 else if bget x i == 8 then 2 else if bget x i == 9 then (if bget x (i + 1) == 5 then 1 else 2) else 0

-- the branches (`br`) of the next k nodes from i are `[]` or `known`, and one is `known` (s = 1: one was): 1
def u130 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, k, s => 0
  | n + 1, x, i, k, s =>
    if k == 0 then s
    else if bget x i == 4 then (let q := u15 x (u15 x (i + 2)); if q == 0 then 0 else u130 n x q (k + 1) s)
    else if u129 x i == 0 then 0
    else (let q := u15 x i; if q == 0 then 0 else u130 n x q (k - 1) (if u129 x i == 1 then s else 1))

-- the let at i is no nil let (`nilN`): 1
def u117 (x : Buf) (i : UInt64) : UInt64 :=
  if u95 16777216 x (i + 3) 1 == 0 then 1
  else if u97 x (i + 3) == 1 then
    (let q := u15 x (i + 3);
     if q == 0 then 0 else (if u115 16777216 x q 1 (bget x (i + 1)) == 1 then 1 else 0))
  else u130 16777216 x (i + 3) 1 0

-- no let among the next k nodes from i (pre-order) has `[]` as a result leaf of its value (`nilOk`: 1)
def u96 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, k => 0
  | n + 1, x, i, k =>
    if k == 0 then 1
    else if bget x i == 5 then
      (if u117 x i == 1 then (let (i1, k1) := u77 x i k; u96 n x i1 k1) else 0)
    else (let (i1, k1) := u77 x i k; u96 n x i1 k1)

-- the node at i is an operator between two Nats, `+ - *` (prims 11 12 13): 1
def u35 (x : Buf) (i : UInt64) : UInt64 := if bget x i == 9 then (if 10 < bget x (i + 1) then 1 else 0) else 0

-- the node at i is a pair with one field around an operator between two Nats, `/ %` (the operators 9 10): 1
def u36 (x : Buf) (i : UInt64) : UInt64 :=
  if bget x i == 6 then (if bget x (i + 1) == 1 then (if bget x (i + 2) == 3 then (if 8 < bget x (i + 3) then 1 else 0) else 0) else 0) else 0

-- the node at i is an operator (no shift) with a plain number as an operand, or an `if` with one as a branch (`numN`): 1
def u121 (x : Buf) (i : UInt64) : UInt64 :=
  if (if u35 x i == 1 then 3 else bget x i) == 3 then
    (if u34 x i == 1 then 0
     else if bget x (i + 2) == 1 then 1
     else (let q := u15 x (i + 2); if q == 0 then 1 else if bget x q == 1 then 1 else 0))
  else if bget x i == 4 then
    (let q := u15 x (u15 x (i + 2));
     if q == 0 then 1
     else if bget x q == 1 then 1
     else (let r := u15 x q; if r == 0 then 1 else if bget x r == 1 then 1 else 0))
  else 0

-- such a node is among the next k nodes from i (pre-order), or out of fuel: 1
def u122 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, k => 1
  | n + 1, x, i, k =>
    if k == 0 then 0
    else if u121 x i == 1 then 1
    else (let (i1, k1) := u77 x i k; u122 n x i1 k1)

-- the block at i waits (`waits`), or an error: 1
def u123 : Nat → Buf → UInt64 → UInt64
  | 0, x, i => 1
  | n + 1, x, i =>
    if bget x i == 5 then
      (if u122 16777216 x (i + 3) 1 == 0 then (let q := u15 x (i + 3); if q == 0 then 1 else u123 n x q) else 1)
    else 0

-- the k-th def from the one at i on is an identity function on one word that nano wrote (`isAt`), or an error: 1
def u128 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, k => 1
  | n + 1, x, i, k =>
    if i < bsize x then
      (if k == 0 then (if bget x (i + 4) == 2 then (if bget x (i + 5) == 1 then 1 else 0) else 0)
       else (let e := u15 x (i + 6); if e == 0 then 1 else u128 n x (e + 1) (k - 1)))
    else 0

-- the node at i is no let of `@` on a block that waits (`openN`): 1
def u124 (x : Buf) (i : UInt64) : UInt64 :=
  if bget x i == 5 then
    (if bget x (i + 3) == 8 then
       (if bget x (i + 5) == 1 then
          (if u123 16777216 x (i + 6) == 0 then 1 else if u128 16777216 x 1 (bget x (i + 4)) == 0 then 1 else 0)
        else 1)
     else 1)
  else 1

-- all of the next k nodes from i are so (pre-order): 1
def u125 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, k => 0
  | n + 1, x, i, k =>
    if k == 0 then 1
    else if u124 x i == 1 then (let (i1, k1) := u77 x i k; u125 n x i1 k1)
    else 0

-- all nodes of the defs from the one at i on are so: 1
def u126 : Nat → Buf → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i =>
    if i < bsize x then
      (if u125 16777216 x (i + 6) 1 == 1 then (let e := u15 x (i + 6); if e == 0 then 0 else u126 n x (e + 1)) else 0)
    else 1

-- no let with a written type has an open value (`openP`: 1)
def u127 (x : Buf) : UInt64 := u126 16777216 x 1

-- `fit`
def k2 (x t : UInt64) : UInt64 := if x == 0 then t else 3

-- `join` (e: 1 if the right operand holds a shift or a let)
def k3 (e p q : UInt64) : UInt64 :=
  if p < 2 then (if q < 2 then (if p == 0 then q else 1) else if e == 1 then 5 else 4)
  else if p == 3 then (if q == 3 then 3 else 4)
  else if e == 1 then 5 else 4

-- (`z`, here and in `k5`: the ownership check sees that `t` is a buffer)
-- the next state: task (k, a, e) pushed, then the node at c, asked for v
def k4 (t : Buf) (tt k a e c v w : UInt64) : Buf × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64)))) :=
  (u27 t tt k a e, (tt + 1, (c, (0, (v, w)))))

-- the next state: the type v goes to the top task
def k5 (t : Buf) (tt c v w : UInt64) : Buf × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64)))) :=
  let z := bsize t;
  (t, (tt, (c, (1, (v, w)))))

-- the next state: n fields or arguments from c on, each asked for y; then the type 3
def k6 (t : Buf) (tt c w n y : UInt64) : Buf × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64)))) :=
  k5 (u27 t tt 10 n y) (tt + 1) c 3 w

-- the node at c, asked for v
def k8 (x t : Buf) (tt c v w : UInt64) : Buf × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64)))) :=
  let g := bget x c;
  if g == 1 then k5 t tt (c + 2) (k2 v 0) w
  else if g == 2 then k5 t tt (c + 3) (k2 v 3) w
  else if g == 3 then
    (if u34 x c == 1 then k4 (u27 t tt 0 v 0) (tt + 1) 1 4 0 (c + 2) 0 c
     else k4 (u27 t tt 0 v 0) (tt + 1) 1 2 0 (c + 2) 0 w)
  else if g == 4 then k4 (u27 t tt 6 v 0) (tt + 1) 1 3 0 (c + 2) 0 w
  else if g == 5 then (if v == 0 then k5 t tt c 5 w else k4 t tt 9 v 0 (c + 3) 0 c)
  else if u35 x c == 1 then k4 (u27 t tt 0 v 0) (tt + 1) 1 2 0 (c + 2) 0 w
  else if u36 x c == 1 then k4 (u27 t tt 0 v 0) (tt + 1) 1 2 0 (c + 4) 0 w   -- a pair with one field around an operator: `/`, `%` on Nats
  else if g == 6 then k6 t tt (c + 2) w (bget x (c + 1)) (if bget x (c + 1) == 1 then (if bget x (c + 2) == 1 then 3 else 0) else v)
  else if g == 8 then k6 t tt (c + 3) w (bget x (c + 2)) 3
  else if g == 9 then k6 t tt (c + 2) w (g33 (bget x (c + 1))) 3
  else if g == 10 then k6 t tt (c + 1) w 2 3
  else if g == 11 then k6 t tt (c + 1) w 1 3
  else k5 t tt c 5 w

-- the task (k, a, e), taken from the stack: the last node had the type v and ends at c
def k9 (t : Buf) (tt k a e c v w : UInt64) : Buf × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64)))) :=
  if k == 0 then k5 t tt c (k2 a v) w
  else if k == 1 then k4 t tt a v c c 0 w
  else if k == 2 then
    (let j := k3 (if e < w + 1 then 1 else 0) a v;
     k5 t tt c (if j == 0 then 1 else j) w)
  else if k == 3 then k5 t tt c (if k3 (if e < w + 1 then 1 else 0) a v == 1 then 5 else k3 (if e < w + 1 then 1 else 0) a v) w
  else if k == 4 then k5 t tt c (if a < 3 then 5 else 3) w
  else if k == 6 then k4 t tt 7 a 0 c a w
  else if k == 7 then (if a == 0 then k4 t tt 8 v c c 0 w else (t, (tt, (c, (0, (a, w))))))
  else if k == 8 then
    (let j := k3 (if a < 2 then (if e < w + 1 then 1 else 0) else 0) a v;
     k5 t tt c (if j == 4 then 3 else j) w)
  else if k == 9 then (if v == 1 then k5 t tt c 5 w else (t, (tt, (c, (0, (a, w))))))
  else (if v < 3 then k5 t tt c 5 w else if a == 0 then k5 t tt c 3 w else k4 t tt 10 (a - 1) e c e w)

-- the walk: (ok, (the end of the body, t))
def k10 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × (UInt64 × Buf)
  | 0, x, t, tt, c, m, v, w => (0, (c, t))
  | n + 1, x, t, tt, c, m, v, w =>
    if bsize t < 1099511627776 then
      (if m == 1 then
        (if 4 < v then (0, (c, t))
         else if tt == 0 then (1, (c, t))
         else
           (let (t1, z) := k9 t (tt - 1) (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) c v w;
            let (tt1, z1) := z;
            let (c1, z2) := z1;
            let (m1, z3) := z2;
            let (v1, w1) := z3;
            k10 n x t1 tt1 c1 m1 v1 w1))
       else
         (let (t1, z) := k8 x t tt c v w;
          let (tt1, z1) := z;
          let (c1, z2) := z1;
          let (m1, z3) := z2;
          let (v1, w1) := z3;
          k10 n x t1 tt1 c1 m1 v1 w1))
    else (0, (c, t))

-- every def from i on: ok
def k12 : Nat → Buf → Buf → UInt64 → UInt64
  | 0, x, t, i => 0
  | n + 1, x, t, i =>
    if i < bsize x then
      (let (ok, z) := k10 1073741824 x t 0 (i + 6) 0 3 0;
       let (e, t1) := z;
       if ok == 1 then
         (if bget x e == 21 then (if u96 16777216 x (i + 6) 1 == 1 then k12 n x t1 (e + 1) else 0) else 0)
       else 0)
    else 1

-- every def of the program x passes
def u11 (x : Buf) : UInt64 :=
  if bget x 0 == 2 then (if bsize x < 8388608 then k12 16777216 x bnew 1 else 0) else 0

/-- **the number rule**: the AST back if `NumSpec.numOkP`, else empty -/
def u10 (x : Buf) : Buf := if u11 x == 1 then (if u127 x == 1 then x else bnew) else bnew

end C

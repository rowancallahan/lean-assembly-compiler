/- Nano/Ownership/Erase: the eraser of the ownership stage with frees: the check that a program with names and frees is, without them, the original
(Nano/SelfHost/Bridge/EraseWalk proves it, EraseSem says what that gives).  The same text as in Testing/nano/memory/free/stage.nano (build.py there compares).  Not part of the compiler yet. -/
import Nano.Ownership.Own
set_option linter.unusedVariables false
namespace C

/-- children (too many for a `let` whose numbers are too large) / own words of the node at word i -/
def w1 (x : Buf) (i : UInt64) : UInt64 :=
  let c := bget x i;
  if c < 3 then 0 else if c == 4 then 4 else if c == 6 then bget x (i + 1) else if c == 8 then bget x (i + 2)
  else if c == 9 then o11 (bget x (i + 1)) else if c == 11 then 1
  else if c == 5 then (if (bget x (i + 1) ||| bget x (i + 2)) < 1048576 then 2 else 4294967296) else 2

def w2 (x : Buf) (i : UInt64) : UInt64 :=
  let c := bget x i;
  if c == 2 then 3 else if c == 5 then 3 else if c == 8 then 3 else if 9 < c then 1 else 2

def w0 (e : Buf) (j a : UInt64) : Buf := bset (o40 16777216 e (j + 1)) j a

/-- the word behind the n nodes at word i; 0 if a tag is none or a number of children is too large -/
def w3 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, n => 0
  | m + 1, x, i, n =>
    if n == 0 then i else
    let c := bget x i;
    let k := w1 x i;
    if (if c == 7 then 11 else if k < 4294967296 then c - 1 else 11) < 11 then w3 m x (i + w2 x i) (n - 1 + k) else 0

/-- 1 iff the k words x[i ..] and z[y ..] agree -/
def w28 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, z, i, y, k => 0
  | m + 1, x, z, i, y, k => if k == 0 then 1 else if bget x (i + k - 1) == bget z (y + k - 1) then w28 m x z i y (k - 1) else 0

/-- 0 iff the let node at word y names a `free` -/
def w32 (z : Buf) (y : UInt64) : UInt64 := (bget z (y + 3) ^^^ 9) ||| (bget z (y + 4) ^^^ 10)

/-- the first place among the n nodes from word y on where slot q is read, outside of every `if`, of every `let` of an old slot (< b) and of every `free`; 0: none.
There the value of q is computed in any case, and the old slots are as they were where q got its name (EraseSem.Dem) -/
def w11 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, z, y, n, q, b => 0
  | m + 1, z, y, n, q, b =>
    if n == 0 then 0 else
    let c := bget z y;
    let p := bget z (y + 1);
    if (if c == 4 then 1 else if c == 5 then (if p < b then 1 else 0) else k0) == 1 then w11 m z (w3 67108864 z y 1) (n - 1) q b
    else if (if c == 5 then w32 z y else 1) == 0 then w11 m z (w3 67108864 z (y + 3) 1) n q b
    else if (if c == 2 then (if p == q then 1 else 0) else k0) == 1 then y else w11 m z (y + w2 z y) (n - 1 + w1 z y) q b

/-- the new slots [q, q + w) are named for the first time (their places 4 q in `e` are 0): the first gets a, the others 1; not for w = 0 -/
def w27 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, e, q, w, a => (e, 0)
  | m + 1, e, q, w, a => if w == 0 then (e, if a == 1 then 1 else 0) else if bget e (4 * q) == 0 then w27 m (w0 e (4 * q) a) (q + 1) (w - 1) 1 else (e, 0)

/-- **the eraser**: 1 iff z's n nodes from word y on are x's from word i on, when every name from slot b on is read as its value, a `free` as nothing and a pair
of one as its field; `e`: 4 q the place d of slot q's value (0 not named yet), 4 q + 2 the one place where it may be read (w11), 2 j + 1 the nodes and places to
come back to, k of them; no CONTINUE in a value (k > 0), a pair of one only there -/
def w24 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, z, b, i, y, n, k, e => 0
  | m + 1, x, z, b, i, y, n, k, e =>
    if n == 0 then (if k == 0 then 1 else w24 m x z b i (bget e (2 * k - 1)) (bget e (2 * k - 3)) (k - 2) e) else
    let c := bget z y;
    let q := bget z (y + 1);
    let l := w2 z y;
    if (if c == 5 then (if q < b then 0 else 1) else k0) == 1 then
      let w := bget z (y + 2);
      let (e1, r) := w27 16777216 e q w (y + 3);
      if r == 0 then 0 else
      if w32 z y == 0 then
        (if (((w ^^^ 1) ||| (bget z (y + 5) ^^^ 2)) ||| (bget z (y + 7) ^^^ 1)) == 0 then w24 m x z b i (y + 8) n k e1 else 0)
      else
        let v := w3 67108864 z (y + 3) 1;
        let u := w11 67108864 z v 1 q b;
        if u == 0 then 0 else w24 m x z b i v n k (w0 e1 (4 * q + 2) u)
    else if (if c == 2 then (if q < b then 0 else 1) else k0) == 1 then
      let d := bget e (4 * q);
      if (if bget e (4 * q + 2) == y then (if bget z (d - 1) == bget z (y + 2) then 1 else 0) else k0) == 1 then
        w24 m x z b i d 1 (k + 2) (w0 (w0 e (2 * k + 1) (n - 1)) (2 * k + 3) (y + 3)) else 0
    else if (if c == 6 then q else 0) == 1 then (if k == 0 then 0 else w24 m x z b i (y + 2) n k e)
    else if (if c == 11 then k else 0) == 0 then
      (if w28 8 x z i y l == 1 then w24 m x z b (i + l) (y + l) (n - 1 + w1 z y) k e else 0)
    else 0

/-- is slot j in scope?  Below p it is a parameter; else `e` has 4 j the place a of the let that wrote it last and 4 j + 2 the number k of nodes that were left there: the
let's body has begun (its count k came again) and is not over (k - 1 did not) -/
def w34 (e : Buf) (j p : UInt64) : UInt64 :=
  if j < p then 1 else
  let a := bget e (4 * j);
  let k := bget e (4 * j + 2);
  if a == 0 then 0 else if a < bget e (2 * k + 1) then (if bget e (2 * k - 1) < a then 1 else 0) else 0

/-- the let at word y with n nodes left writes the slots [s, s + w); a new slot (g = 1) for the first time -/
def w35 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, e, s, w, y, n, g => (e, 0)
  | m + 1, e, s, w, y, n, g =>
    if w == 0 then (e, 1) else
    if (if g == 1 then bget e (4 * s) else 0) == 0 then w35 m (w0 (w0 e (4 * s) y) (4 * s + 2) n) (s + 1) (w - 1) y n g else (e, 0)

/-- **the scopes**: 1 iff in z's n nodes from word y on every `free` is of a slot in scope, no new slot (b and up) is written in its own scope, a pair of one is the
value of a let of some words, and a call of the def u itself hands on the fuel; `e`: w34's, and 2 k + 1 the last place where k nodes were left -/
def w33 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, z, y, n, b, p, u, e => 0
  | m + 1, z, y, n, b, p, u, e =>
    if n == 0 then 1 else
    if n < 4194304 then
      let e1 := w0 e (2 * n + 1) y;
      let c := bget z y;
      if c == 5 then
        let s := bget z (y + 1);
        let w := bget z (y + 2);
        if (if w32 z y == 0 then w34 e1 (bget z (y + 6)) p else 1) == 0 then 0 else
        let (e2, r) := w35 1048576 e1 s w y n (if s < b then 0 else 1);
        if r == 0 then 0 else
        if (bget z (y + 3) ^^^ 6) ||| (bget z (y + 4) ^^^ 1) == 0 then (if w == 0 then 0 else w33 m z (y + 5) (n + 1) b p u e2)
        else w33 m z (y + 3) (n + 1) b p u e2
      else if (if c == 6 then bget z (y + 1) else 0) == 1 then 0
      else if (if c == 8 then (if bget z (y + 1) == u then ((bget z (y + 3) ^^^ 2) ||| bget z (y + 4)) ||| (bget z (y + 5) ^^^ 1) else 0) else 0) == 0 then w33 m z (y + w2 z y) (n - 1 + w1 z y) b p u e1
      else 0
    else 0

end C

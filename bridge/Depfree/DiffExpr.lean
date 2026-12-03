import Depfree.ExprPred
/-! DEPFREE M2 differential test (NOT a proof): `x21` against con-leche's `instantiate1`, `liftLooseBVars`,
`instantiate1Lift`, `abstract1`, `abstractRange`, `instantiateList` on pseudo-random expressions encoded after a
prefix. Test-only encoder/decoder (Lean side). -/
open ConLeche

namespace DiffExpr

def nmU : Name := .str .anonymous "u"
def nmV : Name := .str .anonymous "v"
def nmC : Name := .str .anonymous "c"
def nms : List Name := [nmU, nmV, nmC]
def lits : List Literal := [.natVal 0, .natVal 7, .strVal "s"]

abbrev Ar := Buf

def node (a : Ar) (t x y : Nat) : Ar × Nat := (a ++ [t.toUInt64, x.toUInt64, y.toUInt64], a.length / 3)

def encL : Level → Ar → Ar × Nat
  | .zero, a => node a 0 0 0
  | .param n, a => node a 4 (nms.idxOf n) 0
  | .succ l, a => let (a, i) := encL l a; node a 1 i 0
  | .max l r, a => let (a, i) := encL l a; let (a, j) := encL r a; node a 2 i j
  | .imax l r, a => let (a, i) := encL l a; let (a, j) := encL r a; node a 3 i j

def encLs : List Level → Ar → Ar × Nat
  | [], a => node a 9 0 0
  | u :: us, a => let (a, t) := encLs us a; let (a, i) := encL u a; node a 10 i t

def encNs : List Name → Ar → Ar × Nat
  | [], a => node a 22 0 0
  | n :: ns, a => let (a, t) := encNs ns a; node a 21 (nms.idxOf n) t

def encPw (pw : PropWhen) (a : Ar) : Ar × Nat :=
  match pw.toList? with
  | none => node a 20 0 0
  | some ns => encNs ns a

def encE : Expr → Ar → Ar × Nat
  | .bvar i, a => node a 5 i 0
  | .fvar i ty, a => let (a, t) := encE ty a; node a 6 i t
  | .sort u, a => let (a, i) := encL u a; node a 7 i 0
  | .const n us, a => let (a, t) := encLs us a; node a 8 (nms.idxOf n) t
  | .app f x, a => let (a, i) := encE f a; let (a, j) := encE x a; node a 11 i j
  | .lam ty b m, a => let (a, i) := encE ty a; let (a, j) := encE b a; let (a, p) := encPw m.pw a;
      let (a, q) := node a 15 j p; node a 12 i q
  | .forallE ty b m, a => let (a, i) := encE ty a; let (a, j) := encE b a; let (a, p) := encPw m.pw a;
      let (a, q) := node a 15 j p; node a 13 i q
  | .letE ty v b, a => let (a, i) := encE ty a; let (a, j) := encE v a; let (a, h) := encE b a;
      let (a, q) := node a 16 j h; node a 14 i q
  | .lit l, a => node a 17 (lits.idxOf l) 0
  | .proj s i e, a => let (a, x) := encE e a; let (a, q) := node a 19 (nms.idxOf s) i; node a 18 x q

def wd (a : Ar) (i j : Nat) : Nat := (a.getD (3 * i + j) 0).toNat

def decL (a : Ar) : Nat → Nat → Option Level
  | 0, _ => none
  | f + 1, i => match wd a i 0 with
    | 0 => some .zero
    | 1 => (decL a f (wd a i 1)).map .succ
    | 2 => do pure (.max (← decL a f (wd a i 1)) (← decL a f (wd a i 2)))
    | 3 => do pure (.imax (← decL a f (wd a i 1)) (← decL a f (wd a i 2)))
    | 4 => nms[wd a i 1]?.map .param
    | _ => none

def decLs (a : Ar) : Nat → Nat → Option (List Level)
  | 0, _ => none
  | f + 1, i => match wd a i 0 with
    | 9 => some []
    | 10 => do pure ((← decL a f (wd a i 1)) :: (← decLs a f (wd a i 2)))
    | _ => none

def decNs (a : Ar) : Nat → Nat → Option (List Name)
  | 0, _ => none
  | f + 1, i => match wd a i 0 with
    | 22 => some []
    | 21 => do pure ((← nms[wd a i 1]?) :: (← decNs a f (wd a i 2)))
    | _ => none

def decPw (a : Ar) (f i : Nat) : Option PropWhen :=
  if wd a i 0 == 20 then some .never else (decNs a f i).map .ifAllZero

def decE (a : Ar) : Nat → Nat → Option Expr
  | 0, _ => none
  | f + 1, i =>
    let q := wd a i 2
    match wd a i 0 with
    | 5 => some (.bvar (wd a i 1))
    | 6 => do pure (.fvar (wd a i 1) (← decE a f q))
    | 7 => do pure (.sort (← decL a f (wd a i 1)))
    | 8 => do pure (.const (← nms[wd a i 1]?) (← decLs a f q))
    | 11 => do pure (.app (← decE a f (wd a i 1)) (← decE a f q))
    | 12 => do guard (wd a q 0 == 15); pure (.lam (← decE a f (wd a i 1)) (← decE a f (wd a q 1)) ⟨← decPw a f (wd a q 2)⟩)
    | 13 => do guard (wd a q 0 == 15); pure (.forallE (← decE a f (wd a i 1)) (← decE a f (wd a q 1)) ⟨← decPw a f (wd a q 2)⟩)
    | 14 => do guard (wd a q 0 == 16); pure (.letE (← decE a f (wd a i 1)) (← decE a f (wd a q 1)) (← decE a f (wd a q 2)))
    | 17 => do pure (.lit (← lits[wd a i 1]?))
    | 18 => do guard (wd a q 0 == 19); pure (.proj (← nms[wd a q 1]?) (wd a q 2) (← decE a f (wd a i 1)))
    | _ => none

/-- a small LCG -/
def nx (r : Nat) : Nat := (r * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def pick (r k : Nat) : Nat := (r / 65536) % k

def genL : Nat → Nat → Level × Nat
  | 0, r => ([.zero, .param nmU, .param nmV][pick r 3]!, nx r)
  | d + 1, r =>
    let r := nx r
    match pick r 5 with
    | 0 => (.zero, r)
    | 1 => (.param nmU, r)
    | 2 => let (l, r) := genL d r; (.succ l, r)
    | 3 => let (l, r) := genL d r; let (m, r) := genL d r; (.max l m, r)
    | _ => let (l, r) := genL d r; let (m, r) := genL d r; (.imax l m, r)

def pws : List PropWhen := [.never, .ifAllZero [], .ifAllZero [nmU], .ifAllZero [nmU, nmV]]

def genE : Nat → Nat → Expr × Nat
  | 0, r => let r := nx r
    match pick r 5 with
    | 0 | 1 => (.bvar (pick (nx r) 5), nx r)
    | 2 => (.fvar (pick (nx r) 4) (.sort .zero), nx r)
    | 3 => (.const nmC [.param nmU], nx r)
    | _ => (.lit lits[pick (nx r) 3]!, nx r)
  | d + 1, r =>
    let r := nx r
    match pick r 12 with
    | 0 => (.bvar (pick (nx r) 6), nx r)
    | 1 => (.fvar (pick (nx r) 4) (.bvar 0), nx r)
    | 2 => let (l, r) := genL 2 r; (.sort l, r)
    | 3 => let (l, r) := genL 1 r; (.const nmC [l, .zero], r)
    | 4 | 5 => let (f, r) := genE d r; let (x, r) := genE d r; (.app f x, r)
    | 6 => let (t, r) := genE d r; let (b, r) := genE d r; (.lam t b ⟨pws[pick r 4]!⟩, nx r)
    | 7 => let (t, r) := genE d r; let (b, r) := genE d r; (.forallE t b ⟨pws[pick r 4]!⟩, nx r)
    | 8 => let (t, r) := genE d r; let (v, r) := genE d r; let (b, r) := genE d r; (.letE t v b, r)
    | 9 => let (e, r) := genE d r; (.proj nmC (pick r 3) e, nx r)
    | 10 => (.lit lits[pick r 3]!, nx r)
    | _ => let (f, r) := genE d r; (.app f (.bvar (pick r 3)), nx r)

/-- run one op; returns (agree?, U?) -/
def run1 (e : Expr) (vs : List Expr) (o p q c : Nat) (ref : Expr) : Bool × Bool := Id.run do
  -- prefix: one unrelated expression, then the values, then e
  let (a, _) := encE (.app (.sort .zero) (.bvar 3)) []
  let mut a := a
  let mut vb : Buf := []
  for v in vs do
    let (a', i) := encE v a; a := a'; vb := vb ++ [i.toUInt64]
  let (a0, x) := encE e a
  let pp := if o == 0 || o == 2 then vb.getD 0 0 else p.toUInt64
  let (b, nb, y) := x21 vb a0 (a0.length / 3).toUInt64 o.toUInt64 pp q.toUInt64 x.toUInt64 c.toUInt64
  if y == Depfree.U then return (false, true)
  let ok := b.take a0.length == a0 && b.length == 3 * nb.toNat && decE b 100000 y.toNat == some ref
  (ok, false)

def diff (cnt depth : Nat) : Nat × Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut r := 12345
  for _ in [0:cnt] do
    let (e, r1) := genE depth r; r := r1
    let (v1, r1) := genE 2 r; r := r1
    let (v2, r1) := genE 1 r; r := r1
    let (v3, r1) := genE 1 r; r := r1
    let c := pick r 3; r := nx r
    let d := pick r 4; r := nx r
    let k := pick r 3; r := nx r
    let tests : List (List Expr × Nat × Nat × Nat × Nat × Expr) :=
      [([v1], 0, 0, 0, c, e.instantiate1 v1 c),
       ([], 1, d, 0, c, Expr.liftLooseBVars d c e),
       ([v1], 2, 0, 0, c, e.instantiate1Lift v1 c),
       ([], 3, d, 0, c, e.abstract1 d c),
       ([], 4, d, k, c, e.abstractRange d k c),
       ([v1, v2, v3], 5, 0, 3, c, e.instantiateList [v1, v2, v3] c),
       ([v1, v2, v3], 5, 0, 2, c, e.instantiateList [v1, v2] c)]
    for (vs, o, p, q, c, ref) in tests do
      let (g, u) := run1 e vs o p q c ref
      if u then und := und + 1 else if g then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)


/-- `x25` against `instantiateLevelParams` -/
def run25 (e : Expr) (ks : List Name) (us : List Level) : Bool × Bool := Id.run do
  let (a, _) := encE (.app (.sort .zero) (.bvar 3)) []
  let mut a := a
  let mut ub : Buf := []
  for u in us do
    let (a', i) := encL u a; a := a'; ub := ub ++ [i.toUInt64]
  let kb : Buf := ks.map fun n => (nms.idxOf n).toUInt64
  let (a0, x) := encE e a
  let b := x25 kb ub a0 (a0.length / 3).toUInt64 x.toUInt64
  let y := b.getD (b.length - 2) 0
  let nb := b.getD (b.length - 1) 0
  if y == Depfree.U then return (false, true)
  let ok := b.take a0.length == a0 && b.length == 3 * nb.toNat &&
    decE b 100000 y.toNat == some (e.instantiateLevelParams ks us)
  (ok, false)

def diff25 (cnt depth : Nat) : Nat × Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut r := 777
  for _ in [0:cnt] do
    let (e, r1) := genE depth r; r := r1
    let (u1, r1) := genL 2 r; r := r1
    let (u2, r1) := genL 2 r; r := r1
    for (ks, us) in [([nmU, nmV], [u1, u2]), ([nmV], [u1]), ([nmU, nmV], [Level.succ (.param nmU), .param nmV]),
        ([], [])] do
      let (g, u) := run25 e ks us
      if u then und := und + 1 else if g then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)


/-- slice 4: the five tabulations against con-leche, at every node of the arena that decodes to an expression -/
def runP (e : Expr) : Nat × Nat := Id.run do
  let (a, _) := encE (.app (.sort .zero) (.bvar 3)) []
  let (a, _) := encE e a
  let n := a.length / 3 + 1
  let t26 := z26 n a bnew 0
  let t27 := z27 n a bnew 0
  let t28 := z28 n a bnew 0
  let qs : List (List Name) := [[], [nmU], [nmU, nmV]]
  let t29s := qs.map fun ps => z29 n a (ps.map fun m => (nms.idxOf m).toUInt64) bnew 0
  let t30 := z30 n a t27 bnew 0
  let mut ok := 0; let mut bad := 0
  for i in [0:a.length / 3] do
    match decE a 100000 i with
    | none => pure ()
    | some x =>
      let g := t26.getD i 0; let f := t27.getD i 0; let wv := t30.getD i 0
      let c1 := g.toNat == x.bvarBound
      let c2 := f.toNat == x.fvarRange
      let c3 := t28.getD i 0 == (if x.hasLevelParam then 1 else 0)
      let c4 := (qs.zip t29s).all fun (ps, t) => t.getD i 0 == (if x.allLevelParamsDefined ps then 1 else 0)
      let c5 := (List.range 6).all fun d => ((f.toNat ≤ d) && wv == 1) == x.wscopedB d
      if c1 && c2 && c3 && c4 && c5 then ok := ok + 1 else bad := bad + 1
  (ok, bad)

def diffP (cnt depth : Nat) : Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0; let mut r := 4242
  for _ in [0:cnt] do
    let (e, r1) := genE depth r; r := r1
    let (ty, r1) := genE 2 r; r := r1
    let (ty2, r1) := genE 1 r; r := r1
    let e2 := Expr.app e (.fvar (pick r 5) (.app ty (.fvar (pick (nx r) 3) ty2))); r := nx (nx r)
    for x in [e, e2] do
      let (g, b) := runP x; ok := ok + g; bad := bad + b
  (ok, bad)


end DiffExpr

#eval DiffExpr.diff 3000 6
#eval DiffExpr.diff25 3000 6
#eval (List.range 300).foldl (fun (n, r) _ => let (e, r) := DiffExpr.genE 6 r; (n + (if e.instantiateList [.sort .zero, .lit (.natVal 1)] 1 == e then 0 else 1), r)) (0, 99)
#eval DiffExpr.diffP 3000 6

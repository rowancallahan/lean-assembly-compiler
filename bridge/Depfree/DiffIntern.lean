import Depfree.ILPIntern
/-! DEPFREE M3a step 4 differential test (NOT a proof): `x34` (interning port of `x21`) against con-leche, on
arenas built by an INTERNING encoder (every node through `m32`). Checks the result, the prefix property, and the
arena invariants HC (unique triples), Pad, Ord, Srt on the whole result arena. -/
open ConLeche

namespace DiffIntern

-- copied from DiffExpr.lean (generators and decoder)
def nmU : Name := .str .anonymous "u"
def nmV : Name := .str .anonymous "v"
def nmC : Name := .str .anonymous "c"
def nms : List Name := [nmU, nmV, nmC]
def lits : List Literal := [.natVal 0, .natVal 7, .strVal "s"]

abbrev Ar := Buf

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


abbrev A := Buf × Buf × UInt64   -- arena, table, count
def C : UInt64 := 1024
def NT : Nat := 4096

def node (t x y : Nat) : StateM A Nat := fun (s, ht, na) =>
  let (s, ht, na, v) := m32 s ht na C t.toUInt64 x.toUInt64 y.toUInt64
  (v.toNat, (s, ht, na))

def encL : Level → StateM A Nat
  | .zero => node 0 0 0
  | .param n => node 4 (nms.idxOf n) 0
  | .succ l => do node 1 (← encL l) 0
  | .max l r => do let i ← encL l; let j ← encL r; node 2 i j
  | .imax l r => do let i ← encL l; let j ← encL r; node 3 i j

def encLs : List Level → StateM A Nat
  | [] => node 9 0 0
  | u :: us => do let t ← encLs us; let i ← encL u; node 10 i t

/-- canonical: ids strictly increasing -/
def encIds : List Nat → StateM A Nat
  | [] => node 22 0 0
  | i :: is => do let t ← encIds is; node 21 i t

def encPw (pw : PropWhen) : StateM A Nat :=
  match pw.toList? with
  | none => node 20 0 0
  | some ns => encIds ((ns.map nms.idxOf).eraseDups.mergeSort (· ≤ ·))

def encE : Expr → StateM A Nat
  | .bvar i => node 5 i 0
  | .fvar i ty => do node 6 i (← encE ty)
  | .sort u => do node 7 (← encL u) 0
  | .const n us => do node 8 (nms.idxOf n) (← encLs us)
  | .app f x => do let i ← encE f; let j ← encE x; node 11 i j
  | .lam ty b m => do let i ← encE ty; let j ← encE b; let p ← encPw m.pw; let q ← node 15 j p; node 12 i q
  | .forallE ty b m => do let i ← encE ty; let j ← encE b; let p ← encPw m.pw; let q ← node 15 j p; node 13 i q
  | .letE ty v b => do let i ← encE ty; let j ← encE v; let h ← encE b; let q ← node 16 j h; node 14 i q
  | .lit l => node 17 (lits.idxOf l) 0
  | .proj s i e => do let x ← encE e; let q ← node 19 (nms.idxOf s) i; node 18 x q

def a0 : A := ([], List.replicate (4 * NT) 0, 0)

/-- HC, Pad, Ord, Srt over the first `n` nodes (Lean-side check) -/
def invOk (s : Buf) (n : Nat) : Bool := Id.run do
  let tr := fun k => (wd s k 0, wd s k 1, wd s k 2)
  let p1 := [1, 2, 3, 7, 10, 11, 12, 13, 14, 15, 16, 18]
  let p2 := [2, 3, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21]
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  for k in [0:n] do
    let (t, a, b) := tr k
    if seen.contains (t, a, b) then return false
    seen := seen.insert (t, a, b)
    if [0, 9, 20, 22].contains t && (a != 0 || b != 0) then return false
    if [1, 4, 5, 7, 17].contains t && b != 0 then return false
    if p1.contains t && a ≥ k then return false
    if p2.contains t && b ≥ k then return false
    if t == 21 && wd s b 0 == 21 && a ≥ wd s b 1 then return false
  return true

/-- run one op; returns (agree?, U?) -/
def run1 (e : Expr) (vs : List Expr) (o p q c : Nat) (ref : Expr) : Bool × Bool := Id.run do
  let (_, st) := (encE (.app (.sort .zero) (.bvar 3))).run a0
  let mut st := st
  let mut vb : Buf := []
  for v in vs do
    let (i, st') := (encE v).run st; st := st'; vb := vb ++ [i.toUInt64]
  let (x, (s0, h0, n0)) := (encE e).run st
  let pp := if o == 0 || o == 2 then vb.getD 0 0 else p.toUInt64
  let (b, _, nb, y) := x34 vb s0 h0 n0 C o.toUInt64 pp q.toUInt64 x.toUInt64 c.toUInt64
  if y == Depfree.U then return (false, true)
  let ok := invOk s0 n0.toNat && b.take s0.length == s0 && b.length == 3 * nb.toNat && invOk b nb.toNat &&
    decE b 100000 y.toNat == some ref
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

/-- `x37` against `instantiateLevelParams` -/
def run37 (e : Expr) (ks : List Name) (us : List Level) : Bool × Bool := Id.run do
  let (_, st) := (encE (.app (.sort .zero) (.bvar 3))).run a0
  let mut st := st
  let mut ub : Buf := []
  for u in us do
    let (i, st') := (encL u).run st; st := st'; ub := ub ++ [i.toUInt64]
  let kb : Buf := ks.map fun n => (nms.idxOf n).toUInt64
  let (x, (s0, h0, n0)) := (encE e).run st
  let (b, _, nb, y) := x37 kb ub s0 h0 n0 C x.toUInt64
  if y == Depfree.U then return (false, true)
  let ok := invOk s0 n0.toNat && b.take s0.length == s0 && b.length == 3 * nb.toNat && invOk b nb.toNat &&
    decE b 100000 y.toNat == some (e.instantiateLevelParams ks us)
  (ok, false)

def diff37 (cnt depth : Nat) : Nat × Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut r := 777
  for _ in [0:cnt] do
    let (e, r1) := genE depth r; r := r1
    let (u1, r1) := genL 2 r; r := r1
    let (u2, r1) := genL 2 r; r := r1
    for (ks, us) in [([nmU, nmV], [u1, u2]), ([nmV], [u1]), ([nmU, nmV], [Level.succ (.param nmU), .param nmV]),
        ([nmU], [.max (.param nmV) (.param nmU)]), ([], [])] do
      let (g, u) := run37 e ks us
      if u then und := und + 1 else if g then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)

end DiffIntern

#eval DiffIntern.diff 3000 6
#eval DiffIntern.diff37 3000 6

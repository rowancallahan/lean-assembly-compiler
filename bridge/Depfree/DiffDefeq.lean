import Depfree.DefeqB
import ConLeche.Cached.CoreC
import ConLeche.Cached.StateC
/-! DEPFREE defeq pilot differential test (NOT a proof): `e60` (DefeqB.lean) against con-leche's own
`(coreKnotI .verified fe 100000).defeq d a b`, `b` a sort, sessions of 10 queries sharing state on both sides.
Generators, encoder and decoder copied from DiffKnot.lean (lines 8–402). Run from bridge/:
`lake env lean Depfree/DiffDefeq.lean`. -/
open ConLeche
set_option maxRecDepth 100000

namespace DiffKnot

-- copied from DiffExpr.lean (generators and decoder)
def nmU : Name := .str .anonymous "u"
def nmV : Name := .str .anonymous "v"
def nmC : Name := .str .anonymous "c"
def nmW : Name := .str .anonymous "w"
def kN (j : Nat) : Name := .str .anonymous s!"k{j}"
def nmP : Name := projTableName nmC
def nmP0 : Name := projTableName (.str .anonymous "k0")
def nms : List Name := [nmU, nmV, nmC, nmW, nmP, nmP0] ++ (List.range 8).map kN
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

/-! ## M3b slice 1: the environment table (`f38`) and `constTyAt` (`c39`) against con-leche's `FEnv.find?` and
`constTyAtM` -/

def kindCode : ConstantInfo → Nat
  | .axiomInfo .. => 0 | .defnInfo .. => 1 | .thmInfo .. => 2 | .indInfo .. => 3 | .ctorInfo .. => 4
  | .recInfo .. => 5 | .projInfo .. => 6

/-- records into `cb` (pad word first), `et` by name id; `consts` newest first (counter = position from the bottom) -/
def encEnv (consts : List ConstantInfo) : StateM A (Buf × Buf × Buf) := do
  let mut cb : Buf := [0]
  let mut et : Buf := List.replicate nms.length 0
  let mut pt : Buf := List.replicate nms.length 0
  let n := consts.length
  for (ci, j) in consts.zipIdx do
    let cv := ci.toConstantVal
    let ty ← encE cv.type
    let o := cb.length
    cb := cb ++ [(kindCode ci).toUInt64, (n - 1 - j).toUInt64, cv.levelParams.length.toUInt64] ++
      cv.levelParams.map (fun k => (nms.idxOf k).toUInt64) ++ [ty.toUInt64]
    let u := fun (k : Nat) => k.toUInt64
    let b := fun (x : Bool) => if x then (1 : UInt64) else 0
    match ci with
    | .defnInfo _ v h =>
      let x ← encE v
      let (hc, hh) := match h with | .opaque => (0, 0) | .abbrev => (1, 0) | .regular k => (2, k)
      cb := cb ++ [u x, u hc, u hh]
    | .ctorInfo _ nP nF => cb := cb ++ [u nP, u nF]
    | .indInfo _ c =>
      cb := cb ++ [b c.eta, if c.eta then u (nms.idxOf c.etaCtor) else 0, u c.etaParams, u c.etaFields,
        b c.unitlike, u c.unitParams]
    | .recInfo _ mI rP rules =>
      cb := cb ++ [u mI, u rP, u rules.length]
      let mut pinOff := cb.length + 11 * rules.length
      let mut pins : Buf := []
      for rl in rules do
        let x ← encE rl.rhs
        let (ft, lv, ps) := match rl.fire with
          | .inert => (0, [], []) | .plain => (1, [], []) | .nested l p => (2, l, p)
        let ln ← encLs lv
        let mut pn : Buf := []
        for e in ps do pn := pn ++ [u (← encE e)]
        cb := cb ++ [u (nms.idxOf rl.ctor), u rl.nfields, u rl.ctorParams, u ft, b rl.k, b rl.eta,
          b rl.compareParams, u x, u ln, u ps.length, u pinOff]
        pins := pins ++ pn; pinOff := pinOff + ps.length
      cb := cb ++ pins
    | .projInfo t =>
      let ss ← encL t.structSort
      let mut bs : Buf := []
      for e in t.bodies do bs := bs ++ [u (← encE e)]
      let mut gs : Buf := []
      for g in t.guards do gs := gs ++ [u (← encL g)]
      cb := cb ++ [u t.numParams, u (nms.idxOf t.ctor), u t.numFields, u ss, u t.off, u (nms.idxOf t.structName),
        u t.bodies.size, u t.guards.length] ++ bs ++ gs
      pt := pt.set (nms.idxOf t.structName) o.toUInt64
    | _ => pure ()
    et := et.set (nms.idxOf ci.name) o.toUInt64
  return (cb, et, pt)

def lpsOf (r : Nat) : List Name := [[], [nmU], [nmU, nmV], [nmV, nmU], [nmU, nmV, nmW], [nmW]][pick r 6]!

def genRules : Nat → Nat → List RecRule × Nat
  | 0, r => ([], r)
  | k + 1, r =>
    let (rhs, r) := genE 2 r
    let (p, r) := genE 1 r
    let (lv, r) := genL 1 r
    let fire := match pick r 3 with | 0 => RecRuleFire.inert | 1 => .plain | _ => .nested [lv, .zero] [p, rhs]
    let r := nx r
    let c1 := kN (pick r 4); let nf := pick (nx r) 3; let cp := pick (nx (nx r)) 2
    let bk := pick r 2 == 0; let be := pick (nx r) 2 == 0; let bc := pick r 5 == 0
    let rl : RecRule := { ctor := c1, nfields := nf, ctorParams := cp, fire := fire, rhs := rhs, k := bk, eta := be, paramsBlind := bc }
    let (rs, r) := genRules k (nx (nx (nx r)))
    (rl :: rs, r)

def genCI (nm : Name) (r : Nat) : ConstantInfo × Nat :=
  let (ty, r) := genE 3 r
  let (val, r) := genE 2 r
  let lps := lpsOf r
  let r := nx r
  let cv : ConstantVal := ⟨nm, lps, ty⟩
  let ci := match pick r 6 with
    | 0 => .axiomInfo cv
    | 1 => .defnInfo cv val ([ReducibilityHint.opaque, .abbrev, .regular (pick (nx r) 5)][pick (nx (nx r)) 3]!)
    | 2 => .thmInfo cv
    | 3 => .indInfo cv (if pick r 2 == 0 then {} else
             { eta := true, etaCtor := kN (pick (nx r) 8), etaParams := 2, etaFields := 3, unitlike := true,
               unitParams := 1 })
    | 4 => .ctorInfo cv (pick (nx r) 3) (pick (nx (nx r)) 4)
    | _ => .recInfo cv 3 2 (genRules (pick (nx r) 4) (nx (nx r))).1
  (ci, nx r)

def genUs (r : Nat) : List Level × Nat :=
  let k := pick r 4
  let r := nx r
  let (a, r) := genL 1 r
  let (b, r) := genL 2 r
  let (c, r) := genL 0 r
  ([a, b, c].take k, r)

def genProj (T : Name) (r : Nat) : ConstantInfo × Nat :=
  let nf := pick r 4
  let (b0, r) := genE 2 (nx r)
  let (b1, r) := genE 1 r
  let (g0, r) := genL 1 r
  let (ss, r) := genL 0 r
  (.projInfo ⟨T, lpsOf r, pick (nx r) 3, kN (pick r 8), nf, ss, (#[b0, b1, b0].take nf), [g0, .zero, g0].take nf,
    1⟩, nx (nx r))

/-- every kind field CoreC reads, through `g40` (and the rule block / pins) -/
def fieldsOk (s : Buf) (cb : Buf) (o : UInt64) (ci : ConstantInfo) : Bool :=
  let g := fun (k : Nat) => (g40 cb o k.toUInt64).toNat
  let rd := fun (q : Nat) => (cb.getD q 0).toNat
  let bb := fun (x : Bool) => if x then 1 else 0
  match ci with
  | .defnInfo _ v h =>
    decE s 100000 (g 0) == some v &&
      (match h with | .opaque => g 1 == 0 | .abbrev => g 1 == 1 | .regular k => g 1 == 2 && g 2 == k)
  | .ctorInfo _ nP nF => g 0 == nP && g 1 == nF
  | .indInfo _ c => g 0 == bb c.eta && (!c.eta || nms[g 1]? == some c.etaCtor) && g 2 == c.etaParams &&
      g 3 == c.etaFields && g 4 == bb c.unitlike && g 5 == c.unitParams
  | .recInfo _ mI rP rules => g 0 == mI && g 1 == rP && g 2 == rules.length &&
      (rules.zipIdx.all fun (rl, j) =>
        let q := o.toNat + 4 + rd (o.toNat + 2) + 3 + 11 * j
        nms[rd q]? == some rl.ctor && rd (q + 1) == rl.nfields && rd (q + 2) == rl.ctorParams &&
        rd (q + 4) == bb rl.k && rd (q + 5) == bb rl.eta && rd (q + 6) == bb rl.compareParams &&
        decE s 100000 (rd (q + 7)) == some rl.rhs &&
        match rl.fire with
        | .inert => rd (q + 3) == 0
        | .plain => rd (q + 3) == 1
        | .nested lv ps => rd (q + 3) == 2 && decLs s 100000 (rd (q + 8)) == some lv && rd (q + 9) == ps.length &&
            (ps.zipIdx.all fun (e, k) => decE s 100000 (rd (rd (q + 10) + k)) == some e))
  | .projInfo t => g 0 == t.numParams && nms[g 1]? == some t.ctor && g 2 == t.numFields &&
      decL s 100000 (g 3) == some t.structSort && g 4 == t.off && nms[g 5]? == some t.structName &&
      g 6 == t.bodies.size && g 7 == t.guards.length &&
      (t.bodies.toList.zipIdx.all fun (e, k) => decE s 100000 (g (8 + k)) == some e) &&
      (t.guards.zipIdx.all fun (l, k) => decL s 100000 (g (8 + t.bodies.size + k)) == some l)
  | _ => true

/-- one accessor run against con-leche's answer: `(ok?, gave up while con-leche answered?)` -/
def cmpRun (s0 : Buf) (R : Buf × Buf × UInt64 × UInt64) (ref : Option Expr) : Bool × Bool :=
  let (b, _, nb, y) := R
  if y == Depfree.U then (ref.isNone, ref.isSome)
  else (b.take s0.length == s0 && b.length == 3 * nb.toNat && invOk b nb.toNat && ref.isSome &&
    decE b 100000 y.toNat == ref, false)

/-- an application spine, usually headed by a constant of the environment -/
def genSpine (r : Nat) : Expr × Nat :=
  let (hd, r) := match pick r 5 with
    | 0 => genE 1 (nx r)
    | k => let (us, r) := genUs (nx r); (Expr.const (if k == 1 then nmC else kN (pick r 8)) us, r)
  let na := pick r 5
  let (args, r) := (List.range na).foldl (fun (acc : List Expr × Nat) _ =>
    let (e, r) := genE 1 acc.2; (acc.1 ++ [e], r)) ([], nx r)
  (Expr.mkAppN hd args, r)

/-! ## M3c pilot (B): `k48` against con-leche's knot `coreKnotI .verified` -/

/-- terms over the defs `k0 .. k(mx-1)`, binder depth `k`; a bvar never heads an application (`hd`), so β cannot
loop; mostly `.never` binders (β fires under betaSkip) -/
partial def genT (mx : Nat) : Nat → Bool → Nat → Nat → Expr × Nat
  | 0, hd, k, r => let r := nx r
    match pick r 6 with
    | 0 => if k > 0 && !hd then (.bvar (pick (nx r) k), nx r) else (.sort .zero, nx r)
    | 1 => if mx > 0 then (.const (kN (pick (nx r) mx)) [], nx r) else (.sort .zero, nx r)
    | 2 => (.fvar (pick (nx r) 3) (.sort .zero), nx r)
    | 3 => (.lit lits[pick (nx r) 2]!, nx r)
    | 4 => if mx > 0 then (.const (kN (pick (nx r) mx)) [.zero], nx r) else (.sort .zero, nx r)
    | _ => (.sort (.succ .zero), nx r)
  | d + 1, hd, k, r =>
    let r := nx r
    match pick r 10 with
    | 0 | 1 | 2 => let (f, r) := genT mx d true k r; let (x, r) := genT mx d false k r; (.app f x, r)
    | 3 | 4 => let (t, r) := genT mx 0 false k r; let (b, r) := genT mx d false (k + 1) r
        (.lam t b ⟨if pick r 6 == 0 then .ifAllZero [nmU] else .never⟩, nx r)
    | 5 => let (t, r) := genT mx 0 false k r; let (b, r) := genT mx d false (k + 1) r; (.forallE t b ⟨.never⟩, nx r)
    | 6 => let (f, r) := genT mx d true k r; let (x, r) := genT mx 0 false k r; let (y, r) := genT mx 0 false k r
        (.app (.app f x) y, r)
    | 7 => let (e, r) := genT mx d false k r; (.proj ([nmC, nmC, nmW][pick r 3]!) (pick (nx r) 3) e, nx r)
    | _ => genT mx 0 hd k r

/-- the projection table of `c`: ctor one of the `k`s, small parameter/field counts -/
def genPT (r : Nat) : ConstantInfo × Nat :=
  let nf := 1 + pick r 3
  let np := pick (nx r) 2
  let lps := if pick (nx (nx r)) 3 == 0 then [nmU] else []
  (.projInfo ⟨nmC, lps, np, kN (pick (nx (nx (nx r))) 8), nf, .zero, (List.replicate nf (.sort .zero)).toArray,
    List.replicate nf .zero, 1⟩, nx (nx (nx (nx r))))

def hasProj : Expr → Bool
  | .proj .. => true
  | .app f a => hasProj f || hasProj a
  | .lam t b _ | .forallE t b _ => hasProj t || hasProj b
  | _ => false

def genDef (j : Nat) (r : Nat) : ConstantInfo × Nat :=
  let nm := kN j
  let (val, r) := genT j 3 false 0 r
  let lps := if pick r 4 == 0 then [nmU] else []
  let r := nx r
  let cv : ConstantVal := ⟨nm, lps, .sort .zero⟩
  match pick r 5 with
  | 0 => (.axiomInfo cv, nx r)
  | 1 => (.recInfo cv 1 0 [], nx r)
  | _ => (.defnInfo cv val (.regular 1), nx r)

def U := Depfree.U

/-- nk state `(mt, s, ht, na, v)` -/
abbrev T5 := Buf × Buf × Buf × UInt64 × UInt64

/-- one query: `(agree, differ, nk gave up / con-leche answered, both failed)` -/
def cmpQ (s0 : Buf) (R : T5) (ref : Option Expr) : Nat :=
  let (_, b, _, nb, y) := R
  if y == U then (if ref.isNone then 3 else 2)
  else if b.take s0.length == s0 && b.length == 3 * nb.toNat && invOk b nb.toNat && ref.isSome &&
    decE b 100000 y.toNat == ref then 0 else 1

/-- memo agreement: every entry of con-leche's map `mp` is nk's entry `(κ, node, 0)` and the counts match -/
def memoOk (κ : UInt64) (mt s ht : Buf) (na : UInt64) (mp : Std.HashMap Expr Expr) : Bool := Id.run do
  let mut cnt := 0
  for j in [0:mt.length / 4] do
    if mt.getD (4 * j) 0 == κ + 1 then cnt := cnt + 1
  if cnt != mp.size then return false
  for (e, r) in mp.toList do
    let (x, (s1, _, na1)) := (encE e).run (s, ht, na)
    if na1 != na then return false   -- e must already be in nk's arena
    let j := y31 4294967296 mt κ x.toUInt64 0 (h31 C κ x.toUInt64 0)
    if j == U || mt.getD (4 * j.toNat) 0 == 0 then return false
    if decE s1 100000 (mt.getD (4 * j.toNat + 3) 0).toNat != some r then return false
  return true

def KF : Nat := 1000000

/-- as `genDef`, but half of the definitions have a LEAF value (a sort, a constant, an fvar, a literal), so that
the lazy-delta loop often reaches a sort -/
def genDefD (j : Nat) (r : Nat) : ConstantInfo × Nat :=
  let nm := kN j
  let (val, r) := if pick r 2 == 0 then genT j 0 false 0 (nx r) else genT j 3 false 0 (nx r)
  let lps := if pick r 4 == 0 then [nmU] else []
  let r := nx r
  let cv : ConstantVal := ⟨nm, lps, .sort .zero⟩
  match pick r 6 with
  | 0 => (.axiomInfo cv, nx r)
  | _ => (.defnInfo cv val (.regular 1), nx r)

def genSort (r : Nat) : Expr :=
  [.sort .zero, .sort (.succ .zero), .sort (.max .zero .zero), .sort (.param nmU), .sort (.imax (.param nmU) .zero),
    .sort (.max (.param nmU) (.succ .zero))][pick r 6]!

/-- did con-leche's answer need a delta step (a constant-headed `a` that is not `b`)? -/
def isConstQ : Expr → Bool
  | .const .. => true
  | _ => false

def isSortQ : Expr → Bool
  | .sort .. => true
  | _ => false

def diffD (cnt : Nat) : List Nat := Id.run do
  -- 0 agree true, 1 agree false, 2 DIFFER, 3 nk gave up / con-leche answered, 4 both failed, 5 memo mismatches,
  -- 6 agree with `a` a constant ≠ b (delta), 7 agree with `a` a sort ≠ b (level isEquiv), 8 agree on a = b
  let mut res := #[0, 0, 0, 0, 0, 0, 0, 0, 0]; let mut r := 4242
  for _ in [0:cnt] do
    let mut consts : List ConstantInfo := []
    for j in [0:8] do
      let (ci, r1) := genDefD j r; r := r1; consts := ci :: consts
    let (pj, r1) := genPT r; r := r1; consts := pj :: consts
    let fe := mkFEnv ⟨consts⟩
    let (_, st) := (encE (.sort .zero)).run a0
    let ((cb, et, pt), (s, ht, na)) := (encEnv consts).run st
    let vb := consts.length.toUInt64
    let mut cs : Cached.CState := {}
    let mut nk : T5 := (List.replicate (4 * NT) 0, s, ht, na, 0)
    for _ in [0:10] do
      let (e, r1) := match pick r 4 with
        | 0 => (genSort (nx r), nx (nx r))
        | 1 => (Expr.const (kN (pick (nx r) 8)) [], nx (nx r))
        | 2 => genT 8 0 false 0 (nx r)
        | _ => genT 8 3 false 0 (nx r)
      r := r1
      let b := genSort r; r := nx r
      let (_, s, ht, na, _) := nk
      let (x, (s, ht, na)) := (encE e).run (s, ht, na)
      let (y, (s, ht, na)) := (encE b).run (s, ht, na)
      let d := pick r 4; r := nx r
      let K := Cached.coreKnotI .verified fe 100000
      let ref := (K.defeq d e b).run cs
      let R := e60 KF et cb vb pt C 0 99999 4611686018427387904 d.toUInt64 x.toUInt64 y.toUInt64 (nk.1, s, ht, na, 0)
      let (_, s1, _, nb, v) := R
      let okA := s1.take s.length == s && s1.length == 3 * nb.toNat && invOk s1 nb.toNat
      let c := if v == U then (if ref.toOption.isNone then 4 else 3)
        else match ref with
          | .ok (t, _) => if okA && (v == 1) == t && (v == 1 || v == 0) then (if t then 0 else 1) else 2
          | .error _ => 2
      res := res.modify c (· + 1)
      if c < 2 then
        if e == b then res := res.modify 8 (· + 1)
        else if isConstQ e then res := res.modify 6 (· + 1)
        else if isSortQ e then res := res.modify 7 (· + 1)
      match ref with
      | .ok (_, cs') =>
        if v != U then
          cs := cs'; nk := (R.1, R.2.1, R.2.2.1, R.2.2.2.1, 0)
          let (mt, s, ht, na, _) := nk
          if !(memoOk 0 mt s ht na cs.whnfCoreC && memoOk 1 mt s ht na cs.whnfC && memoOk 2 mt s ht na cs.inferC && memoOk 3 mt s ht na cs.whnfCoreCheapC) then
            res := res.modify 5 (· + 1)
        else pure ()
      | .error _ => pure ()
  res.toList

-- [agree true, agree false, DIFFER, nk gave up where con-leche answered, both failed, memo mismatches,
--  agree with a = constant ≠ b (delta), agree with a = sort ≠ b (level isEquiv), agree on a = b]
#eval diffD 300
end DiffKnot

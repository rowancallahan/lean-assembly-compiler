import Depfree.EnvTab
import ConLeche.Cached.StateC
/-! DEPFREE M3b slice 1 differential test (NOT a proof): `f38` (find?) and `c39` (constTyAt) against con-leche's
`FEnv.find?` and `Cached.constTyAtM`, on random environments (all constant kinds, a projection table, random level
params and visibility bound) encoded by an interning encoder. Generators/decoder copied from DiffIntern.lean.
Run from bridge/: `lake env lean Depfree/DiffEnv.lean` (about 2.5 min). -/
open ConLeche

namespace DiffEnv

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

def hintCode : ReducibilityHint → Nat
  | .opaque => 0 | .abbrev => 1 | .regular _ => 2

/-- `(agree, differ, nk gave up where con-leche answered)` -/
def diff (cnt : Nat) : Nat × Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut r := 4242
  for _ in [0:cnt] do
    -- an environment over a random subset of k0..k7, plus c and c's projection table
    let mut consts : List ConstantInfo := []
    for j in [0:8] do
      r := nx r
      if pick r 4 != 0 then
        let (ci, r1) := genCI (kN j) r; r := r1; consts := ci :: consts
    let (cc, r1) := genCI nmC r; r := r1
    let (p1, r1) := genProj nmC r; r := r1
    consts := p1 :: cc :: consts
    if pick r 2 == 0 then
      let (p2, r1) := genProj (kN 0) (nx r); r := r1; consts := p2 :: consts
    r := nx r
    let vbN := pick r (consts.length + 2); r := nx r
    let fe := (mkFEnv ⟨consts⟩).restrictTo vbN
    let (_, st) := (encE (.sort .zero)).run a0
    let ((cb, et, pt), st) := (encEnv consts).run st
    for i in [0:nms.length] do
      let n := nms[i]!
      -- find?
      let o := f38 et cb vbN.toUInt64 i.toUInt64
      if (o != 0) == (fe.find? n).isSome then ok := ok + 1 else bad := bad + 1
      -- spines and the head helpers
      if i < 4 then
        let (e, r1) := genSpine r; r := r1
        let (x, (s1, _, _)) := (encE e).run st
        let hx := h45 4294967296 s1 x.toUInt64
        let ab := a45 4294967296 s1 x.toUInt64 bnew
        let spOk := decE s1 100000 hx.toNat == some e.getAppFn &&
          ab.map (fun y => decE s1 100000 y.toNat) == (e.getAppArgs.reverse.map some)
        let bit := fun (y : UInt64) (b : Bool) => y == (if b then 1 else 0)
        let o := d46 et cb vbN.toUInt64 s1 x.toUInt64
        let hk := k46 et cb vbN.toUInt64 s1 x.toUInt64
        let hint := Cached.headHintC fe e
        let hOk := hk.toNat == hintCode hint &&
          (match hint with | .regular k => (g40 cb o 2).toNat == k | _ => true)
        let good := spOk && hOk && bit (i46 et cb vbN.toUInt64 s1 x.toUInt64) (Cached.isCtorAppC fe e) &&
          bit (u46 et cb vbN.toUInt64 s1 x.toUInt64) (Cached.unfoldableHeadC fe e) &&
          bit (e46 et cb vbN.toUInt64 s1 x.toUInt64) (Cached.etaCtorShapeC fe e)
        if good then ok := ok + 1 else bad := bad + 1
      -- natOpStoredF, findProj?, towerSlotsAllF
      if (n43 et cb vbN.toUInt64 i.toUInt64 == 1) == natOpStoredF fe n then ok := ok + 1 else bad := bad + 1
      for k in [0:5] do
        let q := p42 pt cb vbN.toUInt64 i.toUInt64 k.toUInt64
        let good := match fe.findProj? n k with
          | none => q == 0
          | some en => q != 0 && fieldsOk st.1 cb q (match fe.find? (projTableName n) with | some ci => ci | none => default) &&
              decE st.1 100000 (g40 cb q (8 + k).toUInt64).toNat == some en.body &&
              decL st.1 100000 (g40 cb q (8 + (g40 cb q 6).toNat + k).toUInt64).toNat == some en.fieldSort
        if good then ok := ok + 1 else bad := bad + 1
        if (t44 pt cb vbN.toUInt64 i.toUInt64 k.toUInt64 == 1) == fe.towerSlotsAllF n k then ok := ok + 1 else bad := bad + 1
      -- kind fields
      match fe.find? n with
      | some ci => if fieldsOk st.1 cb o ci then ok := ok + 1 else bad := bad + 1
      | none => pure ()
      -- constTyAt, three level lists
      for _ in [0:3] do
        let (us, r1) := genUs r; r := r1
        let (l, (s0, h0, n0)) := (encLs us).run st
        let ref := ((Cached.constTyAtM fe n n us).run {}).toOption.map (·.1)
        let refV := ((Cached.constValAtM fe n n us).run {}).toOption.map (·.1)
        let jn := if pick r 3 == 0 then nms[pick (nx r) nms.length]! else kN (pick (nx r) 4); r := nx (nx r)
        let refR := ((Cached.ruleRhsAtM fe n jn n jn us).run {}).toOption.map (·.1)
        for (R, rf) in [(c39 et cb vbN.toUInt64 s0 h0 n0 C i.toUInt64 l.toUInt64, ref),
            (c40 et cb vbN.toUInt64 s0 h0 n0 C i.toUInt64 l.toUInt64, refV),
            (c41 et cb vbN.toUInt64 s0 h0 n0 C i.toUInt64 (nms.idxOf jn).toUInt64 l.toUInt64, refR)] do
          let (g, u) := cmpRun s0 R rf
          if u then und := und + 1 else if g then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)

#eval diff 1500

end DiffEnv

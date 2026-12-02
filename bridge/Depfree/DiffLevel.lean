import Depfree.LevelEquiv
/-! DEPFREE M1 differential test (NOT a proof): `z1` against con-leche's `Level.isNeverZero` on every node of
arenas built from all levels up to depth 3 over params `u`, `v`. Test-only encoder (Lean side). -/
open ConLeche

/-- push `l`'s nodes (children first); returns the arena and `l`'s node index -/
def encL (nms : List Name) : Level → Buf → Buf × UInt64
  | .zero, a => (a ++ [0, 0, 0], (a.length / 3).toUInt64)
  | .param n, a => (a ++ [4, (nms.idxOf n).toUInt64, 0], (a.length / 3).toUInt64)
  | .succ l, a => let (a, i) := encL nms l a; (a ++ [1, i, 0], (a.length / 3).toUInt64)
  | .max l r, a => let (a, i) := encL nms l a; let (a, j) := encL nms r a; (a ++ [2, i, j], (a.length / 3).toUInt64)
  | .imax l r, a => let (a, i) := encL nms l a; let (a, j) := encL nms r a; (a ++ [3, i, j], (a.length / 3).toUInt64)

def nmU : Name := .str .anonymous "u"
def nmV : Name := .str .anonymous "v"
def lvls : Nat → List Level
  | 0 => [.zero, .param nmU, .param nmV]
  | d + 1 => let s := lvls d
    s ++ s.map .succ ++ (s.flatMap fun a => s.flatMap fun b => [.max a b, .imax a b])

def diff : Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0
  for l in lvls 2 do
    let (a, i) := encL [nmU, nmV] l []
    let r := z1 (a.length / 3 + 1) a bnew 0
    if bget r i == Depfree.enc l.isNeverZero then ok := ok + 1 else bad := bad + 1
  (ok, bad)
#eval diff
#print axioms Depfree.z1_sound

/-- `z2` against `allParamsDefined [u]` (q = [0]), and against `[u, v]` -/
def diff2 : Nat × Nat × Nat := Id.run do
  let mut ok := 0; let mut bad := 0; let mut und := 0
  for l in lvls 2 do
    let (a, i) := encL [nmU, nmV] l []
    for (q, ps) in [([0], [nmU]), ([0, 1], [nmU, nmV]), ([], [])] do
      let v := bget (z2 (a.length / 3 + 1) a q bnew 0) i
      if v == 2 then und := und + 1
      else if v == Depfree.enc (l.allParamsDefined ps) then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)
#eval diff2
#print axioms Depfree.z2_sound

/-- test-only decoder: node `i` of arena `a` -/
def decL (nms : List Name) (a : Buf) : Nat → Nat → Option Level
  | 0, _ => none
  | f + 1, i =>
    let w := fun j => (a.getD (3 * i + j) 0).toNat
    match w 0 with
    | 0 => some .zero
    | 1 => (decL nms a f (w 1)).map .succ
    | 2 => do pure (.max (← decL nms a f (w 1)) (← decL nms a f (w 2)))
    | 3 => do pure (.imax (← decL nms a f (w 1)) (← decL nms a f (w 2)))
    | 4 => nms[w 1]?.map .param
    | _ => none

/-- `z3` against `Level.subst` for three substitutions (vs preloaded into `d`) -/
def diff3 : Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let mut ok := 0; let mut bad := 0; let mut und := 0
  for l in lvls 2 do
    let (a, i) := encL nms l []
    for (ks, vs) in [([nmU], [Level.succ (.param nmV)]), ([nmU, nmV], [.zero, .max (.param nmU) .zero]), ([], [])] do
      -- preload vs into d
      let mut d : Buf := []; let mut vb : Buf := []
      for v in vs do
        let (d', j) := encL nms v d; d := d'; vb := vb ++ [j]
      let kb : Buf := ks.map fun n => (nms.idxOf n).toUInt64
      let (o, d') := z3 (a.length / 3 + 1) a kb vb bnew d (d.length / 3).toUInt64 0
      let r := bget o i
      if r == 18446744073709551615 then und := und + 1
      else if decL nms d' 1000 r.toNat == some (Level.subst ks vs l) then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)
#eval diff3
#print axioms Depfree.z3_sound

/-- `z6` against `Level.simplify` on depth ≤ 2, plus succ-heavy levels (`max`/`imax` of `succ` towers) -/
def lvlsS : List Level :=
  let tw := fun (n : Nat) (b : Level) => (List.range n).foldl (fun a _ => Level.succ a) b
  let bs := [Level.zero, .param nmU, .max (.param nmU) (.param nmV)]
  lvls 2 ++ (bs.flatMap fun a => bs.flatMap fun b => (List.range 4).flatMap fun i => (List.range 4).flatMap fun j =>
    [Level.max (tw i a) (tw j b), Level.imax (tw i a) (tw j b), Level.imax (tw i a) (.max (tw j b) (.param nmV))])

def diff6 : Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let mut ok := 0; let mut bad := 0; let mut und := 0
  for l in lvlsS do
    let (a, i) := encL nms l []
    let (o, d) := z6 (a.length / 3 + 1) a bnew bnew 0 0
    let r := bget o i
    if r == 18446744073709551615 then und := und + 1
    else if decL nms d 1000 r.toNat == some l.simplify then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)
#eval diff6
#print axioms Depfree.z6_sound

def noImax : Level → Bool
  | .imax _ _ => false
  | .succ a => noImax a
  | .max a b => noImax a && noImax b
  | _ => true

/-- `y8` against `Level.leqCore` on pairs of imax-free levels (depth ≤ 2, at most 300 of them), diffs -1/0/1,
fuel 10000 and 3. Counts: agree, differ, undetermined (U) while con-leche gave a verdict, both none. -/
def diff8 : Nat × Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let ls := ((lvls 2).filter noImax).take 300
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut nn := 0
  for l in ls do
    for r in ls do
      let (a, i) := encL nms l []
      let (a, j) := encL nms r a
      for d in [(-1 : Int), 0, 1] do
        for fu in [10000, 3] do
          let e : UInt64 := (9223372036854775808 + d).toNat.toUInt64
          let v := y8 100000 a [] 0 0 i j e (UInt64.ofNat fu) 0
          let c := Level.leqCore fu l r d
          if v == 18446744073709551615 then
            if c.isNone then nn := nn + 1 else und := und + 1
          else if c == some (v == 1) then ok := ok + 1 else bad := bad + 1
  (ok, bad, und, nn)
#eval diff8

/-- `y9` against `Level` equality (`decide (l = r)`), on all pairs of 600 levels of depth ≤ 2, both arena orders;
fuel 100000 and 3 (U expected when fuel runs out) -/
def diff9 : Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let ls := (lvls 2).take 600
  let mut ok := 0; let mut bad := 0; let mut und := 0
  for l in ls do
    for r in ls do
      let (a, i) := encL nms l []
      let (a, j) := encL nms r a
      for fu in [100000, 3] do
        let v := y9 fu a [] 0 i j
        if v == 18446744073709551615 then und := und + 1
        else if (v == 1) == decide (l = r) then ok := ok + 1 else bad := bad + 1
  (ok, bad, und)
#eval diff9

/-- `s11` against `simplify (subst [p] [v] l)`, v ∈ {zero, succ (param p)}, on all levels of depth ≤ 2 over u, v
(imax included), each encoded after a prefix level so the arena already holds other nodes; also checks that
the old arena is a prefix of the new one and the node count is consistent -/
def diff11 : Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let mut ok := 0; let mut bad := 0; let mut und := 0
  for l in lvls 2 do
    let (a, _) := encL nms (.max (.param nmV) (.succ .zero)) []
    let (a, i) := encL nms l a
    for (p, pn) in [((0 : UInt64), nmU), (1, nmV)] do
      for c in [(0 : UInt64), 1] do
        let v : Level := if c == 0 then .zero else .succ (.param pn)
        let (b, nb, y) := s11 a (a.length / 3).toUInt64 i p c
        if y == 18446744073709551615 then und := und + 1
        else if decL nms b 100 y.toNat == some (Level.simplify (l.subst [pn] [v])) && b.take a.length == a &&
            b.length == 3 * nb.toNat then ok := ok + 1
        else bad := bad + 1
  (ok, bad, und)
#eval diff11

/-- `y12` against con-leche's full `leqCore` (imax arms included): pairs of SIMPLIFIED levels (as `leq` calls it),
d ∈ {-1, 0, 1}, fuel 10000 and 3; plus `leq` itself (fuel `defaultFuel`, diff 0) -/
def diff12 (N : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let ls := ((lvls 2).map Level.simplify).eraseDups.take N
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut nn := 0
  for l in ls do
    for r in ls do
      let (a, i) := encL nms l []
      let (a, j) := encL nms r a
      for d in [(-1 : Int), 0, 1] do
        for fu in [10000, 3] do
          let e : UInt64 := (9223372036854775808 + d).toNat.toUInt64
          let v := y12 100000 a (a.length / 3).toUInt64 [] 0 0 i j e (UInt64.ofNat fu) 0
          let c := Level.leqCore fu l r d
          if v == 18446744073709551615 then
            if c.isNone then nn := nn + 1 else und := und + 1
          else if c == some (v == 1) then ok := ok + 1 else bad := bad + 1
  (ok, bad, und, nn)
#eval diff12 120

/-- `q17` against con-leche's `isEquiv`: all pairs of the first N levels of depth ≤ 2 (imax included, NOT
pre-simplified: `isEquiv` simplifies), both nodes in one arena -/
def diff17 (N : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let nms := [nmU, nmV]
  let ls := (lvls 2).take N
  let mut ok := 0; let mut bad := 0; let mut und := 0; let mut nn := 0
  for l in ls do
    for r in ls do
      let (a, i) := encL nms l []
      let (a, j) := encL nms r a
      let v := q17 a (a.length / 3).toUInt64 i j
      let c := Level.isEquiv l r
      if v == 18446744073709551615 then
        if c.isNone then nn := nn + 1 else und := und + 1
      else if c == some (v == 1) then ok := ok + 1 else bad := bad + 1
  (ok, bad, und, nn)
#eval diff17 200

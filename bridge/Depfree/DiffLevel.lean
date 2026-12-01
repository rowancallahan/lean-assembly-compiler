import Depfree.LevelArena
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

import Depfree.Intern
/-! DEPFREE M3a test (NOT a proof): `y31`/`w31` against an association list, random keys, small home range
(many collisions). Run from bridge/: `lake env lean Depfree/DiffHTab.lean`. -/

def nx (r : Nat) : Nat := (r * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- (agree, differ, give-up) over `ops` random insert-or-lookup operations on a table with `c` home slots, `N` slots -/
def runH (ops c N seed : Nat) : Nat × Nat × Nat := Id.run do
  let mut ht : Buf := List.replicate (4 * N) 0
  let mut al : List ((UInt64 × UInt64 × UInt64) × UInt64) := []
  let mut r := seed; let mut ok := 0; let mut bad := 0; let mut gu := 0
  for _ in [0:ops] do
    r := nx r
    let k := ((r / 7 % 5).toUInt64, (r / 41 % 7).toUInt64, (r / 301 % 6).toUInt64)
    let v := (r / 9999 % 1000).toUInt64
    let j := y31 N ht k.1 k.2.1 k.2.2 (h31 c.toUInt64 k.1 k.2.1 k.2.2)
    if j == 18446744073709551615 then gu := gu + 1; continue
    let occ := bget ht (4 * j) != 0
    let ref := al.lookup k
    if occ then
      if ref == some (bget ht (4 * j + 3)) then ok := ok + 1 else bad := bad + 1
    else
      if ref == none then ok := ok + 1 else bad := bad + 1
      ht := w31 ht j k.1 k.2.1 k.2.2 v; al := (k, v) :: al
  (ok, bad, gu)

#eval runH 400 16 400 1
#eval runH 2000 64 300 7
#eval runH 2000 256 256 3

/-- `m32` interning: (distinct triples, nodes made, triple/id mismatches, give-ups) -/
def runM (ops c N seed : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let mut s : Buf := []; let mut ht : Buf := List.replicate (4 * N) 0; let mut na : UInt64 := 0
  let mut seen : List ((UInt64 × UInt64 × UInt64) × UInt64) := []
  let mut r := seed; let mut bad := 0; let mut gu := 0
  for _ in [0:ops] do
    r := nx r
    let k : UInt64 × UInt64 × UInt64 := ((r / 7 % 6).toUInt64, (r / 41 % 5).toUInt64, (r / 301 % 5).toUInt64)
    let (s', ht', na', v) := m32 s ht na c.toUInt64 k.1 k.2.1 k.2.2
    if v == 18446744073709551615 then gu := gu + 1; continue
    s := s'; ht := ht'; na := na'
    match seen.lookup k with
    | some v0 => if v0 != v then bad := bad + 1
    | none => seen := (k, v) :: seen
    if (bget s (3 * v), bget s (3 * v + 1), bget s (3 * v + 2)) != k then bad := bad + 1
  (seen.length, na.toNat, bad, gu)

#eval runM 3000 64 300 5
#eval runM 3000 128 128 11

import Depfree.NatBig
/-! DEPFREE M4 test (NOT a proof): the bignum ops of NatBig.lean against Lean's `Nat`, on random numbers of up to
`w` limbs (with random high zero limbs, since the representation is not normalized).
Run: `lake env lean Depfree/NatBigDiff.lean`. -/
open Depfree.NatBig

def nx (r : Nat) : Nat := (r * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `k` limbs of `v`, little-endian (pads with zero limbs) -/
def toLimbs : Nat → Nat → Buf
  | 0, _ => []
  | k + 1, v => (v % 4294967296).toUInt64 :: toLimbs k (v / 4294967296)

/-- a random number below 2^(32·k), from `k` generator steps -/
def rnd (k seed : Nat) : Nat × Nat := Id.run do
  let mut r := seed; let mut v := 0
  for _ in [0:k] do
    r := nx r; v := v * 4294967296 + r / 2 ^ 20 % 4294967296
  (v, r)

/-- (agree, differ, give-up) over `ops` rounds, 6 checks per round (add sub mul beq ble, and beq x x) -/
def runN (ops w fuel seed : Nat) : Nat × Nat × Nat := Id.run do
  let mut r := seed; let mut ok := 0; let mut bad := 0; let mut gu := 0
  for _ in [0:ops] do
    r := nx r; let ka := r / 3 % (w + 1)
    r := nx r; let kb := r / 3 % (w + 1)
    r := nx r; let pa := r / 3 % 3
    r := nx r; let pb := r / 3 % 3
    let (x, r1) := rnd ka r; let (y, r2) := rnd kb r1; r := r2
    let a := toLimbs (ka + pa) x; let b := toLimbs (kb + pb) y
    for (z, want) in [(n51 a b, x + y), (n53 a b, x - y), (n53 b a, y - x), (n58 fuel a b 0, x * y)] do
      if z.2 != 1 then gu := gu + 1
      else if val z.1 == want && z.1.all (· < 4294967296) then ok := ok + 1 else bad := bad + 1
    for (z, want) in [(n55 a b, x == y), (n56 a b, decide (x ≤ y)), (n55 a a, true),
        (n56 b a, decide (y ≤ x))] do
      if z == 2 then gu := gu + 1
      else if z == (if want then 1 else 0) then ok := ok + 1 else bad := bad + 1
  (ok, bad, gu)

#eval runN 2000 8 1000 1          -- small numbers (0–8 limbs), ample fuel
#eval runN 300 40 1000 7          -- up to 40 limbs (1280 bits)
#eval runN 300 40 30 11           -- short fuel: give-ups, never a wrong answer

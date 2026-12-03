import Depfree.NatBigMul
import Depfree.NatBigDiv
import Depfree.NatBigBits
import Depfree.NatBigShift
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

/-- (agree, differ, give-up) over `ops` rounds, 14 checks per round (add, sub both ways, mul, land, lor, xor, divmod, shiftL,
shiftR, beq, ble both ways, beq x x); `fuel` is the fuel of the two non-tail recursions (`n58` mul, `n59` divmod) -/
def runN (ops w fuel seed : Nat) : Nat × Nat × Nat := Id.run do
  let mut r := seed; let mut ok := 0; let mut bad := 0; let mut gu := 0
  for _ in [0:ops] do
    r := nx r; let ka := r / 3 % (w + 1)
    r := nx r; let kb := r / 3 % (w + 1)
    r := nx r; let pa := r / 3 % 3
    r := nx r; let pb := r / 3 % 3
    let (x, r1) := rnd ka r; let (y, r2) := rnd kb r1; r := r2
    let a := toLimbs (ka + pa) x; let b := toLimbs (kb + pb) y
    for (z, want) in [(n51 a b, x + y), (n53 a b, x - y), (n53 b a, y - x), (n58 fuel a b 0, x * y),
        (n66 a b 0, x &&& y), (n66 a b 1, x ||| y), (n66 a b 2, x ^^^ y)] do
      if z.2 != 1 then gu := gu + 1
      else if val z.1 == want && z.1.all (· < 4294967296) then ok := ok + 1 else bad := bad + 1
    -- divmod: depth ≤ bits of `a` + 1; `y = 0` is a give-up by fuel, so keep its fuel small. Only for `a` of ≤ 4 limbs
    -- (the interpreter on `List` buffers is quadratic per add, and `2b` grows by a limb per level).
    let dm := if ka + pa ≤ 4 then n59 (if y == 0 then 8 else min fuel (32 * (ka + pa) + 2)) a b (n56 b a) else (bnew, bnew, 0)
    if dm.2.2 != 1 then gu := gu + 1
    else if val dm.1 == x / y && val dm.2.1 == x % y && dm.1.all (· < 4294967296) && dm.2.1.all (· < 4294967296) then
      ok := ok + 1
    else bad := bad + 1
    -- shifts by a random amount below 200 bits (shiftR is a divmod: small `a` only)
    r := nx r; let sh := r / 5 % 200
    for (z, want) in [(n69 a sh.toUInt64, x <<< sh), (if ka + pa ≤ 4 then n70 a sh.toUInt64 else (bnew, 0), x >>> sh)] do
      if z.2 != 1 then gu := gu + 1
      else if val z.1 == want && z.1.all (· < 4294967296) then ok := ok + 1 else bad := bad + 1
    for (z, want) in [(n55 a b, x == y), (n56 a b, decide (x ≤ y)), (n55 a a, true),
        (n56 b a, decide (y ≤ x))] do
      if z == 2 then gu := gu + 1
      else if z == (if want then 1 else 0) then ok := ok + 1 else bad := bad + 1
  (ok, bad, gu)

#eval runN 400 6 1000 1           -- small numbers (0–6 limbs), ample fuel
#eval runN 100 40 1000 7          -- up to 40 limbs (1280 bits)
#eval runN 100 40 30 11           -- short fuel: give-ups, never a wrong answer

#print axioms add_ok
#print axioms sub_ok
#print axioms beq_ok
#print axioms ble_ok
#print axioms mul_ok
#print axioms divmod_ok
#print axioms land_ok
#print axioms lor_ok
#print axioms xor_ok
#print axioms shiftL_ok
#print axioms shiftR_ok

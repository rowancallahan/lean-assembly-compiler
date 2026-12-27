import Nano.Main.Prelude
/- NAT-TRIAL, step 2: the user's program, with Lean's own unlimited `Nat`: sum and product (without the zeros) of the input bytes, a comparison of
the two, all printed as bytes. NatProg.nano is the same program by hand in nano. -/
namespace NatProg

/-- the product skips a zero byte -/
def skip (p b : Nat) : Nat := if b = 0 then p else p * b

def go : Nat → List UInt8 → UInt64 → Nat → Nat → Nat × Nat
  | 0, _, _, a, p => (a, p)
  | n + 1, x, i, a, p => go n x (i + 1) (a + (rd x i).toNat) (skip p (rd x i).toNat)

/-- the k-th byte (k a power of 256) -/
def byte (n k : Nat) : UInt64 := (n / k % 256).toUInt64

def m (x : List UInt8) : List UInt8 :=
  let (a, p) := go x.length x 0 0 1
  let c : Nat := if a < p then 1 + 0 else 0 + 0
  let o := put [] c.toUInt64
  let o := put (put (put (put o (byte a (2^56))) (byte a (2^48))) (byte a (2^40))) (byte a (2^32))
  let o := put (put (put (put o (byte a (2^24))) (byte a (2^16))) (byte a (2^8))) (byte a 1)
  let o := put (put (put (put o (byte p (2^56))) (byte p (2^48))) (byte p (2^40))) (byte p (2^32))
  put (put (put (put o (byte p (2^24))) (byte p (2^16))) (byte p (2^8))) (byte p 1)
end NatProg
#eval NatProg.m [2, 3, 4]
#eval NatProg.m (List.replicate 16 16)   -- the product is 2^64: Lean prints its low 8 bytes, 0; nano stops

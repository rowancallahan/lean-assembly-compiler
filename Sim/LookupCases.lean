/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: random capability spaces, as bytes and as kernel states.
-/
import SEL4.Entry
import Bytes.Lookup

/-! For each case the port's `resolveAddressBits` says what the program on bytes must give. -/

namespace Sim
open SEL4 Capability

def numSlots : Nat := 32
def caseSize : Nat := 16 + 32 + 32 * numSlots

/-- The slot at position `p` of the bytes is the object at this address. -/
def slotAddress (p : Word) : Word := p + 16 + 0x100000

structure Rng where
  s : UInt64

def Rng.next (g : Rng) (n : UInt64) : UInt64 × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33) % n, ⟨s⟩)

abbrev Gen := StateM Rng
def pick (n : UInt64) : Gen UInt64 := fun g => g.next n

/-- kind, pointer, radix bits + 256 * guard bits, guard -/
def randomCap : Gen (List Word) := do
  let kind ← if (← pick 100) < 75 then pure 5 else pick 5
  let slot ← pick (if (← pick 20) = 0 then 80 else 24)
  let radix ← pick 4
  let guardBits ← pick (if (← pick 30) = 0 then 65 else 5)
  let guard ← pick (if (← pick 4) = 0 then 3 else 1)
  return [kind, 48 + 32 * slot, radix + 256 * guardBits, guard]

def randomCase : Gen (List Word) := do
  let mut capptr : Word := 0
  for _ in List.range 8 do
    if (← pick 2) = 0 then capptr := capptr ||| (1 <<< (← pick 64))
  let bits := (← pick 64) + 1
  let mut ws := [capptr, bits]
  for _ in List.range (numSlots + 1) do ws := ws ++ (← randomCap)
  return ws

def toCap : List Word → Capability
  | [5, p, rg, guard] => CNodeCap ⟨slotAddress p⟩ (rg &&& 255).toNat guard (rg >>> 8).toNat
  | _ => NullCap

def chunks4 : List Word → List (List Word)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: chunks4 rest
  | _ => []

instance : Inhabited Capability := ⟨NullCap⟩

/-- What the port says. -/
def portAnswer (ws : List Word) : List Word :=
  match ws with
  | capptr :: bits :: rest =>
    let caps := (chunks4 rest).map toCap
    let run : Kernel (Except LookupFailure (PPtr .CTE × Nat)) := do
      -- the root is a slot too, at position 16: then `cnodes_in` of Proofs/LookupBytes.lean holds for this state
      (List.range (numSlots + 1)).forM fun i =>
        placeNewObject (slotAddress (16 + 32 * i.toUInt64)) (.KOCTE ⟨caps[i]!, nullMDBNode⟩)
      (resolveAddressBits caps.head! ⟨capptr⟩ bits.toNat).run
    match run.run emptyState with
    | .ok (.ok (slot, left), _) => [0, slot.fromPPtr - slotAddress 0, left.toUInt64, 0]
    | .ok (.error e, _) => let l := msgFromLookupFailure e; l ++ List.replicate (4 - l.length) 0
    | .error e => if e = "All CNodes must resolve bits" then [9, 0, 0, 0] else [10, 0, 0, 0]
  | _ => []

def bytes (ws : List Word) : List UInt8 := ws.flatMap fun (w : Word) => (List.range 8).map fun (i : Nat) => ((w : Word) >>> (8 * i.toUInt64)).toUInt8

def lookupCases (n : Nat) : List (List Word) :=
  ((List.range n).mapM fun _ => randomCase).run ⟨2026⟩ |>.1

end Sim

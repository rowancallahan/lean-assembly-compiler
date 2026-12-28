/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Kernel/CSpace.lhs
-/
import SEL4.Object.TCB

namespace SEL4
open Capability

/-- Differences: `assert (levelBits /= 0)` and `bitsLeft == 0` are `if _h : ..`, so that Lean sees that `bits` gets
smaller; `Int` is `Nat` (as in Isabelle), and Haskell never looks at the differences that could be negative. -/
def resolveAddressBits (nodeCap : Capability) (capptr : CPtr) (bits : Nat) :
    KernelF LookupFailure (PPtr .CTE × Nat) := do
  match nodeCap with
  | CNodeCap capCNodePtr radixBits capCNodeGuard guardBits =>
    let levelBits := radixBits + guardBits
    if _h : levelBits = 0 then withoutFailure (fail "All CNodes must resolve bits") else
    let offset := shiftR capptr.fromCPtr (bits - levelBits) &&& mask radixBits
    let slot := locateSlotCNode capCNodePtr offset
    let guard := shiftR capptr.fromCPtr (bits - guardBits) &&& mask guardBits
    if ¬ (guardBits ≤ bits ∧ guard = capCNodeGuard) then throwF (.GuardMismatch bits capCNodeGuard guardBits) else
    if levelBits > bits then throwF (.DepthMismatch bits levelBits) else
    let bitsLeft := bits - levelBits
    if _h' : bitsLeft = 0 then return (slot, 0) else
    let nextCap ← withoutFailure (getSlotCap slot)
    match nextCap with
    | CNodeCap .. => resolveAddressBits nextCap capptr bitsLeft
    | _ => return (slot, bitsLeft)
  | _ => throwF .InvalidRoot
termination_by bits

def lookupSlotForThread (thread : PPtr .TCB) (capptr : CPtr) : KernelF LookupFailure (PPtr .CTE) := do
  let threadRoot ← withoutFailure (getSlotCap (getThreadCSpaceRoot thread))
  let (s, _) ← resolveAddressBits threadRoot capptr wordBits
  return s

def lookupCapAndSlot (thread : PPtr .TCB) (cPtr : CPtr) : KernelF LookupFailure (Capability × PPtr .CTE) := do
  let slot ← lookupSlotForThread thread cPtr
  let cap ← withoutFailure (getSlotCap slot)
  return (cap, slot)

def lookupCap (thread : PPtr .TCB) (cPtr : CPtr) : KernelF LookupFailure Capability := do
  return (← lookupCapAndSlot thread cPtr).1

def lookupSlotForCNodeOp (isSource : Bool) (root : Capability) (capptr : CPtr) (depth : Nat) :
    KernelF SyscallError (PPtr .CTE) := do
  match root with
  | CNodeCap .. =>
    rangeCheck depth 1 wordBits
    lookupErrorOnFailure isSource do
      match ← resolveAddressBits root capptr depth with
      | (slot, 0) => return slot
      | (_, bitsLeft) => throwF (.DepthMismatch bitsLeft 0)
  | _ => throwF (.FailedLookup isSource .InvalidRoot)

end SEL4

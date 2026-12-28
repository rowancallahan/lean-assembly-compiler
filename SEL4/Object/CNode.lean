/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/CNode.lhs (slots, insert, move; deletion is in Object/Finalise.lean)
-/
import SEL4.Model.Failures

namespace SEL4
open Capability

def getCTE (slot : PPtr .CTE) : Kernel CTE := getObject slot
def setCTE (slot : PPtr .CTE) (cte : CTE) : Kernel Unit := setObject slot cte

def updateCap (slot : PPtr .CTE) (newCap : Capability) : Kernel Unit := do
  let cte ← getCTE slot
  setCTE slot { cte with cteCap := newCap }

def getSlotCap (slot : PPtr .CTE) : Kernel Capability := do return (← getCTE slot).cteCap

def updateMDB (slot : PPtr .CTE) (f : MDBNode → MDBNode) : Kernel Unit := do
  if slot = nullPointer then return
  let cte ← getCTE slot
  setCTE slot { cte with cteMDBNode := f cte.cteMDBNode }

def locateSlotBasic (cnode : Word) (offset : Word) : PPtr .CTE := ⟨cnode + shiftL 1 cteSizeBits * offset⟩
def locateSlotTCB (tcb : PPtr .TCB) (offset : Word) : PPtr .CTE := locateSlotBasic tcb.fromPPtr offset
/-- Without the assertion on the ghost state gsCNodes. -/
def locateSlotCNode (cnode : PPtr .CTE) (offset : Word) : PPtr .CTE := locateSlotBasic cnode.fromPPtr offset

/-- Object/ObjectType.lhs. -/
def isCapRevocable (newCap : Capability) (srcCap : Capability) : Bool :=
  match newCap, srcCap with
  | EndpointCap _ b .., EndpointCap _ b' .. => b != b'
  | NotificationCap _ b .., NotificationCap _ b' .. => b != b'
  | EndpointCap .., _ => true
  | NotificationCap .., _ => true
  | _, _ => false

def cteInsert (newCap : Capability) (srcSlot : PPtr .CTE) (destSlot : PPtr .CTE) : Kernel Unit := do
  let srcCTE ← getCTE srcSlot
  let newCapIsRevocable := isCapRevocable newCap srcCTE.cteCap
  let newMDB := { srcCTE.cteMDBNode with
    mdbPrev := srcSlot, mdbRevocable := newCapIsRevocable, mdbFirstBadged := newCapIsRevocable }
  let oldCTE ← getCTE destSlot
  kassert (isNullCap oldCTE.cteCap) "cteInsert to non-empty destination"
  kassert (oldCTE.cteMDBNode.mdbPrev == nullPointer && oldCTE.cteMDBNode.mdbNext == nullPointer)
    "cteInsert: mdb entry must be empty"
  updateCap destSlot newCap
  updateMDB destSlot fun _ => newMDB
  updateMDB srcSlot ({ · with mdbNext := destSlot })
  updateMDB newMDB.mdbNext ({ · with mdbPrev := destSlot })

def insertInitCap (slot : PPtr .CTE) (cap : Capability) : Kernel Unit := do
  let oldCTE ← getCTE slot
  kassert (isNullCap oldCTE.cteCap) "insertInitCap: slot must be empty"
  kassert (!isNullCap cap) "insertInitCap: cannot insert null"
  updateCap slot cap
  updateMDB slot fun _ => { nullMDBNode with mdbRevocable := true, mdbFirstBadged := true }

def setupReplyMaster (thread : PPtr .TCB) : Kernel Unit := do
  let slot := locateSlotTCB thread tcbReplySlot
  let oldCTE ← getCTE slot
  if isNullCap oldCTE.cteCap then
    setCTE slot ⟨ReplyCap thread true true, { nullMDBNode with mdbRevocable := true, mdbFirstBadged := true }⟩

end SEL4

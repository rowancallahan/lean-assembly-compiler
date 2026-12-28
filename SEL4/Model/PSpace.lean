/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Model/PSpace.lhs, Object/Instances.lhs
-/
import SEL4.Model.StateData

/-! Haskell finds an object with `lookupAround2` (the last key at or below the pointer) and then demands that the key
is the pointer, except for a CTE inside a TCB. The same result comes from an exact lookup, and for a CTE from a second
one at the start of its 1024-byte block. Left out: `sizeCheck` (the next object is far enough away). -/

namespace SEL4

def alignCheck (x : Word) (n : Nat) : Bool := x &&& mask n == 0

class PSpaceStorable (o : Obj) (α : outParam Type) where
  loadObject : Word → PSpace → Option α
  updateObject : Word → α → PSpace → Option PSpace

export PSpaceStorable (loadObject updateObject)

def PSpace.insert (ps : PSpace) (p : Word) (ko : KernelObject) : PSpace := ⟨ps.psMap.insert p ko⟩

def lookupTCB (p : Word) (ps : PSpace) : Option TCB :=
  match ps.psMap[p]? with
  | some (.KOTCB t) => if alignCheck p tcbBlockSizeBits then some t else none
  | _ => none

def lookupEndpoint (p : Word) (ps : PSpace) : Option Endpoint :=
  match ps.psMap[p]? with
  | some (.KOEndpoint e) => if alignCheck p epSizeBits then some e else none
  | _ => none

def lookupNotification (p : Word) (ps : PSpace) : Option Notification :=
  match ps.psMap[p]? with
  | some (.KONotification n) => if alignCheck p ntfnSizeBits then some n else none
  | _ => none

instance : PSpaceStorable .TCB TCB where
  loadObject := lookupTCB
  updateObject p t ps := (lookupTCB p ps).map fun _ => ps.insert p (.KOTCB t)

instance : PSpaceStorable .Endpoint Endpoint where
  loadObject := lookupEndpoint
  updateObject p e ps := (lookupEndpoint p ps).map fun _ => ps.insert p (.KOEndpoint e)

instance : PSpaceStorable .Notification Notification where
  loadObject := lookupNotification
  updateObject p n ps := (lookupNotification p ps).map fun _ => ps.insert p (.KONotification n)

/-- Start of the TCB that would hold the CTE at `p`. -/
def tcbOfSlot (p : Word) : Word := p &&& ~~~ mask tcbBlockSizeBits

def getTcbSlot (off : Word) (t : TCB) : Option CTE :=
  if off == shiftL tcbCTableSlot cteSizeBits then some t.tcbCTable
  else if off == shiftL tcbReplySlot cteSizeBits then some t.tcbReply
  else if off == shiftL tcbCallerSlot cteSizeBits then some t.tcbCaller
  else none

def setTcbSlot (off : Word) (c : CTE) (t : TCB) : Option TCB :=
  if off == shiftL tcbCTableSlot cteSizeBits then some { t with tcbCTable := c }
  else if off == shiftL tcbReplySlot cteSizeBits then some { t with tcbReply := c }
  else if off == shiftL tcbCallerSlot cteSizeBits then some { t with tcbCaller := c }
  else none

def loadCTE (p : Word) (ps : PSpace) : Option CTE :=
  match ps.psMap[p]? with
  | some (.KOCTE c) => if alignCheck p cteSizeBits then some c else none
  | _ => (lookupTCB (tcbOfSlot p) ps).bind (getTcbSlot (p - tcbOfSlot p))

def updateCTE (p : Word) (c : CTE) (ps : PSpace) : Option PSpace :=
  match ps.psMap[p]? with
  | some (.KOCTE _) => if alignCheck p cteSizeBits then some (ps.insert p (.KOCTE c)) else none
  | _ => (lookupTCB (tcbOfSlot p) ps).bind fun t =>
      (setTcbSlot (p - tcbOfSlot p) c t).map fun t => ps.insert (tcbOfSlot p) (.KOTCB t)

instance : PSpaceStorable .CTE CTE where
  loadObject := loadCTE
  updateObject := updateCTE

def getObject {o : Obj} {α : Type} [PSpaceStorable o α] (ptr : PPtr o) : Kernel α := fun s =>
  match loadObject o ptr.fromPPtr s.ksPSpace with
  | some a => .ok (a, s)
  | none => .error "getObject: no such object"

def setObject {o : Obj} {α : Type} [PSpaceStorable o α] (ptr : PPtr o) (a : α) : Kernel Unit := fun s =>
  match updateObject o ptr.fromPPtr a s.ksPSpace with
  | some ps => .ok ((), { s with ksPSpace := ps })
  | none => .error "setObject: no such object"

/-- `placeNewObject'` for start-up; the check that no object lies inside the new one is only on its address. -/
def placeNewObject (ptr : Word) (ko : KernelObject) : Kernel Unit := do
  kassert (alignCheck ptr (objBitsKO ko)) "placeNewObject: alignment"
  kassert (!(← gets fun s => s.ksPSpace.psMap.contains ptr)) "placeNewObject: address in use"
  modify fun s => { s with ksPSpace := s.ksPSpace.insert ptr ko }

end SEL4

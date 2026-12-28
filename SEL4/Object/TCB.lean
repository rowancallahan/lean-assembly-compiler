/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/TCB.lhs (without invocations of a thread capability)
-/
import SEL4.Object.CNode

/-! No virtual memory, so no thread has an IPC buffer: `lookupIPCBuffer` is always Nothing in Haskell's words. A message
is then at most the four message registers, and carries no capabilities. -/

namespace SEL4

def threadGet {α : Type} (f : TCB → α) (tptr : PPtr .TCB) : Kernel α := do return f (← getObject tptr)

def threadSet (f : TCB → TCB) (tptr : PPtr .TCB) : Kernel Unit := do
  let tcb ← getObject tptr
  setObject tptr (f tcb)

def asUser {α : Type} (tptr : PPtr .TCB) (f : UserMonad α) : Kernel α := do
  let uc ← threadGet (·.tcbContext) tptr
  let (a, uc') := f.run uc
  threadSet ({ · with tcbContext := uc' }) tptr
  return a

def setMessageInfo (thread : PPtr .TCB) (info : MessageInfo) : Kernel Unit :=
  asUser thread (setRegister msgInfoRegister (wordFromMessageInfo info))

def getMessageInfo (thread : PPtr .TCB) : Kernel MessageInfo := do
  return messageInfoFromWord (← asUser thread (getRegister msgInfoRegister))

def setRegisters (rs : List (Register × Word)) : UserMonad Unit := rs.forM fun (r, w) => setRegister r w

def setMRs (thread : PPtr .TCB) (messageData : List Word) : Kernel Word := do
  asUser thread (setRegisters (msgRegisters.zip messageData))
  return (min messageData.length msgRegisters.length).toUInt64

def getMRs (thread : PPtr .TCB) (info : MessageInfo) : Kernel (List Word) := do
  let hardwareMRValues ← asUser thread (msgRegisters.mapM getRegister)
  return hardwareMRValues.take info.msgLength.toNat

def copyMRs (sender : PPtr .TCB) (receiver : PPtr .TCB) (n : Word) : Kernel Word := do
  let hardwareMRs := msgRegisters.take n.toNat
  hardwareMRs.forM fun r => do
    let w ← asUser sender (getRegister r)
    asUser receiver (setRegister r w)
  return min n hardwareMRs.length.toUInt64

def getThreadCSpaceRoot (thread : PPtr .TCB) : PPtr .CTE := locateSlotTCB thread tcbCTableSlot
def getThreadReplySlot (thread : PPtr .TCB) : PPtr .CTE := locateSlotTCB thread tcbReplySlot
def getThreadCallerSlot (thread : PPtr .TCB) : PPtr .CTE := locateSlotTCB thread tcbCallerSlot

end SEL4

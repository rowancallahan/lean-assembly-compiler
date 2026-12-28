/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Kernel/Thread.lhs (message transfer), API/Faults.lhs
-/
import SEL4.Object.Finalise
import SEL4.Kernel.CSpace

/-! No IPC buffer (see Object/TCB.lean), so `transferCaps` only clears the two capability fields of the message info,
and the sender's extra capabilities are the empty list. -/

namespace SEL4

def makeFaultMessage (fault : Fault) (thread : PPtr .TCB) : Kernel (Word × List Word) := do
  match fault with
  | .CapFault cptr rp lf =>
    let pc ← asUser thread getRestartPC
    return (1, pc :: cptr.fromCPtr :: rp.toUInt64 :: msgFromLookupFailure lf)
  | .UnknownSyscallException n =>
    let msg ← asUser thread (syscallMessage.mapM getRegister)
    return (2, msg ++ [n])
  | .UserException exception code =>
    let msg ← asUser thread (exceptionMessage.mapM getRegister)
    return (3, msg ++ [exception, code])

/-- Without `sanitiseRegister`, which on RISC-V is the identity on these registers. -/
def handleFaultReply (fault : Fault) (thread : PPtr .TCB) (label : Word) (msg : List Word) : Kernel Bool := do
  match fault with
  | .CapFault .. => return true
  | .UnknownSyscallException _ =>
    asUser thread (setRegisters (syscallMessage.zip msg))
    return label == 0
  | .UserException .. =>
    asUser thread (setRegisters (exceptionMessage.zip msg))
    return label == 0

def doNormalTransfer (sender : PPtr .TCB) (badge : Word) (receiver : PPtr .TCB) : Kernel Unit := do
  let tag ← getMessageInfo sender
  let msgTransferred ← copyMRs sender receiver tag.msgLength
  setMessageInfo receiver { tag with msgLength := msgTransferred, msgExtraCaps := 0, msgCapsUnwrapped := 0 }
  asUser receiver (setRegister badgeRegister badge)

def doFaultTransfer (fault : Fault) (badge : Word) (sender : PPtr .TCB) (receiver : PPtr .TCB) : Kernel Unit := do
  let (faultLabel, faultMsg) ← makeFaultMessage fault sender
  let sent ← setMRs receiver faultMsg
  setMessageInfo receiver { msgLength := sent, msgExtraCaps := 0, msgCapsUnwrapped := 0, msgLabel := faultLabel }
  asUser receiver (setRegister badgeRegister badge)

/-- Haskell also passes the endpoint and `canGrant`: both are only used for extra capabilities. -/
def doIPCTransfer (sender : PPtr .TCB) (badge : Word) (receiver : PPtr .TCB) : Kernel Unit := do
  let fault ← threadGet (·.tcbFault) sender
  match fault with
  | none => doNormalTransfer sender badge receiver
  | some f => doFaultTransfer f badge sender receiver

def doReplyTransfer (sender : PPtr .TCB) (receiver : PPtr .TCB) (slot : PPtr .CTE) : Kernel Unit := do
  let state ← getThreadState receiver
  kassert (isReply state) "Reply transfer to a thread that isn't listening"
  let mdbNode := (← getCTE slot).cteMDBNode
  kassert (mdbNode.mdbPrev != nullPointer && mdbNode.mdbNext == nullPointer)
    "doReplyTransfer: ReplyCap not at end of MDB chain"
  let parentCap ← getSlotCap mdbNode.mdbPrev
  kassert (isReplyMaster parentCap) "doReplyTransfer: ReplyCap parent not reply master"
  let fault ← threadGet (·.tcbFault) receiver
  match fault with
  | none =>
    doIPCTransfer sender 0 receiver
    cteDeleteOne slot
    setThreadState .Running receiver
    possibleSwitchTo receiver
  | some f =>
    cteDeleteOne slot
    let tag ← getMessageInfo sender
    let mrs ← getMRs sender tag
    let restart ← handleFaultReply f receiver tag.msgLabel mrs
    threadSet ({ · with tcbFault := none }) receiver
    if restart then
      setThreadState .Restart receiver
      possibleSwitchTo receiver
    else setThreadState .Inactive receiver

end SEL4

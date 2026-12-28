/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/{CNode,ObjectType,Endpoint,Notification,TCB}.lhs (deletion of a capability, cancellation)
-/
import SEL4.Kernel.Sched

/-! In Haskell these functions are spread over five modules that import each other. -/

namespace SEL4
open Capability

def getEndpoint (epptr : PPtr .Endpoint) : Kernel Endpoint := getObject epptr
def setEndpoint (epptr : PPtr .Endpoint) (ep : Endpoint) : Kernel Unit := setObject epptr ep
def getNotification (ntfnPtr : PPtr .Notification) : Kernel Notification := getObject ntfnPtr
def setNotification (ntfnPtr : PPtr .Notification) (ntfn : Notification) : Kernel Unit := setObject ntfnPtr ntfn

def sendQueue : List (PPtr .TCB) → Endpoint
  | [] => .IdleEP
  | q => .SendEP q
def recvQueue : List (PPtr .TCB) → Endpoint
  | [] => .IdleEP
  | q => .RecvEP q

/-! Endpoint.lhs, Notification.lhs -/

def restartAll (queue : List (PPtr .TCB)) : Kernel Unit := do
  queue.forM fun t => do
    setThreadState .Restart t
    tcbSchedEnqueue t
  rescheduleRequired

def cancelAllIPC (epptr : PPtr .Endpoint) : Kernel Unit := do
  let ep ← getEndpoint epptr
  match ep with
  | .IdleEP => pure ()
  | _ =>
    setEndpoint epptr .IdleEP
    restartAll ep.epQueue

def cancelAllSignals (ntfnPtr : PPtr .Notification) : Kernel Unit := do
  let ntfn ← getNotification ntfnPtr
  match ntfn.ntfnObj with
  | .WaitingNtfn queue =>
    setNotification ntfnPtr { ntfn with ntfnObj := .IdleNtfn }
    restartAll queue
  | _ => pure ()

def unbindMaybeNotification (ntfnPtr : PPtr .Notification) : Kernel Unit := do
  let ntfn ← getNotification ntfnPtr
  match ntfn.ntfnBoundTCB with
  | some t =>
    setNotification ntfnPtr { ntfn with ntfnBoundTCB := none }
    threadSet ({ · with tcbBoundNotification := none }) t
  | none => pure ()

def bindNotification (tcb : PPtr .TCB) (ntfnPtr : PPtr .Notification) : Kernel Unit := do
  let ntfn ← getNotification ntfnPtr
  setNotification ntfnPtr { ntfn with ntfnBoundTCB := some tcb }
  threadSet ({ · with tcbBoundNotification := some ntfnPtr }) tcb

/-! ObjectType.lhs -/

/-- `finaliseCap cap final True`: only for capabilities whose deletion ends at once. -/
def finaliseCapFast (cap : Capability) (final : Bool) : Kernel Unit := do
  match cap with
  | EndpointCap ptr .. => if final then cancelAllIPC ptr
  | NotificationCap ptr .. =>
    if final then
      unbindMaybeNotification ptr
      cancelAllSignals ptr
  | ReplyCap .. | NullCap => pure ()
  | _ => fail "finaliseCap: failed to finalise immediately."

def sameObjectAs (a : Capability) (b : Capability) : Bool :=
  match a, b with
  | EndpointCap p .., EndpointCap q .. => p == q
  | NotificationCap p .., NotificationCap q .. => p == q
  | CNodeCap p n .., CNodeCap q m .. => p == q && n == m
  | ThreadCap p, ThreadCap q => p == q
  | ReplyCap p .., ReplyCap q .. => p == q
  | _, _ => false

/-! CNode.lhs -/

def isFinalCapability (cte : CTE) : Kernel Bool := do
  let mdb := cte.cteMDBNode
  let prevIsSameObject ←
    if mdb.mdbPrev = nullPointer then pure false
    else do return sameObjectAs (← getCTE mdb.mdbPrev).cteCap cte.cteCap
  if prevIsSameObject then return false
  if mdb.mdbNext = nullPointer then return true
  let next ← getCTE mdb.mdbNext
  return !sameObjectAs cte.cteCap next.cteCap

/-- `emptySlot slot NullCap`. -/
def emptySlot (slot : PPtr .CTE) : Kernel Unit := do
  let newCTE ← getCTE slot
  if isNullCap newCTE.cteCap then return
  let mdbNode := newCTE.cteMDBNode
  updateMDB mdbNode.mdbPrev ({ · with mdbNext := mdbNode.mdbNext })
  updateMDB mdbNode.mdbNext fun mdb =>
    { mdb with mdbPrev := mdbNode.mdbPrev, mdbFirstBadged := mdb.mdbFirstBadged || mdbNode.mdbFirstBadged }
  updateCap slot NullCap
  updateMDB slot fun _ => nullMDBNode

def cteDeleteOne (slot : PPtr .CTE) : Kernel Unit := do
  let cte ← getCTE slot
  if isNullCap cte.cteCap then return
  let final ← isFinalCapability cte
  finaliseCapFast cte.cteCap final
  emptySlot slot

/-! TCB.lhs -/

def setupCallerCap (sender : PPtr .TCB) (receiver : PPtr .TCB) (canGrant : Bool) : Kernel Unit := do
  setThreadState .BlockedOnReply sender
  let replySlot := getThreadReplySlot sender
  let masterCTE ← getCTE replySlot
  kassert (match masterCTE.cteCap with | ReplyCap t true _ => t == sender | _ => false)
    "Sender must have a valid reply master cap"
  kassert (masterCTE.cteMDBNode.mdbNext == nullPointer) "Sender must not already have reply cap issued"
  let callerSlot := getThreadCallerSlot receiver
  let callerCap ← getSlotCap callerSlot
  kassert (isNullCap callerCap) "Caller cap must not already exist"
  cteInsert (ReplyCap sender false canGrant) replySlot callerSlot

def deleteCallerCap (receiver : PPtr .TCB) : Kernel Unit := do
  let callerSlot := getThreadCallerSlot receiver
  let callerCap ← getSlotCap callerSlot
  kassert (isReplyCap callerCap || isNullCap callerCap) "Caller cap must be a reply cap"
  cteDeleteOne callerSlot

/-! Endpoint.lhs, Notification.lhs -/

def replyIPCCancel (tptr : PPtr .TCB) : Kernel Unit := do
  threadSet ({ · with tcbFault := none }) tptr
  let callerCap := (← getCTE (getThreadReplySlot tptr)).cteMDBNode.mdbNext
  if callerCap ≠ nullPointer then cteDeleteOne callerCap

def blockedIPCCancel (epptr : PPtr .Endpoint) (tptr : PPtr .TCB) : Kernel Unit := do
  let ep ← getEndpoint epptr
  match ep with
  | .IdleEP => fail "blockedIPCCancel: endpoint must not be idle"
  | .SendEP q => setEndpoint epptr (sendQueue (q.erase tptr))
  | .RecvEP q => setEndpoint epptr (recvQueue (q.erase tptr))
  setThreadState .Inactive tptr

def cancelSignal (threadPtr : PPtr .TCB) (ntfnPtr : PPtr .Notification) : Kernel Unit := do
  let ntfn ← getNotification ntfnPtr
  match ntfn.ntfnObj with
  | .WaitingNtfn q =>
    let ntfn' := match q.erase threadPtr with | [] => .IdleNtfn | queue' => .WaitingNtfn queue'
    setNotification ntfnPtr { ntfn with ntfnObj := ntfn' }
  | _ => fail "cancelSignal: notification object must be waiting"
  setThreadState .Inactive threadPtr

def cancelIPC (tptr : PPtr .TCB) : Kernel Unit := do
  let state ← getThreadState tptr
  match state with
  | .BlockedOnSend epptr .. => blockedIPCCancel epptr tptr
  | .BlockedOnReceive epptr _ => blockedIPCCancel epptr tptr
  | .BlockedOnNotification ntfnPtr => cancelSignal tptr ntfnPtr
  | .BlockedOnReply => replyIPCCancel tptr
  | _ => pure ()

end SEL4

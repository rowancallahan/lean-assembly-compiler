/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/ObjectType.lhs, API/Invocation.lhs
-/
import SEL4.Kernel.FaultHandler

namespace SEL4
open Capability

inductive Invocation where
  | InvokeEndpoint (ep : PPtr .Endpoint) (badge : Word) (canGrant : Bool) (canGrantReply : Bool)
  | InvokeNotification (ntfn : PPtr .Notification) (badge : Word)
  | InvokeReply (thread : PPtr .TCB) (slot : PPtr .CTE)
deriving DecidableEq, Repr

/-- Invocations of a thread or a CNode capability are left out; the kernel stops at them. -/
def decodeInvocation (slot : PPtr .CTE) (cap : Capability) : KernelF SyscallError Invocation := do
  match cap with
  | EndpointCap ep badge true _ canGrant canGrantReply => return .InvokeEndpoint ep badge canGrant canGrantReply
  | NotificationCap ntfn badge true _ => return .InvokeNotification ntfn badge
  | ReplyCap thread false _ => return .InvokeReply thread slot
  | ThreadCap _ => withoutFailure (fail "left out: invocation of a thread capability")
  | CNodeCap .. => withoutFailure (fail "left out: invocation of a CNode capability")
  | _ => throwF (.InvalidCapability 0)

def performInvocation (block : Bool) (call : Bool) (invocation : Invocation) : Kernel (List Word) := do
  match invocation with
  | .InvokeEndpoint ep badge canGrant canGrantReply =>
    let thread ← getCurThread
    sendIPC block call badge canGrant canGrantReply thread ep
  | .InvokeNotification ep badge => sendSignal ep badge
  | .InvokeReply thread slot =>
    let sender ← getCurThread
    doReplyTransfer sender thread slot
  return []

end SEL4

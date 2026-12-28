/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Kernel/FaultHandler.lhs
-/
import SEL4.Object.Endpoint

namespace SEL4
open Capability

def sendFaultIPC (tptr : PPtr .TCB) (fault : Fault) : KernelF Fault Unit := do
  let handlerCPtr ← withoutFailure (threadGet (·.tcbFaultHandler) tptr)
  let handlerCap ← capFaultOnFailure handlerCPtr false (lookupCap tptr handlerCPtr)
  match handlerCap with
  | EndpointCap ptr badge true _ canGrant canGrantReply =>
    if canGrant || canGrantReply then withoutFailure do
      threadSet ({ · with tcbFault := some fault }) tptr
      sendIPC true true badge canGrant true tptr ptr
    else throwF (.CapFault handlerCPtr false (.MissingCapability 0))
  | _ => throwF (.CapFault handlerCPtr false (.MissingCapability 0))

/-- Haskell also prints a debug message. -/
def handleDoubleFault (tptr : PPtr .TCB) : Kernel Unit := setThreadState .Inactive tptr

def handleFault (tptr : PPtr .TCB) (ex : Fault) : Kernel Unit :=
  catchFailure (sendFaultIPC tptr ex) fun _ => handleDoubleFault tptr

end SEL4

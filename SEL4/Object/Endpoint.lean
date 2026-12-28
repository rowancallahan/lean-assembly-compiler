/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/Endpoint.lhs
-/
import SEL4.Object.Notification

namespace SEL4
open Capability

def sendIPC (blocking : Bool) (call : Bool) (badge : Word) (canGrant : Bool) (canGrantReply : Bool)
    (thread : PPtr .TCB) (epptr : PPtr .Endpoint) : Kernel Unit := do
  let ep ← getEndpoint epptr
  match ep with
  | .IdleEP =>
    if blocking then
      setThreadState (.BlockedOnSend epptr badge canGrant canGrantReply call) thread
      setEndpoint epptr (.SendEP [thread])
  | .SendEP queue =>
    if blocking then
      setThreadState (.BlockedOnSend epptr badge canGrant canGrantReply call) thread
      setEndpoint epptr (.SendEP (queue ++ [thread]))
  | .RecvEP (dest :: queue) =>
    setEndpoint epptr (recvQueue queue)
    let recvState ← getThreadState dest
    match recvState with
    | .BlockedOnReceive _ receiverCanGrant =>
      doIPCTransfer thread badge dest
      setThreadState .Running dest
      possibleSwitchTo dest
      if call then
        if canGrant || canGrantReply then setupCallerCap thread dest receiverCanGrant
        else setThreadState .Inactive thread
    | _ => fail "TCB in receive endpoint queue must be blocked on receive"
  | .RecvEP [] => fail "Receive endpoint queue must not be empty"

/-- The first lines of Haskell's `receiveIPC`: the bound notification, if it has a signal waiting. -/
def activeBoundNotification (thread : PPtr .TCB) : Kernel (Option (PPtr .Notification)) := do
  let ntfnPtr ← threadGet (·.tcbBoundNotification) thread
  match ntfnPtr with
  | none => return none
  | some p =>
    let ntfn ← getNotification p
    match ntfn.ntfnObj with
    | .ActiveNtfn _ => return some p
    | _ => return none

def receiveIPC (thread : PPtr .TCB) (cap : Capability) (isBlocking : Bool) : Kernel Unit := do
  match cap with
  | EndpointCap epptr _ _ _ recvCanGrant _ =>
    let ep ← getEndpoint epptr
    let active ← activeBoundNotification thread
    match active with
    | some p => completeSignal p thread
    | none =>
      match ep with
      | .IdleEP =>
        if isBlocking then
          setThreadState (.BlockedOnReceive epptr recvCanGrant) thread
          setEndpoint epptr (.RecvEP [thread])
        else doNBRecvFailedTransfer thread
      | .RecvEP queue =>
        if isBlocking then
          setThreadState (.BlockedOnReceive epptr recvCanGrant) thread
          setEndpoint epptr (.RecvEP (queue ++ [thread]))
        else doNBRecvFailedTransfer thread
      | .SendEP (sender :: queue) =>
        setEndpoint epptr (sendQueue queue)
        let senderState ← getThreadState sender
        match senderState with
        | .BlockedOnSend _ badge canGrant canGrantReply call =>
          doIPCTransfer sender badge thread
          if call then
            if canGrant || canGrantReply then setupCallerCap sender thread recvCanGrant
            else setThreadState .Inactive sender
          else
            setThreadState .Running sender
            possibleSwitchTo sender
        | _ => fail "TCB in send endpoint queue must be blocked on send"
      | .SendEP [] => fail "Send endpoint queue must not be empty"
  | _ => fail "receiveIPC: invalid cap"

def replyFromKernel (thread : PPtr .TCB) (reply : Word × List Word) : Kernel Unit := do
  asUser thread (setRegister badgeRegister 0)
  let len ← setMRs thread reply.2
  setMessageInfo thread { msgLength := len, msgExtraCaps := 0, msgCapsUnwrapped := 0, msgLabel := reply.1 }

end SEL4

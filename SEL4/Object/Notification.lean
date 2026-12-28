/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/Notification.lhs
-/
import SEL4.Kernel.Transfer

namespace SEL4

def sendSignal (ntfnPtr : PPtr .Notification) (badge : Word) : Kernel Unit := do
  let nTFN ← getNotification ntfnPtr
  match nTFN.ntfnObj, nTFN.ntfnBoundTCB with
  | .IdleNtfn, some tcb =>
    let state ← getThreadState tcb
    if isReceive state then
      cancelIPC tcb
      setThreadState .Running tcb
      asUser tcb (setRegister badgeRegister badge)
      possibleSwitchTo tcb
    else setNotification ntfnPtr { nTFN with ntfnObj := .ActiveNtfn badge }
  | .IdleNtfn, none => setNotification ntfnPtr { nTFN with ntfnObj := .ActiveNtfn badge }
  | .WaitingNtfn (dest :: queue), _ =>
    setNotification ntfnPtr { nTFN with ntfnObj := match queue with | [] => .IdleNtfn | _ => .WaitingNtfn queue }
    setThreadState .Running dest
    asUser dest (setRegister badgeRegister badge)
    possibleSwitchTo dest
  | .WaitingNtfn [], _ => fail "WaitingNtfn Notification must have non-empty queue"
  | .ActiveNtfn badge', _ => setNotification ntfnPtr { nTFN with ntfnObj := .ActiveNtfn (badge ||| badge') }

def doNBRecvFailedTransfer (thread : PPtr .TCB) : Kernel Unit := asUser thread (setRegister badgeRegister 0)

def receiveSignal (thread : PPtr .TCB) (ntfnPtr : PPtr .Notification) (isBlocking : Bool) : Kernel Unit := do
  let ntfn ← getNotification ntfnPtr
  let wait (queue : List (PPtr .TCB)) : Kernel Unit := do
    if isBlocking then
      setThreadState (.BlockedOnNotification ntfnPtr) thread
      setNotification ntfnPtr { ntfn with ntfnObj := .WaitingNtfn (queue ++ [thread]) }
    else doNBRecvFailedTransfer thread
  match ntfn.ntfnObj with
  | .IdleNtfn => wait []
  | .WaitingNtfn queue => wait queue
  | .ActiveNtfn badge =>
    asUser thread (setRegister badgeRegister badge)
    setNotification ntfnPtr { ntfn with ntfnObj := .IdleNtfn }

def completeSignal (ntfnPtr : PPtr .Notification) (tcb : PPtr .TCB) : Kernel Unit := do
  let ntfn ← getNotification ntfnPtr
  match ntfn.ntfnObj with
  | .ActiveNtfn badge =>
    asUser tcb (setRegister badgeRegister badge)
    setNotification ntfnPtr { ntfn with ntfnObj := .IdleNtfn }
  | _ => fail "tried to complete signal with inactive notification object"

end SEL4

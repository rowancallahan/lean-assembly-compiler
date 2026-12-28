/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/API/Syscall.lhs, SEL4.lhs (callKernel)
-/
import SEL4.Object.ObjectType

namespace SEL4
open Capability

inductive Syscall where
  | SysCall | SysReplyRecv | SysSend | SysNBSend | SysRecv | SysReply | SysYield | SysNBRecv
deriving DecidableEq, Repr

/-- `Interrupt` is the timer's tick and nothing else. Left out: VMFaultEvent, HypervisorEvent. -/
inductive Event where
  | SyscallEvent (call : Syscall)
  | UnknownSyscall (n : Word)
  | UserLevelFault (w1 : Word) (w2 : Word)
  | Interrupt
deriving DecidableEq, Repr

def handleInvocation (isCall : Bool) (isBlocking : Bool) : Kernel Unit := do
  let thread ← getCurThread
  let ptr : CPtr := ⟨← asUser thread (getRegister capRegister)⟩
  syscall
    (capFaultOnFailure ptr false (lookupCapAndSlot thread ptr))
    (fun fault => do if isBlocking then handleFault thread fault)
    (fun (cap, slot) => decodeInvocation slot cap)
    (fun err => do if isCall then replyFromKernel thread (msgFromSyscallError err))
    (fun oper => do
      setThreadState .Restart thread
      let reply ← performInvocation isBlocking isCall oper
      let state ← getThreadState thread
      match state with
      | .Restart =>
        if isCall then replyFromKernel thread (0, reply)
        setThreadState .Running thread
      | _ => pure ())

def handleReply : Kernel Unit := do
  let thread ← getCurThread
  let callerSlot := getThreadCallerSlot thread
  let callerCap ← getSlotCap callerSlot
  match callerCap with
  | ReplyCap caller false _ =>
    kassert (caller != thread) "handleReply: caller must not be the current thread"
    doReplyTransfer thread caller callerSlot
  | NullCap => pure ()
  | _ => fail "handleReply: invalid caller cap"

def handleRecv (isBlocking : Bool) : Kernel Unit := do
  let thread ← getCurThread
  let epCPtr : CPtr := ⟨← asUser thread (getRegister capRegister)⟩
  catchFailure
    (capFaultOnFailure epCPtr true do
      let epCap ← lookupCap thread epCPtr
      match epCap with
      | EndpointCap _ _ _ true _ _ => withoutFailure do
        deleteCallerCap thread
        receiveIPC thread epCap isBlocking
      | NotificationCap ntfnPtr _ _ true =>
        let ntfn ← withoutFailure (getNotification ntfnPtr)
        if ntfn.ntfnBoundTCB = some thread ∨ ntfn.ntfnBoundTCB = none then
          withoutFailure (receiveSignal thread ntfnPtr isBlocking)
        else throwF (.MissingCapability 0)
      | _ => throwF (.MissingCapability 0))
    (handleFault thread)

def handleYield : Kernel Unit := do
  let thread ← getCurThread
  tcbSchedDequeue thread
  tcbSchedAppend thread
  rescheduleRequired

def handleEvent (event : Event) : Kernel Unit := do
  match event with
  | .SyscallEvent call =>
    match call with
    | .SysSend => handleInvocation false true
    | .SysNBSend => handleInvocation false false
    | .SysCall => handleInvocation true true
    | .SysRecv => handleRecv true
    | .SysReply => handleReply
    | .SysReplyRecv =>
      handleReply
      handleRecv true
    | .SysYield => handleYield
    | .SysNBRecv => handleRecv false
  | .Interrupt => timerTick
  | .UnknownSyscall n =>
    let thread ← getCurThread
    handleFault thread (.UnknownSyscallException n)
  | .UserLevelFault w1 w2 =>
    let thread ← getCurThread
    handleFault thread (.UserException (w1 &&& mask 32) (w2 &&& mask 28))

def callKernel (ev : Event) : Kernel Unit := do
  handleEvent ev
  schedule
  activateThread

end SEL4

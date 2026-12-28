/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: stands for Kernel/Init.lhs (start-up) and for the C kernel's trap entry.
-/
import SEL4.API.Syscall

/-! Two fixed systems, built from the port's own operations, and the kernel's entry point. Used by the simulator and by
the kernel on QEMU. Addresses of kernel objects are only keys of `psMap`. -/

namespace SEL4
open Capability Register

def emptyState : KernelState where
  ksPSpace := ⟨∅⟩
  ksCurDomain := 0
  ksReadyQueues := ∅
  ksReadyQueuesL1Bitmap := ∅
  ksReadyQueuesL2Bitmap := ∅
  ksCurThread := ⟨0x10000⟩
  ksIdleThread := ⟨0x10000⟩
  ksSchedulerAction := .ResumeCurrentThread

/-- TCB `i` is at 0x10000 + i * 0x400; its program starts at `userBase` + i * 0x400. TCB 0 is the idle thread. -/
def tcbAt (i : Nat) : PPtr .TCB := ⟨0x10000 + i.toUInt64 * 0x400⟩
def userBase : Word := 0x80400000
def codeAt (i : Nat) : Word := userBase + i.toUInt64 * 0x400

def makeCNode (ptr : Word) (bits : Nat) : Kernel Unit :=
  (List.range (2 ^ bits)).forM fun i => placeNewObject (ptr + i.toUInt64 * 32) (.KOCTE defaultCTE)

def slotAt (cnode : Word) (i : Nat) : PPtr .CTE := ⟨cnode + i.toUInt64 * 32⟩

/-- What TCBConfigure, SetPriority, WriteRegisters and Resume would do. -/
def startThread (i : Nat) (prio : Priority) (croot : Capability) (faultHandler : CPtr) : Kernel Unit := do
  placeNewObject (tcbAt i).fromPPtr
    (.KOTCB { defaultTCB with tcbPriority := prio, tcbFaultHandler := faultHandler })
  if croot ≠ NullCap then insertInitCap (getThreadCSpaceRoot (tcbAt i)) croot
  setupReplyMaster (tcbAt i)
  asUser (tcbAt i) (setRegister FaultIP (codeAt i))
  setThreadState .Restart (tcbAt i)
  tcbSchedAppend (tcbAt i)

def startIdle : Kernel Unit :=
  placeNewObject (tcbAt 0).fromPPtr
    (.KOTCB { defaultTCB with tcbState := .IdleThreadState, tcbContext := (setNextPC (codeAt 0)).run newContext |>.2 })

/-- Server (1), two clients (2, 3) and a fault handler (4). Client 3 has a CSpace of two levels. -/
def buildIpc : Kernel Unit := do
  startIdle
  let ep : PPtr .Endpoint := ⟨0x30000⟩
  let faultEP : PPtr .Endpoint := ⟨0x30010⟩
  let ntfn : PPtr .Notification := ⟨0x30020⟩
  placeNewObject ep.fromPPtr (.KOEndpoint .IdleEP)
  placeNewObject faultEP.fromPPtr (.KOEndpoint .IdleEP)
  placeNewObject ntfn.fromPPtr (.KONotification ⟨.IdleNtfn, none⟩)
  [0x20000, 0x21000, 0x22000, 0x23000, 0x24000].forM fun c => makeCNode c 4
  let oneLevel (c : Word) : Capability := CNodeCap ⟨c⟩ 4 0 60
  insertInitCap (slotAt 0x20000 1) (EndpointCap ep 0 false true false false)
  insertInitCap (slotAt 0x21000 1) (EndpointCap ep 11 true false false true)
  insertInitCap (slotAt 0x21000 2) (NotificationCap ntfn 5 true false)
  insertInitCap (slotAt 0x21000 4) (EndpointCap faultEP 9 true false false true)
  insertInitCap (slotAt 0x22000 1) (CNodeCap ⟨0x23000⟩ 4 0 0)
  insertInitCap (slotAt 0x23000 2) (EndpointCap ep 22 true false false true)
  insertInitCap (slotAt 0x23000 3) (NotificationCap ntfn 0 false true)
  insertInitCap (slotAt 0x24000 1) (EndpointCap faultEP 0 false true false false)
  startThread 1 120 (oneLevel 0x20000) ⟨0⟩
  startThread 2 100 (oneLevel 0x21000) ⟨4⟩
  startThread 3 100 (CNodeCap ⟨0x22000⟩ 4 0 56) ⟨0⟩
  startThread 4 90 (oneLevel 0x24000) ⟨0⟩

/-- Three threads that never call the kernel: only the timer switches them. -/
def buildSpin : Kernel Unit := do
  startIdle
  startThread 1 100 NullCap ⟨0⟩
  startThread 2 100 NullCap ⟨0⟩
  startThread 3 100 NullCap ⟨0⟩

def startSystem (build : Kernel Unit) : Except String KernelState := do
  let run : Kernel Unit := do
    build
    setSchedulerAction .ChooseNewThread
    schedule
    activateThread
  return (← run.run emptyState).2

/-! The interface to the trap entry (qemu/glue.c). -/

@[export sel4_start]
def sel4Start (system : Word) : Except String KernelState := startSystem (if system = 0 then buildIpc else buildSpin)

/-- seL4's numbers: -1 .. -8, in the order of `Syscall`. -/
def syscallFromWord (w : Word) : Option Syscall :=
  if 0 - w - 1 < 8 then
    [Syscall.SysCall, .SysReplyRecv, .SysSend, .SysNBSend, .SysRecv, .SysReply, .SysYield, .SysNBRecv][(0 - w - 1).toNat]?
  else none

/-- kind 0: ecall with number `w`; 1: timer; else: fault with cause `w` -/
def eventFromTrap (kind : Word) (w : Word) : Event :=
  if kind = 0 then
    match syscallFromWord w with
    | some c => .SyscallEvent c
    | none => .UnknownSyscall w
  else if kind = 1 then .Interrupt
  else .UserLevelFault w 0

def saveContext (regs : UserContext) : Kernel Unit := do
  asUser (← getCurThread) (set regs)

/-- One run of the kernel: the registers at the trap belong to the current thread. -/
def kernelEntry (regs : UserContext) (ev : Event) : Kernel Unit := do
  saveContext regs
  callKernel ev

@[export sel4_entry]
def sel4Entry (s : KernelState) (kind : Word) (w : Word) (regs : Array Word) : Except String KernelState :=
  if h : regs.size = numRegisters then do
    return (← (kernelEntry ⟨⟨regs, h⟩⟩ (eventFromTrap kind w)).run s).2
  else throw "sel4Entry: number of registers"

@[export sel4_current]
def sel4Current (s : KernelState) : Word := s.ksCurThread.fromPPtr

@[export sel4_registers]
def sel4Registers (s : KernelState) : Array Word :=
  match lookupTCB s.ksCurThread.fromPPtr s.ksPSpace with
  | some t => t.tcbContext.fromUC.toArray
  | none => #[]

end SEL4

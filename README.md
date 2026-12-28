<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A slice of seL4 in Lean

An experiment, not a kernel to use: a part of seL4's executable Haskell model, ported by hand to Lean 4.
It asks two questions: does such a port run on (emulated) hardware, and how hard are the proofs?

**Credits and licence.** seL4, its Haskell model, its specification and its proofs are the work of the seL4 project:
Copyright 2014 General Dynamics C4 Systems; Copyright 2020 Data61, CSIRO (ABN 41 687 119 230); Copyright 2022-2026
Proofcraft Pty Ltd. Licence: GPL-2.0-only (`LICENSE`). Ported from <https://github.com/seL4/l4v> at commit
`3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f` (2026-12-19). This port is GPL-2.0-only as well. It is not made or endorsed by
the seL4 project, and nothing that is proved about seL4 is proved about this port.

## Files

| Lean | from (`l4v/spec/haskell/src/`) |
|---|---|
| `SEL4/Machine/RegisterSet.lean` | `SEL4/Machine/RegisterSet.lhs`, `SEL4/Machine/RegisterSet/RISCV64.hs` |
| `SEL4/API/Types.lean` | `SEL4/API/Types.lhs`, `SEL4/Config.lhs` |
| `SEL4/API/Failures.lean` | `SEL4/API/Failures.lhs` |
| `SEL4/Object/Structures.lean` | `SEL4/Object/Structures.lhs` |
| `SEL4/Model/StateData.lean` | `SEL4/Model/StateData.lhs` |
| `SEL4/Model/PSpace.lean` | `SEL4/Model/PSpace.lhs`, `SEL4/Object/Instances.lhs` |
| `SEL4/Model/Failures.lean` | `SEL4/Model/Failures.lhs`, `SEL4/Model/Syscall.lhs` |
| `SEL4/Object/CNode.lean` | `SEL4/Object/CNode.lhs` (slots, insert) |
| `SEL4/Object/TCB.lean` | `SEL4/Object/TCB.lhs` (registers, messages) |
| `SEL4/Kernel/Sched.lean` | `SEL4/Kernel/Thread.lhs` (thread states, ready queues, scheduler) |
| `SEL4/Object/Finalise.lean` | deletion and cancellation from `CNode`, `ObjectType`, `Endpoint`, `Notification`, `TCB` (`SEL4/Object/*.lhs`) |
| `SEL4/Kernel/CSpace.lean` | `SEL4/Kernel/CSpace.lhs` |
| `SEL4/Kernel/Transfer.lean` | `SEL4/Kernel/Thread.lhs` (message transfer), `SEL4/API/Faults.lhs` |
| `SEL4/Object/Notification.lean`, `Endpoint.lean` | the same names, `.lhs` |
| `SEL4/Kernel/FaultHandler.lean` | `SEL4/Kernel/FaultHandler.lhs` |
| `SEL4/Object/ObjectType.lean` | `SEL4/Object/ObjectType.lhs` (decode, perform), `SEL4/API/Invocation.lhs` |
| `SEL4/API/Syscall.lean` | `SEL4/API/Syscall.lhs`, `SEL4.lhs` (`callKernel`) |
| `Abstract/Structures.lean` | `l4v/spec/abstract/`: `CapRights_A`, `Structures_A`, `ExceptionTypes_A`, `KHeap_A`, `CSpaceAcc_A` (`.thy`) |
| `Abstract/CSpace.lean` | `l4v/spec/abstract/CSpace_A.thy` |
| `Abstract/Ipc.lean` | `l4v/spec/abstract/`: `KHeap_A`, `TcbAcc_A`, `Tcb_A`, `Ipc_A` (`.thy`) |
| `Proofs/Lookup.lean` | statement after `rab_corres'`, `lookupSlotForThread_corres` (`l4v/proof/refine/CSpace1_R.thy`); own proof |
| `Proofs/StateRelation.lean` | relations after `l4v/proof/refine/StateRelation.thy` |
| `Proofs/Enqueue.lean`, `SendIpc.lean` | statements after `tcbSchedEnqueue_corres` (`TcbAcc_R.thy`), `sendIPC_corres` (`Ipc_R.thy`); own proofs |
| `Proofs/EndpointInv.lean` | after `sym_refs`, `valid_ep` in `l4v/proof/invariant-abstract/`; own statement and proof |
| `Proofs/Monad.lean`, `Proofs/Wp.lean` | not ported |
| `Bytes/Lookup.lean`, `Bytes/LookupRecords.lean` | `SEL4/Kernel/CSpace.lhs` (`resolveAddressBits`), on bytes |
| `Proofs/LookupBytes.lean` | the same function; own statement and proof |
| `SEL4/Entry.lean`, `Sim/`, `SimMain.lean`, `Bytes/Prelude.lean`, `qemu/`, `nano/` | not ported: two fixed systems, the entry point, the simulator, the QEMU part, the use of nano |

Names and structure are Haskell's. What differs is said at the place: `PPtr .TCB` for `PPtr TCB`; `kassert` for `assert`;
an object is found by its exact address; three functions got an `if h : ..`; modules that import each other were cut anew.

## On QEMU

`qemu/build.sh` makes programs for `qemu-system-riscv64 -machine virt -bios none`: the kernel in machine mode, the threads in user
mode (they can only touch the 64 KiB with all programs; not separated from each other, for there is no virtual memory).

* **The port itself runs, through Lean's own C output** (`lake build` writes it). Lean's runtime is replaced by
  `qemu/rt.c` (memory with free lists, reference counts, closures, arrays; no big numbers); the few functions of
  Lean's library that are used are compiled from the toolchain's source. `qemu/start.S` and `qemu/glue.c`: start-up,
  trap entry, registers, trace. None of this is proved.
* `ipc`: the clients, server and fault handler; the trace is, byte for byte, the simulator's.
* `spin`: three threads that never call the kernel; the timer interrupts them, they take turns. QEMU prints the registers at
  each trap; the simulator, given the same registers, says the same.
* `lookup`: **capability lookup alone, written on bytes in nano's subset** (`Bytes/Lookup.lean`), compiled by nano (a verified
  compiler, cloned as a tool by `nano/clone.sh`, not part of this port). It answers like the port on 400 random capability spaces.

## Proved

Details, sizes and an estimate for the whole: `PROOFS.md`. All with the axioms propext, Classical.choice, Quot.sound; `test.sh` checks this.

1. `Refine.resolve_address_bits_corres`, `lookup_slot_for_thread_corres`: the port's capability lookup gives the abstract specification's result, errors included.
2. `SEL4.sendIPC_inv`, `receiveIPC_inv`: they keep "a thread waits on an endpoint iff it is in that endpoint's queue".
3. `Refine.tcbSchedEnqueue_corres`, `send_ipc_corres`: the linked ready queue refines a list; `sendIPC` refines `send_ipc` (except calls
   that meet a waiting receiver, and senders with a fault: there the abstract function here is undefined and the theorem says nothing).
4. `BytesLookup.lookup_bytes_eq`: the lookup on bytes that nano compiles gives the port's answer, for inputs that describe a kernel state.

**Not proved:** everything else, in particular the whole system call, the scheduler's choice, reply and revocation, that these states are
reached from start-up (only tested, `simtest check`), Lean's compiler, `qemu/`, and `Bytes/LookupRecords.lean` (only tested).

What nano would need to compile the port itself: `FEATURES.md`.

## What is there

Capability lookup in CSpaces of several levels with guards; endpoints with send, receive, call, reply and the one-use
reply capability (with its derivation links); notifications, also bound ones; faults sent as messages to a fault handler;
256 priorities with the two-level bitmap, linked ready queues, round robin by yield and by timer; the eight system calls.

## What is left out

* Virtual memory, and with it IPC buffers: a message is at most 4 words, and no capabilities are passed in messages.
* Untyped memory and retype: the objects are made once at start-up by `SEL4/Entry.lean`.
* Interrupts, except the timer's tick, which calls `timerTick` directly.
* **Invocations of thread and CNode capabilities** (configure, suspend, copy, mint, revoke, delete, ..): the port stops with
  an error text if a thread tries one. So revocation, the hardest part of seL4's capability code, is not here.
* Domains (there is one), FPU, SMP, MCS, hypervisor.
* The Haskell model's assertions about its ghost state, and `sizeCheck`.

## Run

    ./test.sh                          # builds, compares the traces (needs Lean 4.35.0-rc3,
                                       # riscv64-linux-gnu-gcc, qemu-system-riscv64; clones nano)
    .lake/build/bin/simtest ipc        # the simulator's trace

`Testing/ipc.expected`: two clients, a server and a fault handler. `K kind number -> thread pc a0 .. a5 t0` is one run of the
kernel and what runs next; `U` is a character printed by a thread. It shows calls and replies (21 becomes 42, 33 becomes
66), badges, a CSpace of two levels, a call on an empty slot (label 2: invalid capability), a call on an address that does not
resolve (the fault handler gets the message: label 1, the pc, 0x51, 4 = guard mismatch), a signal, and at the end the idle
thread. Not exercised by it: NBSend, Reply, NBRecv, bound notifications, cancellation.

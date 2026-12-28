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
| `SEL4/Entry.lean`, `Sim/`, `SimMain.lean` | not ported: two fixed systems, the entry point, the simulator |

Names and structure are Haskell's. What differs is said at the place: `PPtr .TCB` for `PPtr TCB`; `kassert` for `assert`;
an object is found by its exact address; three functions got an `if h : ..`; modules that import each other were cut anew.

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

    ./test.sh                          # builds, compares the traces (needs Lean 4.35.0-rc3)
    .lake/build/bin/simtest ipc        # the simulator's trace

`Testing/ipc.expected`: two clients, a server and a fault handler. `K kind number -> thread pc a0 .. a5 t0` is one run of the
kernel and what runs next; `U` is a character printed by a thread. It shows calls and replies (21 becomes 42, 33 becomes
66), badges, a CSpace of two levels, a call on an empty slot (label 2: invalid capability), a call on an address that does not
resolve (the fault handler gets the message: label 1, the pc, 0x51, 4 = guard mismatch), a signal, and at the end the idle
thread. Not exercised by it: NBSend, Reply, NBRecv, bound notifications, cancellation.

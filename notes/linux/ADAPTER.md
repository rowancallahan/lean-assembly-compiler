<!-- SPDX-License-Identifier: GPL-2.0-only -->
**How hard is the smallest version: easy if the programs are rebuilt (a few hundred lines of C and a small musl patch, no kernel change); running unchanged Linux binaries needs three kernel changes, one of them to page tables that have a proof.**

# A Linux adapter for LeanBox: the map
Details, tables and commands: `DETAILS.md`. The experiment: `try/`. Nothing here is built in LeanBox or proved.

## What was found
1. **No unchanged static Linux ELF runs today, whatever the adapter does.**
   * The usual ones are linked at 0x400000 and that is not mapped. A process sees only 0x80000000 (code, 2 MiB), 0x81000000, 0x82000000, 0x88000000 (`boxtables`).
   * Static-PIE does not help: its data must follow its code, and nothing writable is near the code area.
   * libc sets the FS base with `arch_prctl`. In ring 3 nobody can: FSGSBASE is off, and `ring.S` loads `fs` with base 0 at every entry, also after each timer interrupt.
   * `syscall` is a fault and the process is stopped.
2. **Patching `syscall` into `int 0x80` is wrong.** `int 0x80` goes to the kernel, which reads the Linux number as its own: Linux `write` (1) is LeanBox "read a block".
3. **glibc programs need `cpuid`, Go needs `rdtsc`.** Both are faults in LeanBox (`cpuid` only on some processors, among them model 0x8E; not in QEMU, so QEMU tests would not show it). Tried: with `cpuid` a fault, static glibc programs crash and musl runs.
4. **strace does not show the whole table.** Without a vDSO, `time` and `clock_gettime` become real calls, and an error path asked for `dup`.
5. **A table of about 35 calls is enough for the simple programs.** `try/adapter.c`, 224 lines: 22 runs of a musl program, a glibc program and busybox `cat sort grep wc` give the same output, messages and status as Linux; a static `doppio` gives the same verdict.

## Where the adapter sits
| | to be trusted for safety | what the theorems then say | cost |
|---|---|---|---|
| **a. same box** as the program, untrusted | as today | the typed rights hold for program and adapter together. The program can overwrite its adapter: rightness only | none if rebuilt; else K1–K3 |
| **b. process of its own**, the program is its child | as today for the typed rights; for "the child cannot harm the adapter, sees only this file": new kernel requests, a new theorem, and the adapter's own code | today's `Claim` speaks only of the typed rights, not of a child | new requests: run child until it stops, read and write its memory, go on |
| **c. in the kernel** | all of it | a mistake in any of 35 calls can break all three promises | Linux's interface inside `sys.lean`. No |

**The claim "(a) needs no new proof", checked.** In `spec/Sandbox.lean`, `Program` is any function from answers to requests (lines 46–47) and `Claim` is for all of them (59–63). So for rebuilt programs it is true: nothing changes. It breaks where the kernel must change: `sys.lean` (delivery of faults), the tables (`Right`, `boxtables`, `code/Ring3.lean`), `ring.S` (FS base; unproved, so the assumption `Crossed` says more). The spec stays, the proofs and `pins/` do not.

## The three kernel changes (for unchanged binaries)
* **K1, faults come back to the box.** A new request gives a handler and a 32-byte save place. At #UD or #GP `sys.lean` writes there rip, rcx, r11 and the number, and sets rip to the handler. It pushes nothing, so the red zone is safe; the handler changes to its own stack. Estimate 15–20 lines of `sys.lean`, none of `ring.S`.
* **K2, FS base.** A request sets it; `sys.lean` checks the address (a bad one would fault in ring 0); `ring.S` writes the register before `iretq` from the one free word of the context. Estimate 6 lines of `ring.S`.
* **K3, low memory, writable and executable.** The work area is mapped a second time from 0x200000 on, without the no-execute bit. The adapter reads the ELF from disk and loads it itself. New `boxtables` and its theorem. Confinement does not need "writable or executable, not both": any code is allowed already.

The lines are small. The proof work is the large part, and I have no number for it.

## Order (recommended)
0. **Rebuilt programs, no kernel change.** musl whose system calls are function calls into the adapter, thread pointer in a global, linked for LeanBox's addresses. Read-only files. Limits: 1 MiB file, 10 s, 44 MiB.
1. **Unchanged static musl programs:** K1, K2, K3.
2. Unchanged static glibc: the adapter answers `cpuid` and `rdtsc` from a fixed table; `time` from a constant.
3. Writing files (`files/`). Then (b), by file instead of by block.
4. Threads, sockets, graphics: `DETAILS.md`, part 6.

## What can be promised
* **Safety:** nothing outside the typed rights changes or is learned, whatever adapter and program do. That is LeanBox's theorem; the adapter adds nothing to it and needs no proof for it.
* **Rightness:** "answers as Linux does". Only tested, program by program, against real Linux, as `try/test.sh` does. `x86-user` of `anthropics/rattle` describes Linux's calls in Lean and can serve as the reference for each answer.

## Decisions for you
1. **Rebuilt first, or unchanged at once?** Recommended: rebuilt first. It gives the table and the file reader, which stay.
2. **How does `syscall` arrive?** Recommended: K1. Not the byte patch.
3. **May a process have memory that is writable and executable (K3)?** Recommended: yes, only for a process that asks for it at its start. The alternative, a request that changes tables while it runs, is more to prove.
4. **`cpuid` and `rdtsc`:** answered by the adapter, or no longer faults? Recommended: by the adapter; the kernel stays as it is.
5. **A call that is not in the table:** Recommended: ENOSYS only for calls listed as refused (`rseq` must get it); any other one stops the program and prints its number.

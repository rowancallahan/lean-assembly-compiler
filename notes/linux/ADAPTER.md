<!-- SPDX-License-Identifier: GPL-2.0-only -->
**How hard is the smallest version: easy if the programs are rebuilt (a C library and one table, no kernel change); running unchanged Linux binaries needs three kernel changes, one of them to page tables that have a proof.**

# A Linux adapter for LeanBox: the map
Both ways are wanted: rebuilt programs and unchanged binaries, with **one table** of answers (`try/table.c`, 226 lines, no C library). Details: `DETAILS.md`. Nothing here has run in LeanBox or is proved.

## What stands in the way of unchanged binaries
1. They are linked at 0x400000, which is not mapped (a process sees 0x80000000, 0x81000000, 0x82000000, 0x88000000). Static-PIE does not help: its data must follow its code.
2. libc needs the FS base, and in ring 3 nobody can set it (`ring.S` loads `fs` with base 0 at every entry).
3. `syscall` is a fault, and the process is stopped. Patching it to `int 0x80` is wrong: the kernel reads Linux's number as its own.
4. glibc (so Debian's busybox) needs `cpuid`, which is a fault on some processors (model 0x8E among them, not in QEMU).

**The three kernel changes** (`DETAILS.md` 2 and 4):
* **K1** faults come back to a handler in the box: 15–20 lines of `sys.lean`.
* **K2** a request sets the FS base: `sys.lean`, and 6 lines of `ring.S` (unproved).
* **K3** the work area also at 0x200000, writable and executable: new `boxtables` and its theorem.

The lines are few; the proof work is the large part, and I have no number for it.

## Where the adapter sits
* **In the same box**, untrusted. In `spec/Sandbox.lean`, `Program` is any function from answers to requests (46–47) and `Claim` holds for all (59–63): rebuilt programs need no new proof. K1–K3 leave the spec but change proofs and `pins/`.
* **A process of its own**, the program its child: the program cannot damage it, and rights can be finer. Needs new requests and a new theorem (M4).
* **In the kernel:** no. Every mistake in it could break all three promises.

## Milestones
**M1. Unchanged static `echo` and `cat` of Debian's busybox.** One process, files read only.
* Table: done; equal to Linux in `try/test.sh`, from memory and from a FAT32 image.
* In the box: **not possible without a kernel change.** Needs K1, K2, K3, a loader in the box that reads the ELF from disk (the loader of `try/`, without Linux), and answers to `cpuid` and `rdtsc` from a fixed table (about 50 lines).
* Work: the adapter small; K1 and K2 small with some proof; K3 the large one.
* Rebuilt instead (musl, `leanbox-cc`: another session): no kernel change.

**M2. `wc`.** Nothing more: the same calls. Done on Linux.

**M3. `cat f | wc`, one program at a time.** Works in principle: first to its end, its output is the second's input.
* Today's `start` returns only the status; the child's output goes to the screen. So the output has to go **through disk blocks**: the starter has `w:` on a scratch area, gives it to the first child to write and to the second to read. No kernel change; the table needs standard output and input in blocks (not built).
* Or a kernel change: the starter gives a buffer, and the child's print goes there.
* Or, for rebuilt programs, both in one process, one after the other: the program's `exit` returns to the adapter. No processes at all, but the first can damage the second.
* **What changes:** the output has a limit. `yes | head` ends only because of it: at the limit the first is stopped, as by SIGPIPE. It must be said aloud, since `cat huge | wc` would else count wrongly in silence. A first program that neither ends nor writes runs into the 10 s, which end the **whole command**, not only the child. `tail -f | grep` never works.

**M4. Rights per file.**
* **With today's theorem and no manager at work:** a file is its list of block runs. A starter looks them up and gives the child exactly these (at most 8 runs to read, 8 to write), then waits. `serve` allows the child nothing else. The file cannot grow or get a new name, and the child needs the length as input.
* What is missing for the promise: `Claim` speaks of the typed rights only. "This child changes and learns nothing but this file" follows from `serve` on paper; on the machine, "an answer of 0 means `serve` says yes" is proved for process 0 only. A new theorem for children.
* **With a manager that answers** (open, read, write by file): the child runs until it asks, then the manager. New requests: run child until it asks; copy from and to it; go on. The child gets no blocks. The theorem would say: the child changes only its own memory; the manager only its rights. "Only this file" is then as good as the manager's code, which is not proved.

## Compiling for LeanBox, and graphics
* **C library.** musl (MIT) issues Linux's calls, so the table serves it as it is; the change is where it makes them (`syscall_arch.h` and a few `.s` files) and the thread pointer. `nolibc` is smaller, headers only, and also issues Linux calls: same table, little of stdio. picolibc asks for a few POSIX functions, which would be written on the table. Recommended: musl (sizes and features from memory).
* **wlroots**, configured without DRM and libinput, with the pixman renderer and an own backend (from memory). Its core, wayland-server, still asks for `epoll`, `timerfd`, unix sockets that pass descriptors and shared memory. **So the first step is pixman alone** (MIT, no system calls of its own): one program that draws into a buffer, and a request that shows a rectangle.

## Two other ways
* **An emulator in the box** (an x86-64 interpreter as a program; no kernel change): looked at and **dropped for speed** (your decision; nothing was built or timed).
* **A hypervisor** (VT-x and EPT): `HYPERVISOR.md`. K1–K3 first for tools; the hypervisor for a whole Linux, later.

## Threads and Sway
A long way off. Threads need `clone`, `futex` and a scheduler, in the kernel or in the adapter; "one process runs at a time" goes, and theorems must speak of every order. After them: Wayland with clients, wlroots with our backend (pixman, our framebuffer and keyboard), `foot`, then Sway. Thunar needs GTK 3 and D-Bus; Ghostty needs OpenGL in software, which makes code at run time. Table: `DETAILS.md` 6.

## What can be promised
* **Safety:** nothing outside the typed rights changes or is learned, whatever the adapter and the program do. The adapter needs no proof for this.
* **Rightness:** "answers as Linux does" is only tested, program by program. `x86-user` of `anthropics/rattle` can serve as the reference for each call.

## Decisions for you
1. **K1–K3 now or after the rebuilt programs run?** Recommended: after; they use the same table, and M3 can be tried there.
2. **How does `syscall` arrive?** Recommended: K1, not patched bytes.
3. **Memory that is writable and executable (K3)?** Recommended: yes, only for a process that asks at its start. Confinement does not need it forbidden.
4. **`cpuid`, `rdtsc`:** answered by the adapter, or no longer faults? Recommended: by the adapter.
5. **Pipe:** through disk blocks, or the kernel captures the child's output? Recommended: disk first; it needs nothing new.

An unknown call now prints a line and gets ENOSYS. Stopping the program instead is a one-line change.

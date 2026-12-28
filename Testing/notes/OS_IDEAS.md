# Ideas: drivers and a tiny operating system (from the owner, 2026-12-28)

**For much later. Nothing here is decided or built.** It needs low-level memory management first (MEMORY_IDEAS.md).

**The idea:** port some of Linux's drivers to Lean and build a tiny operating system from them, with proofs organized to match those of a kernel that is already proved, with full credit to its authors.

**The proved kernel is seL4.** Written in C, with an earlier executable prototype in Haskell; proved in Isabelle/HOL (not Coq). The proof goes in layers: an abstract specification, an executable one (from the Haskell), the C code, and for some
platforms the compiled binary; security properties such as separation are proved on the abstract one. The layers are the part worth copying: nano already has the lower ones (Lean definition, machine code on a processor model).

**Licenses, to settle before a line is ported:** a port is a derived work, so credit alone is not enough.
* Linux is GPL-2.0 (single files differ): a ported driver has to stay under it, and so does what is linked with it. Keep ports in a repository of their own.
* seL4's kernel and most of its proofs are GPL-2.0 too, other parts BSD. Check each file. Writing a specification of our own from the published papers avoids the question.
* Drivers under permissive licenses (some of the BSD systems') may be the easier start.

**What nano and `Spec` lack for it today:** device registers (reads and writes that have an effect and an order), interrupts, privilege levels and page tables, programs that never end, allocation and freeing, code called from outside with state kept between calls.
The processor models may cover part of this (Sail's RISC-V has privilege levels and page tables); not checked.

**A first step that is small:** one device with few registers, a serial port in QEMU, with a specification of its own: "the bytes given are the bytes sent, in order".

## On a real machine: a ThinkPad T480 (x86-64, the owner's question; long term, everything ported by the owner)

From general knowledge of the machine, not tried. Always in QEMU first: the laptop has no serial port, so a crash there shows nothing.

1. **Now, under Linux:** the tools of `Testing/programs/cli` are ordinary x86-64 programs.
2. **First thing without an operating system: a program started by the firmware (UEFI) from a USB stick.** The firmware gives text output, the keyboard, a picture memory and the memory map, so no driver is needed. A thin starter (C, not proved)
   passes the input to nano's code and shows the output. nano writes the logic as one step, `state and key -> new state and screen`, called again for each key: a calculator, a line editor, snake.
   Fits what nano can do today: the state is a list of bytes, the memory is new for each call. A full 1920x1080 picture is 8.3 MB, under the 15 MiB output block; the text mode is easier.
   To check: today's proofs want all blocks between 2 and 3 GiB, and a laptop has no free memory in part of that range. The starter would set up page tables that put other memory there.
3. **Then port piece by piece, each replacing something the firmware did:** characters onto the picture memory; the keyboard (the internal one of ThinkPads speaks the old PS/2 protocol, small); the timer; only then storage (NVMe, medium). Leave wifi, graphics acceleration and power management.
   Each needs reads and writes with an effect, which `Spec` does not have.

## The owner's route (2026-12-28): "started directly by firmware then we expand to making windows manager etc"

1. `nanobox` (all tools of `Testing/programs/cli` in one program, as BusyBox; the idea only, BusyBox is GPL-2.0) under Linux.
2. The same, started by the firmware, with a line to type commands. In QEMU first, then on the T480.
3. Text drawn by nano into the picture memory: font, cursor, scrolling.
4. Windows: rectangles with an order. The picture is a function of the list of windows, so it has a small specification: every pixel shows the topmost window that covers it, or the background.
   One picture per key can be made anew with today's nano; a picture kept and changed in place, and a mouse that moves smoothly, need the memory design.
5. Several programs at once, each with its window: switching between them, memory that is separate. This is where a kernel in the manner of seL4 begins.

## How big is seL4? (counted 2026-12-28 in seL4/l4v and seL4/seL4, without comments and blank lines)

| part | shared | RISC-V | x86-64 |
|---|---|---|---|
| Haskell version | 4,906 | 1,293 | 2,291 |
| abstract specification | 6,439 | 1,452 | 2,232 |
| proof: the kernel's invariants | 43,030 | 16,977 | 22,742 |
| proof: Haskell version = specification | 64,226 | 14,885 | 20,298 |
| proof: C = Haskell version | 6,287 | 55,039 | 62,424 |

* A port would start from the Haskell version. The last row would mostly not be needed: nano compiles the Lean program itself, with a proof. The two rows above it would be.
* Licence: these parts are GPL-2.0-only (the proof C = Haskell was not checked). A port is most likely a derived work, so GPL and in a repository of its own, not in this one (Apache-2.0).
* It brings no drivers for keyboard, screen or disk; the kernel's own are timers, serial ports and memory protection for devices.
* Needed in nano first: the memory decision (objects that point to each other and change), device access and interrupts (Spec).
* Order: small drivers in QEMU first (branch keep_round1_drivers); then, as a trial in plain Lean, seL4's permission system.

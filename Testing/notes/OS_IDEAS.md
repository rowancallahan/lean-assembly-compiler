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

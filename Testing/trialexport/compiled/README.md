# The step from the text to the bytes, for small programs (trial, optional)

`code.sh riscv|arm|x86 USER.lean [OUTDIR]` proves the same theorem as `../join/join.sh`, but without the hypothesis `compiled`: `code` is the literal list of
the bytes in `OUTDIR/USER.bin` (ARM, x86-64: `USER.arm.bin`, `USER.x86.bin`, written from that list). Lean's kernel evaluates nano's compile function on the text.

* **How.** `Mk.lean` runs the compile function stage by stage and writes each result into a Lean file; the kernel checks each stage on those results
  (`decide +kernel`), and `CE.lean`, `CE70.lean`, `CEarm.lean`, `CEx86.lean` prove that the stages together are the compile function.
  Two stages are too slow this way and are evaluated in another form, with a proof that both give the same result: the parser (`gen.py` writes a copy that works on a tree
  instead of a list: `PT.lean`) and the x86-64 translator (each block on its own: `CEx86.lean`).
* **What stays trusted.** The theorem is about the list in the Lean file, not about a file on disk: the script compares the two, byte for byte, and fails if they differ.
  The loader must put those bytes into memory (the hypotheses `started`, `loaded`).
* **Cost.** Memory grows with the text, about 18.5 MB per byte for RISC-V and ARM and 22 MB for x86-64 (twice what it was before programs freed their lists; measured 2026-12-30):
  188 bytes 1 minute and 3.7 GB (ARM), 4.4 GB (x86-64); 487 bytes (`../Example.lean`) 140 s and 9.1 GB (RISC-V). So the limit is about 600 bytes of text on a machine with 15 GB (500 for
  x86-64), with nothing else beside it. The script estimates the need first and stops with a clear message (exit 4); the Lean process is also capped, so it cannot take all the memory.
  Programs with `Nat` or `Int` are over the limit: the checked arithmetic they need is already 2 to 3 KB of text.
* **Upkeep.** If a stage of the compiler changes its name or shape, `stages.sh` (a step of `../gate.sh`) and `code.sh` fail at `PT.lean` or `CE*.lean` and say so. Nothing else depends on this folder.

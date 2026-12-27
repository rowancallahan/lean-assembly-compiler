# The step from the text to the bytes, for small programs (trial, optional)

`code.sh riscv|arm|x86 USER.lean [OUTDIR]` proves the same theorem as `../join/join.sh`, but without the hypothesis `compiled`: `code` is the literal list of
the bytes in `OUTDIR/USER.bin` (ARM, x86-64: `USER.arm.bin`, `USER.x86.bin`, written from that list). Lean's kernel evaluates nano's compile function on the text.

* **How.** `Mk.lean` runs the compile function stage by stage and writes each result into a Lean file; the kernel checks each stage on those results
  (`decide +kernel`), and `CE.lean`, `CE70.lean`, `CEarm.lean`, `CEx86.lean` prove that the stages together are the compile function.
  Two stages are too slow this way and are evaluated in another form, with a proof that both give the same result: the parser (`gen.py` writes a copy that works on a tree
  instead of a list: `PT.lean`) and the x86-64 translator (each block on its own: `CEx86.lean`).
* **What stays trusted.** The theorem is about the list in the Lean file, not about a file on disk: the script compares the two, byte for byte, and fails if they differ.
  The loader must put those bytes into memory (the hypotheses `started`, `loaded`).
* **Cost.** Memory grows with the text, about 9 to 10 MB per byte for RISC-V: 301 bytes 34 s and 3.1 GB, 487 bytes 65 to 85 s and 5 GB, 694 bytes 133 s and 7.4 GB. x86-64 needs more: 487 bytes
  6.0 GB, 694 bytes 158 s and 8.4 GB. So the limit is about 1,000 bytes of text on a machine with 15 GB (750 for x86-64). The script estimates the need first and stops with a clear message
  (exit 4); the Lean process is also capped, so it cannot take all the memory (tried: a program of 1,088 bytes reached the cap and was reported as too big).
  Programs with `Nat` or `Int` are over the limit: the checked arithmetic they need is already 2 to 3 KB of text.
* **Upkeep.** If a stage of the compiler changes its name or shape, `code.sh` fails at `PT.lean` or `CE*.lean` and says so. Nothing else depends on this folder.

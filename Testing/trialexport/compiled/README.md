# The step from the text to the bytes, for small programs (trial, optional)

`code.sh riscv|arm|x86 USER.lean [OUTDIR]` proves the same theorem as `../join/join.sh`, but without the hypothesis `compiled`: `code` is the literal list of
the bytes in `OUTDIR/USER.bin` (ARM, x86-64: `USER.arm.bin`, `USER.x86.bin`, written from that list). Lean's kernel evaluates nano's compile function on the text.

* **How.** `Mk.lean` runs the compile function stage by stage and writes each result into a Lean file; the kernel checks each stage on those results
  (`decide +kernel`), and `CE.lean`, `CEarm.lean`, `CEx86.lean` prove that the stages together are the compile function.
  Only the parser is too slow this way: `gen.py` writes a copy of it that works on a tree instead of a list, with a proof that both give the same result (`PT.lean`).
* **What stays trusted.** The theorem is about the list in the Lean file, not about a file on disk: the script compares the two, byte for byte, and fails if they differ.
  The loader must put those bytes into memory (the hypotheses `started`, `loaded`).
* **Cost.** About 0.35 GB + 9 MB per byte of nano text: 301 bytes 34 s and 3.1 GB, 487 bytes 65 s and 4.7 GB, 655 bytes 109 s and 6.3 GB. So about 1,200 bytes of text on a machine with
  15 GB. The script estimates the need first and stops with a clear message (exit 4); the Lean process is also capped, so it cannot take all the memory.
  Programs with `Nat` or `Int` are over the limit: the checked arithmetic they need is already 2 to 3 KB of text.
* **Upkeep.** If a stage of the compiler changes its name or shape, `code.sh` fails at `PT.lean` or `CE*.lean` and says so. Nothing else depends on this folder.

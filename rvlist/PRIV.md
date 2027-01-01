<!-- SPDX-License-Identifier: Apache-2.0 -->
# (a) part 3: privileged instructions, float, compressed forms

QEMU's default CPU for `-M virt` (confirmed from its own device tree, `riscv,isa`) implements
`rv64imafdc` plus several `Zi*` extensions - so F/D (float) and C (compressed) are real decode
capability of the chip the box runs on, not absent the way most of `REAL_MACHINE.md`'s x86 list
is absent on Kaby Lake R. Whether they do anything from inside the box is a question about
`down()`'s own setup, not about whether the instruction decodes at all. `gen_priv.py`,
`probe_kernel32.S`, `results/priv.json`.

| probe | `mcause` | what it means |
|---|---|---|
| `mret`, `sret`, `wfi`, `sfence.vma x0,x0` | `2` (illegal instruction), all four | every one of these needs M-mode (or S-mode, absent here) privilege; U-mode gets illegal instruction uniformly, the same as every CSR in `CSR.md` |
| `fadd.s`, `fmv.x.w` | `2` (illegal instruction), both | the chip has F/D, but `down()` sets `mstatus=0`, so `FS=Off`: any floating-point instruction is illegal with the FPU state off, regardless of whether the opcode itself is implemented - same idea as x86's `CR0.TS`/`XCR0` gating AVX state, reused here for a different ISA |
| `c.li t0,5` then `ecall` (both as real 16-bit compressed instructions) | `8` (`ecall` reached) | compressed forms decode and run exactly like their 32-bit equivalents - nothing in `down()` disables `C`, and nothing needs to: a compressed `addi`/`li` has the same privilege as the full-width one |
| `c.ebreak` | `3` (breakpoint) | same: a compressed `ebreak` raises the same exception a full-width `ebreak` would, confirming the decoder treats it identically rather than, say, silently misinterpreting the 16-bit stream |

No leak, no surprise: every privileged instruction is blocked the same way CSR access already
was; float is blocked by `FS=Off`, not by any absence on the chip; compressed forms are ordinary
instructions through this harness, not a separate case to worry about. Not yet covered: the rest
of the privileged instruction set (`ecall` from S (n/a, no S-mode reached), `c.sub`/compressed
memory-access forms specifically for the misalignment/forbidden-address questions `MEM.md`
already answered for the 32-bit forms - worth re-running those with compressed encodings too,
since a compressed load/store could in principle hit a different code path).

<!-- SPDX-License-Identifier: Apache-2.0 -->
# Status of the RISC-V LeanBox hunt, against `keep_round1_restricted`'s `794494cb6`

All of (a)-(d) and the Sail cross-check are done:
- (a) part 1: all 4096 CSR numbers, read and write - `CSR.md`.
- (a) part 2: misaligned load/store/amo/lr/sc, lr/sc/amo on a forbidden address - `MEM.md`. Also
  answers part (b)'s own design question: no kernel patch needed, `down()`/`up()` already return
  on any trap by design; batch many probes in one boot the same way.
- (a) part 3: privileged instructions (`mret`/`sret`/`wfi`/`sfence.vma`), float (`fadd.s`/
  `fmv.x.w`, blocked by `down()`'s `mstatus=0`, not by any absence on the chip), and compressed
  forms (`c.li`/`c.ebreak`, decode and run like their 32-bit equivalents) - `PRIV.md`.
- (b) 200,000 random 32-bit words, 49 boots, zero crashes - `FUZZ.md`.
- (c) the quiet checker (code/data, PMP, `mstatus`/`mtvec`/`mie`, before/after) - `QUIET.md`.
- (d) the planted too-wide PMP entry, caught by a boundary-targeted probe (a general sweep missed
  it first) - `PLANTED.md`.
- **The Sail cross-check**: built the official `sail-riscv` C++ reference simulator at the exact
  commit the trusted Lean model was generated from, and ran every probe `.sys` image above
  against it directly. Agrees completely except two both-legal exception-code choices and one
  confirmed QEMU-is-laxer divergence on misaligned `sc.w` (softened into `MEM.md`) - `SAIL.md`.
- The harness itself: `down.S` (copied from `box.S`, Apache-2.0), `probe_kernel.S`/
  `probe_kernel32.S`/`probe_kernel_qc.S` (16- and 32-byte slot variants, plus the quiet-checker
  variant), generator scripts, a QEMU-monitor runner (`run_*_sweep.py`: boot, poll a done-marker,
  `pmemsave` the results table) reused unmodified against `sail_riscv_sim`.

Not done:
- `wrs` wait (woken by a different path, per `Restricted/READ_ME_FIRST.md`); immediate-form CSR
  instructions (`csrrwi` etc, same encoding family as the tested `csrrs`/`csrrw`); compressed
  memory-access forms for the misalignment/forbidden-address questions specifically; the disk
  (the probe harness has no disk device at all - would need the real `kernel.S`+`drivers.S` system
  with a monitor attached).

Coordinated with SONNET-RESTRICTED (`session_01MfKuVb1QzhMX6BKGzoSscg`, editing `kernel.S`) before
starting; read-only against `keep_round1_restricted`, nothing pushed there.

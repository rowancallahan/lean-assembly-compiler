<!-- SPDX-License-Identifier: Apache-2.0 -->
# Status of the RISC-V LeanBox hunt, against `keep_round1_restricted`'s `794494cb6`

Done:
- (a) part 1: all 4096 CSR numbers, read and write - `CSR.md`.
- (a) part 2: misaligned load/store/amo/lr/sc, lr/sc/amo on a forbidden address - `MEM.md`. Also
  answers part (b)'s own design question: no kernel patch needed, `down()`/`up()` already return
  on any trap by design; batch many probes in one boot the same way.
- The harness itself: `down.S` (copied from `box.S`, Apache-2.0), `probe_kernel.S`/
  `probe_kernel32.S` (16- and 32-byte slot variants), generator scripts, a QEMU-monitor runner
  (`run_*_sweep.py`: boot, poll a done-marker, `pmemsave` the results table).

Not yet done:
- (a) part 3: every *privileged* instruction (`mret`, `sret`, `wfi`, `sfence.vma`, `fence.i` is
  already implicitly fine since the guest uses it - but the rest of the privileged set, not just
  CSR access, needs its own probe list), and the compressed-instruction and float-instruction
  forms named in the task. `run.sh`'s own `CC` line builds with `rv64imac_zicsr_zifencei` - no
  `f`/`d`/`c` in the target ISA string, but that governs only what *our* code emits, not what the
  chip can decode; QEMU's default CPU for `-M virt` needs to be checked for what it actually
  implements (likely `g` + `c`, i.e. everything), since the program's own window is where an
  attacker's bytes run, not where the compiler's choices apply.
- (b) 200,000 random 32-bit words: mechanically straightforward now (same harness, bigger
  generator, several boots or one wider ad hoc window, per `MEM.md`'s closing note) - not run yet.
- (c) the quiet checker (code/data, PMP registers, `mstatus`/`mtvec`/`mie`, the disk, before/after,
  via the QEMU monitor already in use here - `xp`/`pmemsave`/`info registers` all work against
  `qemu-system-riscv64` the same way `quiet_check.py` uses them against the x86 side).
- (d) the planted too-wide PMP entry (a one-line patch to `box.S`'s own `pmpaddr1` setup,
  analogous to x86's own group-3 patched-copy convention: never committed as the real one) and
  confirming the existing proof, or this harness, catches it.
- **The Sail cross-check** ("where QEMU and Sail disagree, that is a finding too"): the Lean
  translation at `/home/user/deps/sail-riscv-lean-435` says of itself, in its own `README.md`,
  "this resulting Lean code is neither executable nor polished in any way" - **it cannot be run**,
  only type-checked. A real comparison needs the official `sail-riscv` project's own C/OCaml
  reference simulator (`riscv_sim_RV64`, built from the Sail source, separate from this
  non-executable Lean artifact) - not yet fetched or built here. `MEM.md` already flags one
  concrete candidate disagreement to check first once that exists: `sc.w` at a misaligned address
  with no active reservation ran clean here (no fault), which looks wrong against the plain
  reading of the manual (alignment should be checked before the reservation, architecturally).

Coordinated with SONNET-RESTRICTED (`session_01MfKuVb1QzhMX6BKGzoSscg`, editing `kernel.S`) before
starting; read-only against `keep_round1_restricted`, nothing pushed there.

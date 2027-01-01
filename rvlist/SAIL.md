<!-- SPDX-License-Identifier: Apache-2.0 -->
# The Sail cross-check

Built the official `sail-riscv` project's own C++ reference simulator (`sail_riscv_sim`), at the
exact commit `Testing/riscv/gen/PROVENANCE.md` names as the trusted model's own input,
`b7d13572fcd4a87d0999eb6303652cd05a47881e`. Two build problems, both fixed before trusting any
result:
- `cmake`'s own `DOWNLOAD_GMP=TRUE` tried to fetch GMP's source from a host the proxy blocks, even
  with `libgmp-dev` already installed via `apt`. Fixed: `-DDOWNLOAD_GMP=FALSE` (then `-- Found GMP`
  picks up the system package).
- The Sail compiler's own C++ generation step (`sail --cpp ...`, building a ~35 MB, 992,000-line
  `sail_riscv_model.cpp`) overflowed the OCaml native stack at the default 8 MiB (`ulimit -s`);
  raised to unlimited. A second, separate problem surfaced only after that: compiling that one huge
  translation unit at `RelWithDebInfo` (`-O2 -g`) died silently under this container's memory limit,
  with no message in its own log. Fixed: `-DCMAKE_BUILD_TYPE=Release` (drops `-g`) and `-j1` for
  this one target - peak RSS for the heavy `cc1plus` invocation then stayed well under a gigabyte.

Ran the probe `.sys` images already built for `CSR.md`, `PRIV.md`, `MEM.md`, `PLANTED.md` directly
against `sail_riscv_sim`, no config file needed: its own default configuration already places RAM
at `[0x80000000, 0x100000000)`, matching `-M virt` and `Cfg`/`down()`'s own PMP window. `--inst-limit`
to let it run past the harness's own "spin forever after DONE" tail, `--dump-memory` to read back
the same `RESULTS`/`DONE` tables the QEMU-monitor runners already use.

## Agree completely
- **CSR sweep** (4096 probes, `probe.sys`): all 4096 give `mcause=2`, same as `CSR.md`.
- **Privileged/float/compressed** (8 probes, `probe_priv.sys`): `mret`/`sret`/`wfi`/`sfence.vma` →
  `2`; `fadd.s`/`fmv.x.w` → `2`; `c.li`+`ecall` → `8`; `c.ebreak` → `3` - identical to `PRIV.md`,
  instruction for instruction.
- **Planted PMP** (`probe_gap_real.sys`/`probe_gap_planted.sys`): the real `down.S` gives `5`
  (fault, correct); the planted, 0x400-too-wide copy gives `8` (read succeeds, wrong) - confirms
  `PLANTED.md`'s finding on the independent simulator, not just QEMU.
- **Control and forbidden-address memory probes** (`probe_mem.sys`): aligned, in-window accesses
  give `8`; every forbidden-address probe gives `5` (load) or `7` (store/AMO) - same as `MEM.md`.
- **Ordinary misaligned load/store** (`+1..+7`, no natural-alignment requirement in RV64I): all
  give `8`, same as QEMU - neither simulator traps.

## Two real differences, both inside what the manual permits
- **`misalign_lrw+1`** (a misaligned `lr.w`, which *does* require alignment): QEMU gives `mcause=4`
  (address misaligned); Sail gives `mcause=5` (access fault). The manual allows either exception
  code for AMO/LR/SC misalignment as an implementation choice (confirmed in Sail's own default
  config: every memory region's `misaligned_exceptions.amo` is set to `"AccessFault"` explicitly,
  not `"None"` the way plain `load_store` is) - both simulators are conforming, they just made the
  opposite of the two legal choices. Not a finding.
- **`misalign_scw+2`** (a misaligned `sc.w`, no matching `lr.w` reservation): QEMU gives `mcause=8`
  (no fault at all - the one `MEM.md` already flagged as a candidate divergence); **Sail gives
  `mcause=7`** (store/AMO access fault, one of the two codes the manual allows). This confirms the
  coordinator's own reading exactly: QEMU checks the reservation before it checks alignment, and a
  failed reservation short-circuits past the alignment trap entirely, so it never raises either of
  the two exceptions the manual asks for. Sail does check alignment and raises one of them. Nothing
  is written either way (`sc.w` without a reservation never stores), so this reaches nothing the
  box's own PMP window protects - **"QEMU is laxer," no more**, exactly as sent back; `MEM.md`'s own
  wording has been softened to match.

No other disagreement found across the 4096 + 8 + 32 + 2 probes compared.

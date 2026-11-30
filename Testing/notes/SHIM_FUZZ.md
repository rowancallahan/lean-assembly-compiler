# SHIM-FUZZ queue (taken over by HALT, overnight 2026-11-30)

Branch `keep_round1_shim-fuzz2` (on keep_round1_halt3). Tools in this container: qemu-riscv64-static and
qemu-aarch64-static (QEMU 8.2.2), riscv64-linux-gnu-gcc, aarch64-linux-gnu-gcc 13.2, Lean 4.34.1. Unproven glue
throughout: nothing here is part of a theorem.

## 1. Shim review (shim_rv.c, shim_arm.c) against the contract
Contract: StartCorrect plus the conclusion's KeptRegisters (Spec/Machines.lean `kept`): RISC-V sp, gp, tp, s0..s11;
AArch64 x19..x29 and sp (31).
* shim_rv clobbers: ra, s1 (parking sp), t0..t6, a4..a7, and a0..a3 as in/out. That is exactly the complement of
  `kept` among the integer registers. OK.
* shim_arm, FIXED: the clobber list lacked `"cc"`. The code writes NZCV (`subs` before `b.cond`), and GCC on AArch64
  does not assume an asm clobbers the flags. Latent: no flags are live across the call in the current main, but the
  list was wrong.
* shim_arm, FIXED: x18 was not in the clobber list. The contract does not keep x18. The generators never write it
  (Nano/Codegen/GenArm.lean header; arm/README.md "Never touched: sp, x18, x19..x29"), but that is by construction,
  not by proof. It is now listed on Linux; macOS reserves x18 and does not allow listing it.
* both, FIXED: the code is not told the output capacity, so the contract's `output.length ≤ outputLength` cannot be
  checked by the shim. The output buffer was a static array next to other statics, so an overrun silently corrupted
  memory. A test program (`lui t0,0x200; add t0,a3,t0; sb zero,0(t0); li a0,0; li a1,0; ret`) returned status 0 and
  the OLD shim exited 0. The output block is now mmap'ed with a PROT_NONE 64 KiB page after it, and the NEW shim
  faults (SIGSEGV, exit 139).
* Not changed (noted): the code file handle is never closed (harmless, process exits); WORK is 1 GiB of BSS (fine with
  overcommit); fread of CODE+1 / IN+1 bytes correctly detects too-long inputs.
* Documented in run/shim/SHIM_EXPLAINED.md §9: under QEMU/native, the return address points into the shim's own
  executable code, outside the proved RAM window. So StartCorrect's new `returnInRam`/`returnAbsent` are NOT met by
  the test setup, and `Halted` says nothing about these runs. §10 covers the guard page.
* Re-check after the fixes: the RISC-V fixed point (below) and all 8 cross_check.sh lines are byte-identical with
  the new shims.

## 2. Double compiling
* Self-host fixed point, RISC-V (qemu-riscv64 + shim_rv): `B2(self_S_input.txt) == B2.bin` (540,888 bytes,
  sha256 080dea9b…0ace90 = B2.sha256 = B3.bin). 1.2 s.
* Self-host fixed point, AArch64 (qemu-aarch64 + shim_arm): the second-generation ARM compiler equals `B2_arm.bin`
  (arm/cross_check.sh, last line).
* Diverse double compiling against the Lean-built compiler: `B1` built here from the checked-in boot/B1.lean
  (`lean -c`, `leanc -O2`, Lean 4.34.1, a different compiler chain from B2's self-compile), then
  `B1(self_S_input.txt) == B2.bin` byte for byte. NOT done: regenerating B1.lean / self_S_input.txt from the C
  sources (build_B1.py, build_self_S.py). The check used the committed files.

## 3. Cross-compile check (arm/cross_check.sh, all OK)
RISC-V-hosted and ARM-hosted compilers emit byte-identical RISC-V for the compiler's source and for the translator
(rv2arm.lean). The ARM compiler built on RISC-V equals the one built on ARM (B2_arm.bin), and its next generation is
again B2_arm.bin.

## 4. shim_min (run/shim/shim_min_rv.c, shim_min_arm.c)
One freestanding file per arch: no libc, raw Linux syscalls (generic numbers, the same on riscv64 and aarch64), own
`_start`. Usage `shim_min_X CODE.bin IN OUT` (files, not stdin/stdout). Static binaries of 5.8 KB (RV) and 2.4 KB
(ARM). Same register setup, clobbers and exit codes as the full shims (0 ok, 1 code reported -1/-2, 2 setup or
oversized code/input, 3 write failed), the same output guard page, and a CTR_EL0-sized dc cvau / ic ivau loop on ARM.
Checks: shim_min_rv runs B2 on its source to B2; shim_min_arm runs B2_arm.bin on the source to B2. On all 8
examples/*.lean the compile step (RV and ARM) and the RV run of the compiled program agree byte for byte with the full
shims: 24/24. RV-hosted and ARM-hosted compile outputs are identical too.
Bug found while writing it, also present in the full shims: the results were read from the explicit register
variables (`a0`/`a1`, `x0`/`x1`) after other calls. GCC only defines those variables as asm operands. In shim_min the
output length was corrupted by the next syscall (write of length -1423271535, EFAULT). The full shims happened to
work. All four files now copy status and length into ordinary locals right after the asm.

## 5. QEMU differential fuzz against the Lean reference (fuzz/qfuzz.py)
Per program (nanogen.py): B2 compiles it on RISC-V (qemu-riscv64 + shim_min_rv) and ARM-B2 on AArch64 (qemu-aarch64 +
shim_min_arm), and the two codes must be identical. Accepted code is translated by rv2arm (on qemu-aarch64) and run on
both arches. The reference is semrun_batch.lean, run with `lake env lean` from Arm/apc (it builds Nano.Main.Sem on
4.34.1; the root package needs deps/sail-riscv-lean, which is absent here). Verdicts: RV and ARM must agree;
reference OK means exit 0 with the same bytes, or status -1 (out of the 1 GiB work block, RESOURCE: allowed by
CompileRuns); reference STOP means no exit 0; B2 accepts but the reference rejects is an ALARM.

| seed | programs × inputs | OK | RESOURCE | REJ (both reject) | GAP (B2 rejects, reference accepts) | ALARM |
|---|---|---|---|---|---|---|
| 2 | 300 × 4 | 495 | 25 | 57 | 113 | 0 |
| 3 | 300 × 4 | 494 | 30 | 53 | 116 | 0 |
| 4 | 300 × 4 | 457 | 35 | 67 | 110 | 0 |
| 5 | 300 × 4 | 517 | 39 | 64 | 97 | 0 |
| 6 | 300 × 4 | 506 | 46 | 46 | 116 | 0 |

OK/RESOURCE count input runs; REJ/GAP count programs. **No ALARM in 1,500 programs**: whenever B2 accepts, RISC-V and
ARM agree with each other and with the reference on every input, and ARM-B2 emits exactly B2's code every time.
**GAP resolved: the fuzz reference was too permissive, B2 was right.** B2 is not stale. Regenerating
self_S.lean / self_S_input.txt from the current Nano/ sources (build_self_S.py) reproduces the committed files byte
for byte, and the Lean-built B1 rejects the same programs. Running the compiler's stages in Lean on the 113 GAP
programs of seed 2: 72 are rejected by `u10` (NumC, the numeral typing check `NumSpec.numOkP`) and 41 by `t10` (Dsg,
the match desugaring `DsSpec.ds` with its scope and duplicate-arm checks). Checked against the specs directly: 72 have
`numOkP = false`, and 41 have `DsSpec.ds = none` (20 of them also fail numOkP). The proved meaning `NanoMain.pOf`
(Nano/Main/Compile.lean) requires `DsSpec.LexesD` and `NumSpec.numOkP` (so does `emitXs`), so these texts denote
nothing and B2's rejection is the specified behaviour. The fuzzer's `semrun_batch.lean` skipped both stages
(lexAll → refParse → o41 → Sem). FIXED: it now runs lexAll → DsSpec.ds → refParse → NumSpec.numOkP → o41 → Sem,
as pOf does (new results `REJ desugar`, `REJ num`). Seed 2 rerun with the fixed reference: OK 495, RESOURCE 25,
REJ 170, GAP 0, ALARM 0, i.e. all 113 former GAPs are now REJ on both sides. No B2 refresh is needed.
All seeds rerun with the fixed reference (programs × 4 inputs; OK/RESOURCE count runs, REJ counts programs):
seed 2: OK 495 RESOURCE 25 REJ 170; seed 3: OK 494 RESOURCE 30 REJ 169; seed 4: OK 457 RESOURCE 35 REJ 177;
seed 5: OK 517 RESOURCE 39 REJ 161; seed 6: OK 506 RESOURCE 46 REJ 162. GAP 0 and ALARM 0 on all 1,500 programs.
Also not done: shrinking (qfuzz does not minimise); NIN > 4; the BIG far-address mode of armfuzz.py.

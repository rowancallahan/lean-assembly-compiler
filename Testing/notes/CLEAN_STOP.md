# CLEAN_STOP: what a stopped run does

Branch `keep_round1_cleanstop`, from `keep_round1_ownerdecisions` @ 377f0f76. Lean 4.35.0-rc3.
The headline `Joint.nano_theorem` says nothing about a run that hits the buffer capacity or lacks work memory. The
theorems here do. The headline, `Spec/`, the compiler source and the generated files are unchanged.

## 1. The theorems (Main/CleanStop.lean; per target in Main/JointClose{RV,DM,X86}.lean, suffix `_rv`, `_dm`, `_x86`)
All are for a compiled source and a correctly started machine (`StartCorrect`; on ARM and x86 also `LoaderMaps`).

| theorem | extra premise | conclusion |
|---|---|---|
| `nano_stop_capacity` | not `NoCap src input`; `memoryNeeded ≤ workLength` | `StopsWith` status -2 |
| `nano_stop_memory` | `workLength < memoryNeeded` | `StopsWith` status -1 |
| `nano_outcome` | `emitXs src = .ok o`, `PreludeOk` | status -1, or status -2, or main denotes some `out` of at most `workLength / 8` bytes, and the run ends with it (`EndsWith`) if it fits the output block, else with status -3 (`StopsWith`) |
| `nano_outcome_full` | the same | the run ends with the output main denotes, or `StopsWith` -3 (that output is longer than its block), or -2, or -1 |

On the three machines `nano_theorem_*` does not assume `NoCap`, there is no `nano_stop_capacity_*`, and `nano_outcome_*`, `nano_outcome_full_*` have no case -2: with enough work memory no list can be
full (a full list has 2 GiB; `never_full_*`, Nano/Main/NeverFull.lean).

- `StopsWith`: returns to the caller and halts; the status; output length register 0; **every byte outside the work block
  unchanged**, so the output block is untouched; kept registers kept; machine configured. In the frame this is stronger
  than the success case, which may change the output prefix.
- `EndsWith`: what `Finishes` says, with the exact status: 0, or 1 when the output is empty. `Finishes` says only
  "not -1", so from the headline alone a caller cannot tell success from -2.
- The two stop theorems need neither `emitXs` nor the prelude fact: `compile` giving code is enough.
- Too little memory gives -1 even when the capacity would also be hit.
- `end_unique`: a run has one halted end, so the end a theorem gives is the one the caller sees.

The definitions are in Nano/Main/CleanStop.lean, outside `Spec/`, as a **proposal for the owner**: the frozen
`CompileCorrect` has the premise "the program computes an output", so it cannot carry the stop case.

## 2. What was there and what was missing
| piece | before | now |
|---|---|---|
| Generated code reaches the stop's stub, both stops (`Templates.gen_mainN`) | proved | used as is |
| Stub returns, status -1 (`JT.host_room`, `JT.host_tiny`) | proved, without the output length | one lemma for both stops, `JT.host_stop`; output length 0 added |
| Stub returns, status -2 | missing | `JT.host_stop` |
| Compiler level | -1 only, and only if the source computes an output that fits (`CompileRuns`) | `NanoMain.C_outcome_g` (`CompileOutcome`), one proof for all targets |
| Outputs have at most `workLength / 8` bytes | missing | `NanoMain.out_le` |
| Reader level | missing | section 1 |

## 3. Real runs (Testing/programs/cleanstop/run_cleanstop.py, main_checks step `cleanstop`, about 20 s)
RISC-V and ARM on qemu user mode, x86-64 native. Every byte around the call is compared, and the kept registers too.
Lists grow since step 4 of GROWING_LISTS.md, so "one more" is status 0 on RISC-V and x86-64; the table is for GenArm, whose lists do not. Before, all three were the same:

| run | status | output length | changed outside the work block |
|---|---|---|---|
| buffer or output of exactly 2^21 | 0 | right | the output only |
| one more | -2 | 0 | nothing |
| work block one byte short, half, 15 bytes, 0 bytes | -1 | 0 | nothing |

**No stop bug found.**

## 4. Not covered
1. Runs that do not start correctly: input over 2^20 bytes, overlapping or unmapped blocks, blocks outside the RAM window,
   a return address in mapped memory.
2. Sources that `compile` rejects. For the `nano_outcome` theorems, also sources that `emitXs` rejects.
3. At a stop, whether main denotes something in the model. The theorem says only that no output is reported.
4. The work block after a stop: its content is not described.

For `Nat`/`Int` (MUST_FIX_NAT_64BIT.md): if a failed range check makes `Sem` give `.error .cap` and jumps to the same stub,
these theorems cover it as they stand; the new operation needs only its case in the node theorem (Nano/Run/CapNode.lean).

## 5. An output that does not fit its block: status -3 (owner, 2026-12-30)
Until then the code was not told the length of the output block and wrote past its end. Now the caller passes the length in a register, and the start code compares before it copies the first byte:

| | |
|---|---|
| register | RISC-V a4, ARM x14, x86-64 r9 (`RegisterMapping.outputRoom`, Spec/Machines.lean; premise `StartCorrect.outputRoomRegister`, Spec/Top.lean) |
| longer output | status -3 (`roomStatus`), length 0, no byte outside the work block changed: `host_full` (Nano/Run/HostOom.lean), `run_full` (Nano/Main/TopOn.lean), `nano_outcome*` |
| order | lack of work memory (-1) comes first: the output must be made before its length is known |
| where the length waits | in the topmost whole word of the work block, above main's stack (`startJ`, Nano/Run/StartCode.lean): any program may use the register itself |
| cost | 8 bytes more work memory for every program; 10 words more of start code; 4 instructions for each run, none for each byte |

**For callers.**
1. Pass the length of the output block in bytes. The code may overwrite the register, like that of the output address.
2. Every status other than 0 and 1 means: there is no output. `Finishes` says only "not -1"; that success is 0 or 1 is in `EndsWith`.
3. The guarantee holds for the true length. With a larger number in the register, the code writes past the end (`run_cleanstop.py` shows it); with a smaller one it stops although there is room.
4. An output has at most `workLength / 8` bytes (`NanoMain.out_le`), so an output block of an eighth of the work block never gives -3. This is no longer needed for safety.
5. Build every caller again. One that does not set the register breaks the contract unseen: what happens to lie in it counts as the length. A small number stops with -3 although there is
   room; a large one gives no protection, the code runs past the block as before.
6. Give at least 8 bytes more work memory than before if you give the exact least amount.

**What the theorem says and what the tests add.** The theorem speaks of the memory at the end of the run. That nothing is written past the block on the way follows from the code (it compares before the first copy) and is
tested: `stop_host.c` puts an inaccessible page right behind the block. `run_cleanstop.py`, on RISC-V, ARM (both ways) and x86-64: outputs of 0 to 2^21 + 1 bytes, blocks of 0, 1, half, 8 less, one less, exactly,
one more and 8 more; a register that says less or more than the block has (99 for 100, 0, 2^32, 2^63, 2^64 - 1: the whole register counts); a program that uses every register; little work memory and no room at once.
Mistakes planted in the start code, all found: strictly less, no check, check the wrong way round, the register read after `main`, another register stored, status -2 in place of -3, status -3 with the real length.

### Callers in this repository (all pass the length)
| caller | output block |
|---|---|
| `run/shim/shim_rv.c`, `shim_arm.c`, `shim_min_rv.c`, `shim_min_arm.c` | an eighth of the work block, then an unmapped page |
| `run/shim/shim_x86.c`, `Testing/programs/cli/cli_x86.c` | an eighth of the work block (108 MiB), then unmapped memory.  `Testing/nano/memory/grow/test.py` runs an output of 2^24 + 3 bytes |
| `Testing/programs/uefi/boot.c`, `drivers/drivers.c` | 15 MiB are accepted, 96 MiB lie free in the program's own window before the work block, which has 896 (or 128) MiB. **Less than an eighth of 896**, but enough: a list of more than 2^26 numbers needs a block of 1 GiB. More than 15 MiB is reported as a stop |
| `Testing/programs/drivers/box.c` | 16 MiB for 64 MiB of work |
| `Testing/nano/v2self/codelimit/ktime.c` | 3 MiB, then unmapped memory; it measures small programs |
| `run/nanorun.c` | an eighth of the work block, at most 32 MiB |
| `Testing/bench/nano-compile/nanorun_prof.c` | 2^21 bytes |
| `Testing/asm-arm` (hand-written sort, not compiled by nano) | fixed address with free RAM behind it |
| `selfrun.py` | at least an eighth of the work block |
| `rvtrace.py` | an eighth of the work block |
| `cg_test.py`, `v2b_test.py` | **too small on purpose, not changed**: exactly the expected output, then guard bytes that are checked. 2 MiB for each of the many cases would not fit the test image |
| `Testing/nano/driver.c`, `nano_test.py` | **too small, not changed**: 8 bytes. They run the first compiler (one 64-bit result), whose sources are no longer in the tree |
| `cleanstop/stop_host.c` | a parameter |

## 6. Check results (2026-12-26, commit f014ec2 code)

`main_checks.sh` with `ROOT=1 X86=1 ARM=1 ARM_JOBS=2`, on 4 cores and 15 GB. The run was cut by a 2 h limit on the
machine during `root`, so the remaining steps were run afterwards, in the same work folder, from a copy of the script
with the finished steps left out.

- PASS: `generated`, `spec`, `joint`, `leanchecker`, `nocap`, `bridge`, `close_e2e`, `prelude`, `arm`, `x86`, `rv`,
  `selfhost`, `fuzz_lean`, `fuzz_qemu`, `fuzz_j`, `mathlib`, `cleanstop`, `leanc`.
- `joint` and the start of `leanchecker` ran just before f014ec2 was committed; that commit changed only this note, `selfrun.py`
  and `rvtrace.py`. `generated` and `spec` were run again after it.
- `prelude_reexport`: PASS when `check_prelude.sh` is run directly with `REEXPORT=1` and the toolchain's own `bin` first on
  PATH. Inside `main_checks.sh` it was a SKIP (no `leanexport` on PATH), then a FAIL (elan has no default toolchain here).
- `root`: PASS (full root build, 746 jobs; the self-host test modules; `review_axioms.sh`: 8 theorems, axioms as pinned).
- Not run: `kernels`, `probes` (opt-in), `nk_lean` (not in this tree).

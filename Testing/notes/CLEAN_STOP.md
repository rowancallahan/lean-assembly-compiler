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
| `nano_outcome` | `emitXs src = .ok o`, `PreludeOk` | status -1, or status -2, or main denotes some `out` of at most `workLength / 8` bytes, and if `out` fits the output block the run ends with it (`EndsWith`) |
| `nano_outcome_full` | the same, and `workLength / 8 ≤ outputLength` | the run ends with the output main denotes, or `StopsWith` -2, or `StopsWith` -1 |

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
1. An output longer than the output block: section 5.
2. Runs that do not start correctly: input over 2^20 bytes, overlapping or unmapped blocks, blocks outside the RAM window,
   a return address in mapped memory.
3. Sources that `compile` rejects. For the `nano_outcome` theorems, also sources that `emitXs` rejects.
4. At a stop, whether main denotes something in the model. The theorem says only that no output is reported.
5. The work block after a stop: its content is not described.

For `Nat`/`Int` (MUST_FIX_NAT_64BIT.md): if a failed range check makes `Sem` give `.error .cap` and jumps to the same stub,
these theorems cover it as they stand; the new operation needs only its case in the node theorem (Nano/Run/CapNode.lean).

## 5. Output block too small: writes past the end
The code is never told the length of the output block. If the output is longer than the block, the code writes all of it,
past the end, and reports status 0 with the full length. Measured: 1000 bytes into a 100-byte block overwrote the 900 bytes
behind it, on RISC-V, ARM and x86-64. No theorem covers this case (all have the premise `out.length ≤ call.outputLength`).

An output has at most `workLength / 8` bytes, because a list has 8 bytes for a number (proved: `NanoMain.out_le`, stated in `nano_outcome`). So the caller's rule is:
**give an output block of an eighth of the work block; then status 0 or 1 means the right answer, and -2 or -1 means no answer**
(`nano_outcome_full`).

**Callers from before lists could grow (2026-12-30) must be checked.** The bound was 2^21 bytes for every program, so a fixed output block of 2 MiB was always enough. Now it is
`workLength / 8`: with 1 GiB of work memory 128 MiB. The code still does not look at the length of the output block (`outputLength` is only a premise of the theorems), so with an old block
of 2 MiB a program with a longer output writes past its end and reports status 0. Either give an eighth of the work block, or give less work memory: 16 MiB of work need only 2 MiB
of output. If the output block must be smaller, put a page behind it that cannot be written, so that the run ends there; looking at the length afterwards is too late.

**`Finishes` alone does not let a caller tell success from -2.** It says only that the status is not -1
(`≠ oomFlag`, Nano/Expr/EntrySrc.lean, as `CompileCorrect` in Spec/Alloc.lean). A caller who reads only the headline
cannot rule out status -2 on a successful run. The status 0 or 1 is proved in `EndsWith`.

### Options (written when the bound was 2^21; the owner decides; nothing is changed here)
| | (a) 2^21 bytes in the calling contract | (b) pass the block length, stop when the output does not fit |
|---|---|---|
| What changes | every caller must give 2^21 bytes | small blocks become safe: a third stop, say status -3 |
| `Spec/` | none if it stays a premise of `nano_outcome_full`. To make it part of a correct start: one field `2 ^ 21 ≤ call.outputLength` in `StartCorrect` (Spec/Top.lean), new hash in Spec/FROZEN.sha256 | a new input register in `RegisterMapping`, `riscvMapping`, `armMapping` (Spec/Machines.lean) and in the proposed `x86Mapping` (Testing/x86/Spec/X86/Kraken.lean); a field in `StartCorrect` (Spec/Top.lean); the new stop in Spec/Alloc.lean and Spec/Loader.lean if it is to be frozen |
| Compiler | none | the start code and a new stub (Nano/Codegen/Gen.lean `stH`, `startW`); then regenerate B2, GA_arm, the certificates and all pinned hashes |
| Proofs | almost none; whoever builds a `StartCorrect` proves one more fact (Nano/Tests/AuditWitness.lean, Testing/x86/X86K/M1*) | StartCode, StartRun, StartSafe, StartAllS, GenMain, `HostGen`, `HostOk`, `HostOom`, TopOn, CleanStop, and the register facts of each target. The simulation of the program body stays |
| Test code | none (list below) | every shim and runner passes the length |
| Run cost | 2 MiB of address space per call | a few instructions per call |
| Size (a guess, not measured) | S | M to L; the self-host regeneration and its certificates are the larger part |

Recommendation then: (a), as a premise, which is already proved. (b) only if callers with small blocks are wanted.
If (b) is chosen, do it together with the next change that regenerates the compiler anyway.

### What a real check would cost, now that lists grow (2026-12-30; read from the code, nothing built or measured)

**(b) The caller passes the length of the output block; a longer output stops with a status of its own (-3), length 0, output block untouched.**
- Spec, 4 lines in 2 files: `Spec/Machines.lean`: a field `outputRoom : Nat` in `RegisterMapping` and its number in `riscvMapping` (a4) and `armMapping` (x5);
  `Spec/Top.lean`: in `StartCorrect` the field `outputRoomRegister : register mapping.outputRoom = call.outputLength.toUInt64`. Also one line in `x86Mapping`
  (Testing/x86/Spec/X86/Kraken.lean; the register must be chosen, nano uses all 16) and new hashes in FROZEN.sha256.
- Statements: the text of the headline stays, its premise `StartCorrect` asks for one register more. It keeps `out.length ≤ call.outputLength`. `nano_outcome` gets a third case
  (longer than the block: status -3), `nano_outcome_full` loses its premise on the output block.
- Code: about 3 instructions more for each run (store the length at the start, load it after `main`, one branch) and none for each byte; about 8 words (32 bytes) more in each program.
  The start code must keep the length in the work block, since the routines use its register: 8 bytes more of work memory, or 16 if the heap is to stay at a multiple of 16.
  So every pinned least amount of memory changes.
- Proofs: the start code (StartCode, StartSafe, StartAllS, CapStart, NoW), the run of the whole program (GenMain, GenMainN, GenRun, GenRunS, TmGood, HandCode, SimXB), the host's side (HostGen, HostOk, HostOom), TopOn, both files
  CleanStop, `stH`/`stT`/`g35_fun` in GenTop; the start registers of each target; the examples that build a `StartCorrect` (M1Top, AuditWitness). If the heap moves, also
  the places that say `work + 16`. The proofs about the body of a program and about lists stay. Then new certificates and a complete build.
- Every caller must pass the register. An old caller that does not breaks a premise: its run may stop with -3 although there is room, or, with rubbish in the register, overrun as today.

**Without a change in Spec:**

| | what | protects against | what it costs |
|---|---|---|---|
| (c) | the start code stops if the work block is larger than 8 times a constant K | an output longer than K | the headline needs the premise `workLength ≤ 8 K`. With K = 2 MiB only 16 MiB of work memory: the compiler itself needs 24. **Not useful** |
| (d) | before copying, stop with -2 if the output is longer than a constant K (2^21 as before, or larger) | an output longer than K: what the old bound gave | about 3 instructions for each run, no register, no new memory. The headline must say it: the output is at most K. As part of `NoCap` its text stays, but then `NoCap` cannot be dropped (step 5 of GROWING_LISTS.md); else a new premise `out.length ≤ K`. K is not the caller's length: a block smaller than K is still overrun |
| (e) | the output stays in the work block, only its address is returned | everything | **needs Spec**: `CompileCorrect` reads the output at `call.outputAddress`, which must lie outside the work block (`disjoint`). The bytes could be packed in place, without more memory |
| (f) | the length lies in memory, at the start of the work block, not in a register | everything | no line of Spec, but the headline gets a premise about that word: the same promise by the caller, at another place |
| (g) | no change in the code: one function for all callers that splits one block of memory, 1/9 output and 8/9 work | mistakes of the caller, if it is used | a few lines of C; what the shims do by hand today |

**Recommendation:** (g) now. (b) if the check is wanted in the code: it is the only one that uses the caller's real length without a new premise in the text of the headline. If so, together with
step 5 or 6 of GROWING_LISTS.md, which need new certificates or new statements anyway.

### Callers in this repository
| caller | output block |
|---|---|
| `run/shim/shim_rv.c`, `shim_arm.c`, `shim_min_rv.c`, `shim_min_arm.c` | an eighth of the work block, then an unmapped page |
| `run/shim/shim_x86.c`, `Testing/programs/cli/cli_x86.c` | an eighth of the work block (108 MiB), then unmapped memory. **Were too small** for growing lists: 15 MiB; a longer output crashed. `Testing/nano/memory/grow/test.py` runs an output of 2^24 + 3 bytes |
| `Testing/programs/uefi/boot.c`, `drivers/drivers.c` | 15 MiB are accepted, 96 MiB lie free in the program's own window before the work block, which has 896 (or 128) MiB. **Less than an eighth of 896**, but enough: a list of more than 2^26 numbers needs a block of 1 GiB. More than 15 MiB is reported as a stop |
| `Testing/programs/drivers/box.c` | 16 MiB for 64 MiB of work |
| `Testing/nano/v2self/codelimit/ktime.c` | **too small, not changed**: 3 MiB, then unmapped memory; it measures small programs |
| `run/nanorun.c` | an eighth of the work block, at most 32 MiB; more runs into its own work block and is an assertion failure |
| `Testing/bench/nano-compile/nanorun_prof.c` | 2^21 bytes; more is an assertion failure |
| `Testing/asm-arm` (hand-written sort, not compiled by nano) | fixed address with free RAM behind it |
| `selfrun.py` | **was too small**: the size its caller gave (cap_regress.py 512 KB, fixpoint.sh about twice the code). Fixed: at least an eighth of the work block |
| `rvtrace.py` | **was too small**: 1 MiB (an overrun raised an error). Fixed: an eighth of the work block |
| `cg_test.py`, `v2b_test.py` | **too small on purpose, not changed**: exactly the expected output, then guard bytes that are checked. 2 MiB for each of the many cases would not fit the test image |
| `Testing/nano/driver.c`, `nano_test.py` | **too small, not changed**: 8 bytes. They run the first compiler (one 64-bit result), whose sources are no longer in the tree |
| `cleanstop/stop_host.c` | a parameter: 4 MiB by default, 100 bytes for the example above |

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

# CODE_SIZE_2: smaller code for the next features

Branch `keep_round1_codesize2`, base b05e1272. Built and proved on all targets: steps A and B. `Spec/`, `svF`, `stF`, `memoryNeeded`, the
headlines and the clean-stop statements are unchanged as text. Limits for one program: RISC-V 1,048,576 B (jump reach), x86-64 2,097,152 B.

## 1. Result

| | self_X RISC-V | self_X x86-64 | C (RISC-V) | self_A (RISC-V) | self-compile |
|---|--:|--:|--:|--:|--:|
| before | 845,916 | 1,600,932 | 760,436 | 821,380 | 2,472 M instr. |
| step A: K, PRO, X | 762,556 | 1,396,097 | 688,836 | 740,020 | 2,324 M |
| **step B: + groups, N** | **686,576 (−19 %)** | **1,255,201 (−22 %)** | **618,868** | **666,320** | **2,211 M (−11 %)** |

Free now: 362 KB of RISC-V jump reach and 842 KB of the x86-64 buffer.

| step | change | where |
|---|---|---|
| K | constants in 11-bit pieces, 1 to 11 words (was 1 or 17) | `g23`, `g73`; `Expr`, `ExprExact`, `SafeRun` |
| PRO | def prologue with one room check (6 words, was 12) | `g38`; `CallA`, `RoomRun` |
| X | x86-64 translator: no `mov r, r` before a shift in place, `mov` for a copy, `xor` for zero | `JX86`, `XStep` |
| groups | the constants and locals at the FRONT of the operands of a call, prim or tuple are pushed behind one room check | `g74`..`g78`; `Grp`, `GrpRun` |
| N | name table: 13 constants per call, one group (was 6 nested calls) | `names/gen_names.py` |

Hand-written Lean: 1,661 lines added, 667 removed. No target proof (Sail, DeepMind) changed; Kraken's only for X.
A group runs what the single pushes ran: `svLF_ld` proves that its semantics is the operand-by-operand one, so memory needs stay. A new kind of
leaf word is one more constructor of `PushW.PW` and one case each in `pwB`, `pwJ`, `pwV`, `leafN`; a new prim needs nothing.

## 2. Speed

x86-64, 28 kernels: RISC-V instructions −5.4 % (A), −6.5 % (A and B); native time −3.9 %, **−6.4 %** (geometric means). Slowest: collatz +1.1 %; best:
fnv1a −24 %, sieve −16 %. Native self-compile: 0.24 s → 0.22 s (A) → 0.20 s (A and B). Every kernel: `codelimit/kernels_2026-12-27.txt`.
Times are means over 16 code positions, because alignment alone moves the same code by up to ±22 %. At one fixed position `wc` looks 14 % and
collatz 12 % slower; over the positions `wc` is 4.9 % faster. So the `wc` slowdown of phase 1 is alignment, not real.

ARM (the proved path: JArm on Gen's output; instruction counts under qemu, hardware times NOT measured), 28 kernels: step A −2.6 %, A and B
**−4.0 %** (geometric means), none slower; code −8.1 %. Best sieve −12.5 %, kadane −12 %. This is with JArm's atom `li` on the 11-bit pieces
(`e30`..`e34`; branch keep_round1_armli). Without it (d7f55da5) JArm did not turn the pieces into `movz` / `movk`: −2.8 %, fnv1a +10.0 %.
Self-compile on ARM: 2,675 M → 2,387 M instructions (−10.8 %; 2,406 M without the change to `li`).

## 3. Checks

On d7f55da5 (steps A and B on b05e1272), every step of `main_checks.sh` with ROOT, X86, ARM, KERNELS, FEAT passes: the RISC-V, ARM and x86-64
headlines with their axiom lists, `leanchecker`, selfhost, fuzzers, kernels, cleanstop. Skipped: prelude_reexport (no `leanexport`), nk_lean, probes.
arm, fuzz_lean and fuzz_feat failed first on missing setup (DeepMind's model, `~/.elan/bin/lean`) and passed when re-run with it.
Against b05e1272: least memory, status and output equal to the byte in 120 runs (`memcheck.py`) and on 60 programs with operand runs nested 1 to 6
deep (`grpmem.py`); 1,300 files under Testing: 680 the same on 4 inputs, 619 rejected by both, 1 too slow in both; 400 fuzz programs, no regression.
Clean stop: the exact boundary of a group is tested (`programs/cleanstop/grp.lean`), same work size as before.

With wave1 (b7e519d8) merged, C is 646,416 B (wave1 alone 795,780). That merge (5214d122) passes the same steps; ARM was not run on it.
Build time, cold, 4 cores, b05e1272 → d7f55da5: `Joint JointLean CleanStop` 385 → 398 s (+3.4 %), X86K 36 → 36 s; the root package was not compared.
**When merging**: `SelfInPath.lean` and
`SelfInQuiet.lean` name C's defs by index AND hold hand-written lemmas: take the side with the hand edits, then run `selfin_update.sh` with THAT
side's `self_S_input.txt`. Only the root step builds them.

## 4. Considered and not built

* **Withdrawn: 580 KB / 1.08 MB** (phase 1's recommendation: bnew, bget, bset, bpush as shared copies, HR). It makes kernels slower:
  isort +60 %, histogram +45 %, editdist +23 %. Sharing only bnew and the release code saves 16 / 22 KB: not worth a new kind of proof.
  Do not plan with those two numbers.
* **Pushes as a shared helper (HP)**: 426 / 881 KB, but the self-compile takes 0.59 s instead of 0.25 s.
* **T, results in t0 instead of on the stack** (prototype with HR, K, PRO, X and full groups): 498 / 921 KB, 1,839 M instructions, 0.19 s
  (−89 / −178 KB against the same without T). `svF` / `stF` would change (fewer room checks): ask first. About 2,500 lines.
* **Every run of leaves, not only the front one**: 692 instead of 706 KB (K, PRO, X; without N). The front run gives 81 % of the saving with one
  proof case. **Groups through nested pairs** `(a, (b, c))`: 4 / 7 KB more.
* **One room check per def**: 110 / 193 KB at most, but some runs would need more memory: the rules forbid it.
* x86-64: joining a check with the jump behind it (69 KB) breaks "one block per J instruction" in the x86 proofs.

## 4a. If B2 comes near 900,000 bytes: `bset`, `bpush`, `bget` as shared routines (2026-12-29, measured, NOT built)

The frees brought routines that are called by one `jal ra` (`free` word 11, `bnew` word 16, `Nano/Run/AllocCode.lean`). The same for the list
operations, native prototypes on 955b9be9, each compiling itself to the same bytes:

| shared | B2, bytes | compile time against stage 3 | 28 kernels: mean / worst |
|---|--:|--:|--:|
| none | 737,256 | +8.9 % | 0 |
| `bset` | 719,836 | +9.5 % | +0.2 % / +2.0 % |
| `bset`, `bpush` | 716,652 | +9.6 % | +0.8 % / +3.6 % |
| `bset`, `bpush`, `bget` | 656,960 | +12.5 % | +1.2 % / +6.2 % |

These are RISC-V INSTRUCTIONS, not times. Section 4 withdrew a similar change because kernels became up to 60 % slower: measure the native time of the
kernels before building this.

Proof pattern: the routines stand behind `bnew` (words 45, 55), with a `jalr x0, ra` behind the words that `fin3_bset` / `fin2_bpush` describe
already. One lemma per number of operands (`Fin2S`, `Fin3S`, and `Fin2Cap` for a full list) says that a `jal ra` to such words does what the words do;
`Fin2S` / `Fin3S` must then allow ra to change. A trial of `bset`, `bpush` built up to `CapNode.lean` (the node theorem); the files above it were
not tried.

## 5. Fallback: self_X as two programs

* No theorem needs self_X as one program: `nano_theorem_x86` is about the Lean function `compileNanoX86` (`e126` after the front end), and
  the self-compilation theorems (`Cert.sem_C`, `self_correct_C`) are about C's text without the x86 back end.
* Two programs (C, then JX86 on C's RISC-V bytes, as `nanoc.sh` does) gave the same x86-64 bytes on 577 files (252 accepted, 325
  rejected by both).
* The lemma to write: `e125 (mC x) = genNanoX86 x` when the right side is not empty (JX86 reads back from C's bytes the words that Gen wrote).
  About 60 lines; it does not exist yet.
* Splitting touches only tests: `native_x86/test_jx86.sh` (steps 3 and 4), `parcap/self_x_pad.sh`, `fuzz/feat_branches.sh`.
* Gain now: about 68 KB RISC-V and 125 KB x86-64. C alone stays 90 % of the size.

Tools in `Testing/nano/v2self/codelimit/`: `proto2.sh WORK base`, then `proto2.sh WORK none` measures the checked-in sources (the other flags patch the
sources of b05e1272); `ktime.py`, `kpad.py` (kernels), `grpcap.py`, `grpmem.py` (groups), `size_split.py`.
`memcheck.py` (least memory; it also built `nanorun_b` for `grpmem.py`, `ktime.py`, `kpad.py`) and `widecheck.py` (every file under Testing) are deleted, last at 197694670.
At that commit `proto2.sh WORK base` stops: today's compiler refuses `X.txt` (C and the x86-64 back end in one program), so there is no base to compare with.

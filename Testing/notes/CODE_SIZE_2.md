# CODE_SIZE_2: smaller code for the next features

Branch `keep_round1_codesize2`, base b05e1272. **Phase 1: prototypes and measurements only. No proofs; the compiler is unchanged.**
Tools in `Testing/nano/v2self/codelimit/`: `proto2.sh WORK base`, then `proto2.sh WORK FLAGS`; `memcheck.py`; `size_split.py` (now also
x86-64 bytes). Limits for one program: RISC-V 1,048,576 B (jump reach), x86-64 2,097,152 B (output buffer).

## 1. Where the bytes go (self_X on the base: 845,916 B RISC-V, 1,600,932 B x86-64)

| | RISC-V | x86-64 |
|---|--:|--:|
| push of a local | 267,240 (31.6 %) | 507,756 (31.7 %) |
| push of a constant, short / 64-bit | 170,172 (20.1 %) | 315,983 (19.7 %) |
| bnew, bget, bset, bpush, input byte, inline | 145,432 (17.2 %) | 276,435 (17.3 %) |
| right operand in a register (d1) | 76,068 (9.0 %) | 144,505 (9.0 %) |
| pop into a local | 46,212 (5.5 %) | 92,424 (5.8 %) |
| def prologue and epilogue | 46,408 (5.5 %) | 86,436 (5.4 %) |
| the rest | 94,384 (11.2 %) | 177,393 (11.1 %) |

C alone (without the x86 back end) is 760,436 B and 1,438,783 B.

## 2. Prototypes

| flag | change |
|---|---|
| HR | bnew, bget, bset, bpush, input byte, release: one shared copy behind the start stubs, called with `jal ra` |
| K | constants in 11-bit pieces, 1 to 11 words (was 1 or 17) |
| PRO | prologue: one room check for ra, s0 and the locals (6 words, was 12) |
| CO | one room check for a run of constant / local operands of a call, prim or tuple |
| X | x86 translator: no `mov r, r` before a shift in place; `mov` for a copy, `xor` for zero |
| N | name table `j9`: six constants per call |
| T | one-word results stay in t0, pushed only when they must be kept |
| HP | the push itself is a shared helper |

Time: C compiling its old source as native x86-64 code, best of 9 (HP: best of 7), process start included. Instructions: same job on RISC-V.

| flags | self_X RISC-V | self_X x86-64 | instructions | time |
|---|--:|--:|--:|--:|
| base | 845,916 | 1,600,932 | 2,472 M | 0.25 s |
| X | 846,604 | 1,489,741 | 2,472 M | |
| K | 779,924 | 1,477,265 | 2,403 M | |
| PRO | 832,192 | 1,575,779 | 2,393 M | |
| HR | 714,948 | 1,364,101 | 2,542 M | 0.29 s |
| HR K PRO X | 663,424 | 1,237,349 | 2,394 M | 0.27 s |
| HR K PRO X CO | 587,580 | 1,098,644 | 2,273 M | 0.24 s |
| **HR K PRO X CO N** | **579,640 (−31 %)** | **1,082,434 (−32 %)** | 2,273 M | |
| T HR K PRO X CO | 498,408 (−41 %) | 920,938 (−42 %) | 1,839 M | 0.19 s |
| HP HR K PRO X | 426,072 (−50 %) | 881,476 (−45 %) | 2,865 M | **0.59 s** |

Checked for every row: fixpoint of C on RISC-V code, of the translator and of self_X on x86-64, and the old C compiled by the new one gives the
old output. ARM fixpoint for five rows (self_A 718,932 B → 567,108 B with HR K PRO X CO). Least work memory, to the byte, 40 programs × 3
inputs: **identical in all 120 runs** for HR K PRO X CO (status and output too); T: 83 runs need 8 B less, 37 the same.
Not run yet: the wide comparison (753 files), the fuzzers, any Lean build.

## 3. Does self_X have to be one program? No

* No theorem needs it. `nano_theorem_x86` is about the Lean function `compileNanoX86` (`e126` after the front end). The self-compilation
  theorems (`Cert.sem_C`, `self_correct_C`) are about C's own text without the x86 back end.
* Only tests need one text: `native_x86/test_jx86.sh` (steps 3 and 4), `parcap/self_x_pad.sh`, `fuzz/feat_branches.sh`.
* Two programs (C, then JX86 on C's RISC-V bytes, as `nanoc.sh` does) give the same x86 bytes: 577 sample files, 252 accepted and 325
  rejected by both, no difference.
  To let the headline speak about that output, one lemma is needed: `e125 (mC x) = genNanoX86 x` when the right side is not empty. About 60 lines.
* Gain: 85 KB RISC-V, 162 KB x86-64 (10 %), not more, because C itself is 90 % of self_X. With all queued features (+185 KB at today's density) C
  alone would be at about 945 KB and 1.79 MB: inside both limits, 90 % and 85 % full. The translator's input limit (2^20 B) equals the jump limit.

## 4. Ranking (lines are estimates; d1 was 1,800 added and 1,430 removed hand-written lines)

| | saves RISC-V / x86-64 | est. lines | saved bytes per line, both | headline closure |
|---|--:|--:|--:|---|
| two programs | 85 / 162 KB (moved out) | 60 | 4,100 | unchanged |
| K | 66 / 124 KB | 250 | 760 | unchanged |
| X | −0.7 / 111 KB | 150 | 740 | unchanged |
| HR | 131 / 237 KB | 700 | 530 | unchanged |
| N | 8 / 16 KB | 60 | 400 | unchanged |
| CO | 76 / 139 KB | 800 | 270 | unchanged |
| PRO | 14 / 25 KB | 200 | 190 | unchanged |
| T, after the others | 89 / 178 KB | 2,500 | 110 | **`svF`/`stF` change** (fewer room checks): ask first |

HR, K, PRO and CO keep every stack position and every room decision, so `svF`, `stF` and `memoryNeeded` should stay as they are (the memory
test agrees). The target proofs (Sail, DeepMind, Kraken) are stated per J instruction, so only X touches one of them (x86).

Not recommended:
* **HP**: smallest code, but 2.4 times slower on x86-64 (a call and an indirect jump per push). Keep as a reserve if space ever matters more.
* **One stack check per def**: 110 KB / 193 KB at most after CO, but it asks for the deepest path at entry, so some runs would need more memory. The
  rules forbid that.
* `let x := leaf` alone: +2.4 KB (the extra compiler code costs more than it saves). T contains it. The left-overs of d1 for
  `bget`/`bpush` operands are covered by CO and T.
* x86-64: joining the check with the jump behind it: 69 KB after CO, but it breaks "one block per J instruction" in the x86 proofs.
* Shared helper defs in C's source beyond N: not prototyped. The next largest defs after `j9` are 9 to 11 KB each.

**Recommendation:** K, X, HR, PRO, CO, N in one batch with one regeneration (about 2,200 lines): 580 KB and 1.08 MB, 55 % and 52 % of the limits.
With the queued features, scaled by the same factor: about 710 KB and 1.32 MB. Add the two-program lemma only if one program gets tight again.
T is the next step after that, mainly for speed (−19 % instructions).

## 5. Speed of the kernels: the hot prims stay inline (this replaces HR in sections 2 and 4)

`ktime.py`: the 28 programs of `Testing/programs/kernels`, native x86-64, against the base. Noise between two runs of the same code: up to 5 %.

| variant | self_X RISC-V / x86-64 | geomean time | worst kernels |
|---|--:|--:|---|
| HR K PRO X (all prims shared) | 663,424 / 1,237,349 | +6 % | isort +60 %, histogram +45 %, editdist +23 % |
| same, bget and bset inline | 721,516 / 1,331,113 | +3 % | base64 +22 %, histogram +17 %, varint_dec +17 % |
| K PRO X (nothing shared) | 766,888 / 1,404,444 | −2 % | wc +11 to +15 %, with 4 % fewer instructions |
| **step A: only bnew and the release code shared, K PRO X** | **750,724 / 1,382,348** | −5 % | splitmix +2 % |
| **step B: the same, CO N** | **667,780 / 1,228,867** | −9 % | wc +3 to +7 % |

ARM: only qemu here, so instruction counts but no hardware times.

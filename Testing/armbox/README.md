<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
# The box on AArch64: runs in QEMU. Nothing here is proved yet.

Kernel in EL1, programs in EL0, one processor, QEMU `virt`. The decision is
`../restricted/Box/Program.lean`, unchanged, compiled by nano (`decide.sh`). The plan for the proof:
`PLAN_PROOF.md`, with a trial on the Sail ARM model in `trial/`.

    apt-get install qemu-system-arm qemu-user-static gcc-aarch64-linux-gnu      # no Lean needed
    ./run.sh            the ordinary program
    ./test.py           117 programs, each followed by the ordinary one; the timer at 69 moments of two more;
                        the page tables of the built image (CPU=cortex-a53 too)
    ./planted.py        18 mistakes put into the adapter; each must make a test fail
    ./check_tables.py SYSTEM.elf     every entry of the three tables against the list of what is meant
    ./decidecheck.sh    400 cases: nano's AArch64 code = its RISC-V code
    ./count.sh

| file | what | instructions |
|---|---|---:|
| `adapter.S` | all that the rest needs from the processor: start, page tables, down, up, vectors, fresh memory and registers, time limit | 205 (+ 12 KiB of tables) |
| `kernel.S` | the loop over programs and requests, copy, carrying out, the end lines | 110 |
| `drivers.S` | serial line, virtio disk: trusted | 111 |
| nano's `decide` | | 1205 |

RISC-V (`../restricted`), for comparison: `box.S` 136, `kernel.S` 136, `drivers.S` 131; its kernel runs
one program, this one runs a list.

## The adapter
    box_start()          once
    box_new(x0 = i)      window wiped, program i copied in, registers 0, sp = end of window, time limit set
    box_run() -> x0      0: it called (svc)   1: its time is up   2: any other exception
A program: x17 = request, x10 x11 x12 = its words, x10 = answer. These are the slots that
`Box/Program.lean` reads, so its input is the save area as it is.

## Memory
| addresses | EL1 | EL0 |
|---|---|---|
| 0 .. 1 GiB, devices | read, write | nothing |
| 0x80000000, 2 MiB: our code, tables, nano's code, programs' images | read, execute | nothing |
| 0x80200000, 2 MiB: our data | read, write | nothing |
| 0x80400000, 64 KiB: the window | read, write | read, write, execute |
| 0x81000000, 16 MiB: nano's work area | read, write | nothing |
| everything else; all upper addresses | not mapped | not mapped |

## What is switched off for EL0
| what | setting | why | test |
|---|---|---|---|
| floating point, vector, SVE, SME registers | `CPACR_EL1 = 0` | nothing to clear between programs | `fp_*` |
| counters and timers (`cntvct`, `cntpct`, `cntfrq`, `cntv_*`, `cntp_*`), event stream | `CNTKCTL_EL1 = 0` | no clock; the time limit is ours | `off_mrs_x2_cntvct_el0`, `off_msr_cntv_ctl_el0_xzr`, .. |
| performance counters | `PMUSERENR_EL0 = 0` | a clock | `off_mrs_x2_pmccntr_el0` |
| debug channel | `MDSCR_EL1.TDCC = 1` | a channel to outside | `off_mrs_x2_mdccsr_el0` |
| cache instructions by address | `SCTLR_EL1.UCI = 0` | timing channels, not needed | `off_dc_civac_x1`, `off_ic_ivau_x1` |
| `dc zva`, `ctr_el0` | `DZE = 0`, `UCT = 0` | not needed | `off_dc_zva_x1`, `off_mrs_x2_ctr_el0` |
| `daif` | `UMA = 0` | EL0 must not mask the timer | `off_msr_daifset_3` |
| `wfi`, `wfe` | `nTWI = nTWE = 0` | not needed | `off_wfi`; **wfe: QEMU does not trap it, no test** |
| stack alignment | `SA0 = 1` | | **QEMU does not check it, no test** |
| pointer authentication, MTE, MOPS, LS64, `tpidr2_el0`, `scxtnum_el0` | the other `SCTLR_EL1` bits: 0 (`TSCXT` 1) | not needed | none of its own |

Cannot be switched off from EL1: `RNDR` (random numbers). `box_start` refuses such a processor (the
`cpu max` run of `test.py`). It also refuses activity monitors (no test).

Left on and cleared for each program: `x0`..`x30`, `sp`, the flags, `tpidr_el0`, `tpidrro_el0`, the
window. The other state bits that EL0 can set (SSBS, DIT, TCO) start at 0 with the saved flags.

## What QEMU cannot test
| what | set in | what QEMU does | what it would need |
|---|---|---|---|
| `wfe` from EL0 traps | `SCTLR_EL1.nTWE = 0` | runs it as a hint, no trap | a real core or another simulator |
| `sp` not 16-aligned faults | `SCTLR_EL1.SA0 = 1` (EL1: `SA`) | no check | the same |
| cache cleaning before each entry (`dc cvau`, `ic iallu`) | `box_run` | has no caches: leaving it out changes nothing | a real core |
| `tlbi` at start, barriers after system register writes | `box_start` | behaves as if always in order | a real core |
| the other `SCTLR_EL1` bits at 0 (pointer authentication, MTE, MOPS, LS64, `tpidr2_el0`, `scxtnum_el0`) | `SCTLR` | could be shown on some cores; no test written | tests with `cpu max`, which the start refuses for `RNDR` |
| speculation, timing | nothing is done | not modelled | not a test question |

## Differences from the RISC-V box
- The time limit (1 s) is for the whole program, not for each stretch between requests: a program that
  asks for ever is stopped too.
- A list of programs, one after another. How each ended is a line `[end exit|timer|fault N]`.
- nano's work area is not executable, and our code is not writable.
- `exit` prints the code; QEMU's status is 0 after the last program, 99 if our code gave up.

## Limits
- QEMU only. QEMU has no caches: the cache cleaning before each entry is not tested by anything.
- The list of what EL0 can see was made by hand from the architecture, for ARMv8.0 to 8.2 cores. A
  newer core can add registers that EL0 may read: each core needs that check.
- Nothing about timing or other leaks through the processor.
- A write that fails may leave that block (one the program may write) in any state, as on RISC-V.
- The decision is compiled by two nano steps run under `nanorun` (a plain interpreter in C, trusted
  here): Gen (`B2.bin`) and then `e64`. That is the proved route `compileNano`; `decide.sh` was compared
  once with a build of `e71` itself (same bytes). No certificate for this program yet.

## The timer
The limit of one program is swept from 1 tick of the counter to about 20 million while it prints and
reads and writes blocks, and while it exits at once. Wherever the timer fires: lines come out whole or
not at all, blocks are old or new, and the next program runs rightly. The test asserts that the sweep
reached different moments. QEMU takes interrupts between blocks of translated code, not at every
instruction.

## Found by the tests
The tables are in a code section, where the assembler pads with `nop` words; these are valid
descriptors. The first version so mapped pages beyond the window. Kept as tests: `read_past_window`,
`check_tables.py`, and two planted mistakes.

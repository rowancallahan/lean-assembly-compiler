<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
# Plan for the proof of the AArch64 box

Nothing about the box is proved. A trial on the Sail model (last section) built parts of the model.
Sizes and efforts marked "guess" are guesses.

## What has to be said (the same three things as on RISC-V)
1. One step from EL0, for ANY instruction word and any interrupt, ends in EL0, or in EL1 at
   `VBAR_EL1 + 0x400/0x480/0x500/0x580`. It changes no system register that decides rights
   (`SCTLR TTBR TCR MAIR VBAR CPACR CNTKCTL MDSCR PMUSERENR` ..), and never reaches EL2 or EL3.
2. It writes no memory outside what the page tables give EL0 (the 64 KiB window).
3. Our kernel: safety (no forbidden block changes, no panic, not stuck), then `Alike`.

## The models
| model | system instructions, exceptions, page walk | can carry 1 and 2? | nano's code proved on it |
|---|---|---|---|
| Sail ARMv9.4-A, Lean (removed at `f1b60189`, `Arm/model`) | yes: `AArch64_CheckSystemAccess`, `_TakeException`, `_ExceptionReturn`, `_S1Translate`, `__TopLevel` | yes, the only one | no (the proofs were removed with it) |
| DeepMind arm64 @ b0f729a | none: user mode; `svc` is a Lean function; memory has a permission per byte; every other system register is `.Exception` | no | yes, `compileNano` |
| DeepMind `code-verification` main (f7d4b32, 2026-12-30), `asm-verify/Arm64/Trusted/SystemISA` | EL0..EL2 exceptions, `ERET`, a few system registers; page walk and devices behind an abstract bus; EL3 not modelled | **no**: an encoding it cannot decode is taken as UNDEFINED (a trap) | no (our proofs are on b0f729a) |
| Kraken AArch64 + our `ArmTables.lean`, `Arm.lean` | none: we answer its access requests with our own `walk` | no | no |

Why DeepMind (pinned) and Kraken cannot: a word they do not model stops the machine. "Nothing bad
happens" then holds for exactly the words a real core would still execute. The newer DeepMind
SystemISA turns such a word into a trap, which assumes what is to be proved. A theorem over any of
them is about the programs they model, not about any machine code. SystemISA could carry our own
code (start, down, up); moving there means porting `Arm/apc`.
(Others prove ARM64 code on DeepMind's newer model, e.g. github.com/SamuelSchlesinger/tcp-lean.)

What each one lacks:
* **Sail**: size (about 590,000 lines). GIC and generic timer only in part; no UART, no virtio; no
  caches, and I found no TLB lookup (every access walks the tables). It chooses IMPDEF and
  UNPREDICTABLE behaviour its own way. Interrupt pending uses `undefined_bool`: good for "at any
  moment", but the theorem quantifies over those choices.
* **DeepMind**: EL0/EL1, translation, exceptions, interrupts.
* **Kraken**: the same, and all system instructions. From `ArmTables.lean` we can reuse the shape of
  `walk` and its lemmas; its tables are 4 levels of 48 bits, ours 3 of 39 with 1 GiB and 2 MiB blocks.

## Proposal
**One theorem on Sail.** A second, hand-written model of the boundary (DeepMind plus "the ~25 system
instructions of `adapter.S`" plus exception entry) would cover our own code cheaply, but it cannot
give statement 1: it would assume that any other word traps.

0. **Trial first**: done, see the last section.
1. **Any EL0 word** (statement 1). On RISC-V `keeps` did most of this. On ARM a write of a system
   register is reachable from `MSR` and is stopped only by a test of `PSTATE.EL` in each accessor, so
   it is not a pure "who writes what": about 2,850 generated accessors need "at EL0: traps, or writes
   only an EL0 register". Floating point, SVE, SME (about 150,000 lines of the model) trap by
   `CPACR_EL1`; `keeps` over them avoids having to prove that.
2. **Writing** (statement 2): every store goes through the translation; compute the walk of our fixed
   tables once. The tables are bytes of the image, so there is nothing of them to check by hand.
3. **Down, up, vectors**: 205 instructions, run one by one on Sail (as `Restricted/Way*.lean`).
4. **Kernel loop** (110 instructions) and `NanoDoes`: nano's 1,205 words compute `Box.m`. The cheap
   way is the DeepMind theorem plus "one step on DeepMind = one step on Sail" for the ~27
   instruction forms that `e64` emits, in EL1 with our tables. (A bridge of this kind existed,
   `Arm/apc/Bridge*.lean`, removed.)
5. `Safety`. Then secrecy: **two runs with the same schedule of time** give the same results. The
   RISC-V statement is being rewritten in this form; `Alike` in `Restricted/Kernel.lean` is not to
   be copied.

Sizes (guess, from RISC-V's 2,300 lines for any-word, 5,800 for the way, 6,400 for the kernel):
1: 5,000 to 15,000 lines; 2: 1,500; 3: 6,000; 4: 6,000 plus the bridge
2,000; `Alike` not estimated. Builds: the full model about 2 hours one job at a time on 16 GB
(measured earlier, 6,900 s).

## Shared with the RISC-V proof
Unchanged: `Box/Interface.lean`, `Box/Program.lean`, `Decide.lean`, `Proof.lean`, `Nano.lean`
(`encode` fits as it is: 50 words, request number at index 17, its words at 10..12).
Same shape, written again over ARM's state: `Restricted/Kernel.lean` (`Image`, driver contracts,
`Step` with `time`, `Boot`, `Fits`, `Safety`). Not `NanoDoes`: RISC-V's text is false as written
(a register that the model reads was missing among its premises) and is being repaired; nor `Alike`. Differences: the pc is word 31,
`svc` has already advanced it (`answerP` changes only x10); a list of programs, so also "each program
starts from one fixed state". (Start with one program, as on RISC-V.)
The adapter is then `Box.Adapter`: `enter` = the run from `box_run` to its return, `call` = (x17, x10,
x11, x12), `answer` = set x10; `Adapter.Good` is the theorem still open on RISC-V too.

## Each assumption, and how it is to be proved or met
| assumption | how |
|---|---|
| `NanoDoes`: from `decide`, nano's code computes `Box.m`, stays in its code in EL1 and can always step | DeepMind theorem + the bridge. Premises to be met at the call, each by a kernel lemma: code executable, input readable, output and work writable, all in 0x80000000..0xC0000000; x0..x4 and x30 as `armMapping` says; 8-alignment; and **every register that a Sail step reads on the way** (PSTATE, SCTLR, TCR, MAIR, TTBR, the feature and debug registers): list them from the proof of one step before the statement is written |
| `Boot`: EL1, MMU off, registers present | registers our start code writes: proved from the code. Those it only reads or never touches: assumed (next section), listed by name. A witness state shows `Boot` can be met |
| the model's `undefined_*` choices, interrupt pending | the theorem is for every choice source; nothing assumed |
| drivers `blk_init`, `blk_io`, `putn`; only their queue and buffer change (DMA) | assumed, as on RISC-V; the owner reads the contracts |
| the timer interrupt reaches EL1 and GIC `IAR` reads 27, else the kernel panics | contract of the GIC: assumed |
| `SystemAccessTrap`, `TakeException` keep the rights registers and end in EL1 at `VBAR_EL1 + off` | proved by hand (the trial assumes the first) |
| the model's `while` loops (27 in V8Base, through `repeatM`) | not checked whether they can be reasoned about; if not, each loop on a path is an assumption |
| image bytes = linked image | a script, as on RISC-V |
| cache, TLB | not in the model: by hand |

## What the owner would check by hand
* The statement: `Boot`, the driver contracts, `Safety`/`Alike`.
* **State the firmware leaves in EL2 and EL3, which our code cannot read.** The largest hand check.
  QEMU `virt` as run here has neither level. On a board with both, an EL0 program must not be able
  to get there, and EL1 must get its own traps. Bit positions from the model's accessors:
  | register | must be | else |
  |---|---|---|
  | `SCR_EL3` | NS (0) = 1, NSE (62) = 0 | another security state |
  | `SCR_EL3` | RW (10) = 1 | EL2/EL1 would be AArch32 |
  | `SCR_EL3` | IRQ (1) = 0, FIQ (2) = 0, EA (3) = 0 | the timer or an abort goes to EL3 |
  | `SCR_EL3` | TWI (12) = 0, TWE (13) = 0 | `wfi`/`wfe` go to EL3 |
  | `HCR_EL2` | the value 0x80000000: RW (31) = 1, all else 0 | |
  | in particular | TGE (27) = 0, IMO (4) = 0, FMO (3) = 0, AMO (5) = 0 | EL0's traps or our interrupts go to EL2 |
  | in particular | VM (0) = 0, DC (12) = 0, E2H (34) = 0, TWI (13) = TWE (14) = 0 | a second translation, other regimes |
  | `MDCR_EL2` | TDE (8) = TDA (9) = TPM (6) = 0 | debug and counter traps to EL2 |
  | `MDCR_EL3` | TDA (9) = TPM (6) = 0, SDD (16) = 1 | the same to EL3; secure debug |
  | `CPTR_EL3` | TFP (10) = 0 | an FP trap goes to EL3 instead of our vector |
  Also: external debug off (`EDSCR`), and the GIC's interrupt groups set so that interrupt 27 is an
  IRQ for EL1. This list is from the model's names and my reading of the architecture; it is not
  derived from the proof yet. The proof's `Boot` will say which of these it really uses.
* **The model is the chip**: its list of features and IMPDEF choices against the core used; errata;
  caches and TLB (the cache cleaning before each entry is outside the model); speculation.
* **What EL0 can read** on that core (the table in `README.md`): needed for `Alike`.
* GIC, timer, UART, disk: devices. For safety the timer may do anything; that it does stop a program
  is a separate claim (as `timer_fires`), and needs the GIC, which the model has only in part.
* That the bytes in the proof are the linked image (a script, as on RISC-V).

## The trial (2027-01-01, 16 GB, 4 cores, Lean 4.35.0-rc3, one `lean` job at a time)
Code and how to run it: `trial/`. The model is the one at `f1b60189`; no declaration is changed.
A "slice" holds the declarations that a chosen root reaches, each copied as it is.

**Answer on size: yes, 16 GB is enough; 32 GB is not needed.** Whether the whole "any EL0 word"
theorem goes through is **not shown**; nothing found says that it cannot.

| (a) build | lines | time | peak of one `lean` |
|---|---:|---:|---:|
| `AArch64_CheckSystemAccess`, add-immediate and load-immediate classes | 20,000 | 242 s | 3.0 GB |
| all that `AArch64_AutoGen_SysRegWrite` reaches | 70,000 | 569 s | 2.9 GB |
| all that `AArch64_AutoGen_SysRegRead` reaches | 92,000 | 711 s | 3.0 GB |

The giants themselves elaborate at 2.6 and 3.0 GB (recorded earlier with an older set-up: 6.7 and
12.3 GB).

**(b) `keeps`** ("writes no rights register; `PSTATE.EL` stays or becomes 1"), a cut-down ARM copy
of the RISC-V tactic:
| root | monadic functions | proved | time |
|---|---:|---:|---:|
| add-immediate class | 10 | 8 | 9 s |
| `CheckSystemAccess` | 217 | 177 | both: 473 s, |
| load-immediate class | 673 | 579 | 3.3 GB |

The failures of the larger two go back to 13 functions with no failed callee: `for`/`while` loops (no
rule in the cut-down tactic), one whole-`PSTATE` write, one time-out (`SPEBranch__1`: join points are
copied, which the real tactic must not do), and one **true** write of a rights register
(`DBGDSCRint_write` writes `MDSCR_EL1`: debug state only, to be excluded by hand).

**(c) the two giants are not unfolded by any proof.** Each is a chain `if encoding then accessor`.
A script reads the model's text and writes the list of pairs; Lean proves the model's function equal
to the fold over that list, by `rfl`:
| | arms | equal to the model's definition | time, memory |
|---|---:|---|---|
| write | 667 | proved | 14 s, 1.9 GB |
| read | 888 | proved (axioms: the three standard ones) | 5 s, 1.7 GB |

Putting 667 per-accessor facts together: 5 s (measured with a stand-in premise for the facts).

Then each accessor alone, for a run that starts at EL0:
| | tried | proved | not |
|---|---:|---:|---|
| write | 566 of 667 (the other 101 are further copies of tried array registers) | 519 | 47: interrupt controller (21), time cap (14), `get` of the whole state (8), `DIT`/`SSBS`/`TCO` writes that EL0 may make (3), one loop |
| read | 445 of 888 (one of each register) | 417 | 28: interrupt controller (14), time cap (13), 1 other |

The failures are rules the tactic lacks, or its time cap; none was examined far enough to say that
the property holds there. 1.7 s to 22 s for an accessor; one file with all of a giant's reads grew to
8.8 GB, so they go into several files.

**A flaw in what was proved.** The accessor theorems assume "taking a system-access trap keeps the
rights registers and ends in EL0 or EL1" for EVERY target level. For target EL2 that is false, so the
branches that trap to EL2 are not proved. The real statement needs the firmware registers of the
table above as premises (`EL2Enabled` false, or `HCR_EL2`/`SCR_EL3` as listed), carried into each
accessor. The registers are among the unchanged ones, so this fits; it has not been done.

Not in the trial: `MSR`/`MRS` end to end (`CheckSystemAccess` is among the failures above), the
wrappers `AArch64_SysRegRead`/`Write`, `SYS`/`TLBI`, exception entry, the page walk, memory
(statement 2), and every instruction class but the two named.

<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
# Plan for the proof of the AArch64 box

Nothing here is proved or built. I read the model sources; I built none of them. Sizes and efforts
marked "guess" are guesses.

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
| Kraken AArch64 + our `ArmTables.lean`, `Arm.lean` | none: we answer its access requests with our own `walk` | no | no |

Why DeepMind and Kraken cannot: a word they do not model stops the machine. "Nothing bad happens"
then holds for exactly the words a real core would still execute. A theorem over them is about the
programs they model, not about any machine code.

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

0. **Trial first, before anything else** (this decides whether the plan is possible here).
   Build the model; run the RISC-V tactic `keeps` (`Restricted/Gen.lean`: "this function writes no
   rights register") over it, first on `__DecodeA64` down to one instruction class, then on
   `AArch64_AutoGen_SysRegWrite`. Risk: that one definition needs 6.7 GB to elaborate and
   `SysRegRead` 12.3 GB (measured earlier, `ARM_FAST.md`); a proof that unfolds it may not fit in 16 GB.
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
5. `Safety`, then `Alike`.

Sizes (guess, from RISC-V's 2,300 lines for any-word, 5,800 for the way, 6,400 for the kernel):
1: 5,000 to 15,000 lines, and the one that may fail; 2: 1,500; 3: 6,000; 4: 6,000 plus the bridge
2,000; `Alike` not estimated. Builds: the full model about 2 hours one job at a time on 16 GB
(measured earlier, 6,900 s).

## Shared with the RISC-V proof
Unchanged: `Box/Interface.lean`, `Box/Program.lean`, `Decide.lean`, `Proof.lean`, `Nano.lean`
(`encode` fits as it is: 50 words, request number at index 17, its words at 10..12).
Same shape, written again over ARM's state: `Restricted/Kernel.lean` (`Image`, driver contracts,
`Step` with `time`, `NanoDoes`, `Boot`, `Fits`, `Safety`, `Alike`). Differences: the pc is word 31,
`svc` has already advanced it (`answerP` changes only x10); a list of programs, so also "each program
starts from one fixed state". (Start with one program, as on RISC-V.)
The adapter is then `Box.Adapter`: `enter` = the run from `box_run` to its return, `call` = (x17, x10,
x11, x12), `answer` = set x10; `Adapter.Good` is the theorem still open on RISC-V too.

## What the owner would check by hand
* The statement: `Boot`, the driver contracts, `Safety`/`Alike`.
* **State at reset that our code cannot read**: EL2 and EL3 settings (`HCR_EL2`, `SCR_EL3`,
  `MDCR_EL2/3`, ..) that could route a trap elsewhere; no external debug. On a real board this is
  what the firmware left.
* **The model is the chip**: its list of features and IMPDEF choices against the core used; errata;
  caches and TLB (the cache cleaning before each entry is outside the model); speculation.
* **What EL0 can read** on that core (the table in `README.md`): needed for `Alike`.
* GIC, timer, UART, disk: devices. For safety the timer may do anything; that it does stop a program
  is a separate claim (as `timer_fires`), and needs the GIC, which the model has only in part.
* That the bytes in the proof are the linked image (a script, as on RISC-V).

## Needed to start
This container has no Lean (the toolchain download from GitHub was refused, 403) and 16 GB. The proof
work needs an environment with Lean 4.35.0-rc3 and lean-sail; 32 GB would make the model build and
the system-register proofs much less likely to fail.

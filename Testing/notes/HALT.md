# HALT: the machine stops at the return address

Owner-approved Spec change (2026-11-30, c900559 + 83fffca). Final branch `keep_round1_halt2` (= the halting commits rebased onto keep_round1_final-green 6b14e88, which has
no SufOften). The Sail/Main build branch is `keep_round1_halt2-sail` (= halt2 + only the `Nano/Run/JArmStepA.lean` 4.35 fix,
toolchains unchanged). The older `keep_round1_halt` / `-halt-sail` are superseded.

## Spec (frozen in FROZEN.sha256)
* `Spec/Top.lean`: `Halted machine s := machine.step s = none`. `StartCorrect` has two new fields:
  `returnInRam` (ra in `[ramStart, ramEnd)`, 4 bytes) and `returnAbsent` (`observe.memory ra = none`).
* `Spec/Alloc.lean`: `CompileCorrect`/`CompileRuns` end with `∧ Halted machine finishState` (docstring item (5)).
* `Spec/Loader.lean`: the same conjunct in `CompileCorrectLoaded`/`CompileRunsLoaded`.
* `Spec/Implements1.lean`: `Implements1With` gets the premises `⟨ra,4⟩.inRAM → s.mem[ra]? = none`. Its conclusion is unchanged.
* `step = none` still covers both stop and fault. On both Sail models the halt is a model error: lean-sail
  `readByte` throws `OutOfMemoryRange`, and `sailTryCatch` re-throws anything that is not `.User`. No config change was needed.

## Proof structure
* `Nano/Main/HaltFrame.lean`: `absent_preserved` gives `ra` absent at the finish. It follows from the frame clause and
  `outputPresent`/`workPresent`, since an absent byte lies outside both blocks. `HaltsAbsent machine` is the per-machine
  fact. `halted_of` gives `Halted` at the finish.
* Per machine `HaltsAbsent`:
  * RISC-V `riscv_halts` (Nano/Base/Riscv/Back/Halt.lean): `fetch_none` → `run_none` (`run_hart_active` errors).
  * DeepMind `armDM_halts` (Arm/apc/Blocks/HaltDM.lean): `perm = none` → `canExec` false → `fetchMem = none`.
  * Sail ARM `armSail_halts` (Arm/sail/ArmSail/Top.lean, over Arm/proofs/Arm/Halt.lean):
    readBytes4_none → memread_none → fetch_none → ie_none → step_none.
* The generic proofs (`CompileCorrectP`/`RunsP`, `CompileCorrectRV`) are unchanged. `Halted` is added where they
  become Spec statements: `cc_of_P`/`cr_of_P`, `CompileCorrectRV.correctL`, and the Sail/DM final theorems.

## Status
| part | state | where |
|---|---|---|
| Spec + root package (RISC-V, Implements1With, Expr, self-host) | GREEN: full `lake build` 859 jobs, review_axioms OK | slot 6 halt4 @ 2754e3e |
| DeepMind (Arm/apc Blocks.ArmDM*Top, Release) | GREEN: 604 jobs; axioms propext, Classical.choice, Quot.sound | local 4.34.1 @ 2754e3e |
| Sail ARM (Arm.Halt, ArmSail.Top/TopN) | GREEN: 521 jobs, 0 errors; axioms of step_none, armSail_halts, C_correct_armSail and C_runs_native_release_armSail are propext, Classical.choice, Quot.sound | S5 @ halt2-sail 80bc91f + 2 `rfl` (Lean 4.35.0-rc3, the armv9-lean toolchain) |
| Main Joint / JointCloseDM / JointCloseSail | GREEN: Joint 1031 jobs; JointCloseDM+Sail 1530 jobs (lakefile-arm.toml); joint_close_dm/sail and nano_correct_dm/sail axioms propext, Classical.choice, Quot.sound. leanchecker --fresh running | S5 @ halt2-sail content (4.35.0-rc3) |
| rebase onto INTEGRATOR's final green (no SufOften) | done: halt2 @ 299b9ef on 6b14e88, clean (9 commits, no conflicts). DM rebuilt + leanchecker exit 0 on halt2 | |
| root build on halt2 | GREEN: full root build (859 jobs), review_axioms OK, `leanchecker --fresh Nano.Main.RvTop` exit 0 | slot 6 halt5 @ 299b9ef |
| leanchecker | DM: `--fresh` Blocks.ArmDMRelease and Blocks.ArmDMETop clean (~16 min each); HaltDM/ArmDMTop/ArmDMRelease exit 0 | local 4.34.1 @ 2754e3e |

## Log
* 08:35 Step 0 feasibility sent: all three machines feasible, no config change.
* 08:42 Owner chose the StartCorrect-field version. Spec diff sent, approved, pushed (c900559, e7b495c, 83fffca).
* 08:45 S5: drafts with `∃ s'` + `refine ⟨_, ?_⟩` do not elaborate. Fixed by stating final states explicitly (4563041).
* 08:47 slot 6 halt1: `fetch` resolved to `Proven.fetch`; qualified (e7a90b4). halt3: address not normalised before
  `rfl`; `simp only [...]` (2754e3e). halt4: green, full build green.
* 09:05 DM final theorems green locally.
* 09:50 leanchecker --fresh on the DM final modules: clean.
* 10:25 Rebased onto final-green 6b14e88 as keep_round1_halt2 (299b9ef); halt2-sail 80bc91f sent to S5.
  Upstream Joint* theorems (nano_close_ck, nano_correct*) go through Finishes/entrySrc, so they get Halted with no edit.
* 10:30 DM on halt2: build up to date (604 jobs), leanchecker exit 0.
* 10:32 Sail ARM green (S5): ie_none/step_none needed a final `rfl` (`Backtrackable.restore X (save Y) = X`).
* 10:36 slot 6 halt5 (299b9ef, rebased): full root build green, axioms OK, leanchecker --fresh RvTop clean.
* 10:38 Main green (S5): Joint, JointCloseDM, JointCloseSail with Halted via Finishes; std axioms.
* 11:07 leanchecker --fresh JointCloseDM and JointCloseSail: rc 0 each (S5, 4.35.0-rc3). Rebased onto e00c89f as keep_round1_halt3 (1c1da69).
  PIPE-4 is running the five clean steps on halt3; S5 is running Main + leanchecker on halt3-sail bc6e474.
* Clean five steps on halt3 @9c7bf7c (PIPE-9): ALL PASS (BridgeReal, CloseE2E 16/16, Joint 1032 jobs, std axioms on the
  8 headline theorems, leanchecker --fresh Joint / JointLean exit 0). FINAL_STATUS updated; green and final fast-forwarded.

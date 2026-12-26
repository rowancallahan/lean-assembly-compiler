# ARM (DeepMind) proof path: build time and memory (2026-12-10, branch keep_round1_armspeed, from green @ e7322201)

Machine: 4 cores, 15 GB, Lean 4.35.0-rc3, DeepMind model b0f729a. "arm step" = the commands of `s_arm` in
`Testing/scripts/main_checks.sh`, started right after `lake build Joint JointLean` in a clean `Main/.lake/build` (and a
clean `.lake` of the DeepMind package). Per-module numbers: a 1 s sampler over the running `lean` processes
(wall s, peak RSS; RSS includes ~1.5 GB of mapped .olean files).

## Result

| | before | after |
|---|---|---|
| arm step total | 2375 s (39.6 min) | 1681 s (28.0 min) |
| build (heavy + rest) | 1617 s | 1069 s |
| `leanchecker --fresh JointCloseDM` | 758 s | 612 s |
| `Blocks.A64DM` (alone, 2 threads) | 91 s, 12.0 GB | 18 s, 2.1 GB |
| `Blocks.A64DMN` (alone, 2 threads) | 163 s, 12.3 GB | 9 s, 1.9 GB |
| system peak (used memory) | 12.8 GB | 12.8 GB |
| job pool | 2 (heavy pair alone, 2 threads) | 4 (two heavy modules alone, 2 threads) |

The system peak did not move: it is now set by two modules outside Arm/apc (below), not by A64DM / A64DMN.

## Per module (before: pool of 2; after: pool of 4, so each module's own seconds are a little higher under contention)

| module | before s | before MB | after s | after MB |
|---|---|---|---|---|
| `Arm/apc/Blocks/A64DMN.lean` | 163 | 12310 | 11 | 1963 |
| `Arm/apc/Blocks/A64DM.lean` | 91 | 11983 | 23 | 2162 |
| `Arm/apc/Apc/Mach.lean` | 12 | 1907 | 24 | 1861 |
| `Arm/apc/Apc/Agree.lean` | 7 | 1804 | 11 | 1792 |
| `Arm/apc/Blocks/KAlu.lean` | 7 | 1834 | 7 | 1739 |
| `Arm/apc/Blocks/KMem.lean` | 7 | 1807 | 8 | 1754 |
| `Arm/apc/Blocks/KBr.lean` | 5 | 1758 | 6 | 1705 |
| all other Arm/apc modules | ≤ 4 each | ≤ 2086 | ≤ 5 each | ≤ 2126 |
| `Nano/Expr/SelfSrc.lean` | 120 | 12888 | 134 | 12937 |
| `Nano/SelfHost/Cert/Defs54.lean` | 79 | 12687 | 86 | 12241 |
| `Nano/Expr/CExpr.lean` | 59 | 4643 | 65 | 4648 |
| `Nano/SelfHost/SrcLink/Chk35.lean` | 106 | 1385 | 125 | 1394 |
| `Nano/SelfHost/SrcLink/Chk12.lean` | 89 | 1241 | 107 | 1251 |

Module-seconds by group (before, pool 2): SrcLink 1683 (114 modules), Arm/apc 330, Cert 283, Nano/Run 209, rest 236.
Arm/apc after: 148. The arm step is dominated by the generated SrcLink checks, not by the ARM proofs.

## What was wrong in A64DM / A64DMN

Not the decoder, not `mask32`. One tactic: `immt` (Blocks/Enc.lean), which proved
`((wd n).extractLsb' i k).setWidth 64 = BitVec.ofNat 64 x` by `apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega`.
On the three-field words `0x… + h * 2 ^ 21 + i * 2 ^ 5 + d` (`F_movk`; `F_movn`, `F_movzH`) the kernel took ~70 s and
~10.5 GB of anonymous memory to check the `simp` step, once per use: 71.6 s of A64DM's 84 s of type checking, 70 + 82 s
of A64DMN's 157 s. Found with `-Dprofiler=true -DElab.async=false` and a marker command between declarations.
Isolated (scratch file, `sorry` after the simp): `simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
BitVec.toNat_ofNat]` on that term is already slow in the kernel; `simp only [BitVec.toNat_ofNat]` on `(wd n).toNat`
is not; replacing `2 ^ 21` by its literal does not help. So the cost is the kernel re-checking the `rfl` rewrites through
`extractLsb'` / `setWidth` of this word. Why the two-field words (`addi`, `movz`) are cheap was not isolated.

Fix (one line): `immt` = `apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, fld, BitVec.toNat_ofNat]; omega`.
`fld` is the existing generic field lemma, so the proof term is an explicit rewrite. Same goal shape on every use (7 files); the
scratch version of the `movk` fact checks in 1.5 s with 68 MB.

## What changed

* `Arm/apc/Blocks/Enc.lean`: `immt` as above. No statement, name or other proof changed.
* `Testing/scripts/main_checks.sh`, `s_arm` only: `ARM_HEAVY` default is now `Nano.SelfHost.Cert.Defs54 Nano.Expr.SelfSrc`
  (was `Blocks.A64DM Blocks.A64DMN`). For each: its imports with the normal pool, then the module alone with
  `ARM_HEAVY_THREADS` (default 2). `ARM_JOBS` default 4 (was 2). `A64DM_THREADS` is gone. Same targets, same checks.
* Line delta vs e7322201: `Enc.lean` +3 −1, `main_checks.sh` +12 −6 (plus this note).

## Why the peak is still 12.8 GB, and a warning

* `Nano/Expr/SelfSrc.lean`: four `decide +kernel` over C's whole text. Type checking 3.8 / 28.8 / 14.8 / 66.5 s
  (`noMatch_CE`, `noNil_CE`, `len_CE`, `num_CE`). 12.2 GB anonymous at 1 thread and at 2 threads (118 s at 2, 215 s at 1).
  At 4 threads the container was killed while it ran alone at > 13 GB. Hence `ARM_HEAVY_THREADS=2`.
* `Nano/SelfHost/Cert/Defs54.lean` (generated, not edited): one declaration, 71 s of type checking, 11.3 GB anonymous.
* On green these two ran inside the pool of 2 with no ordering, so the 12.8 GB baseline peak already came from them as
  much as from A64DM; two of them overlapping would not fit in 15 GB. The new order prevents that in the arm step. The
  root build (`ROOT=1`, `lake build`, no ordering) has the same exposure and was not touched.

## Remaining ideas (not done; outside Arm/apc or non-local)

1. Partly done (wave 1, compare merge): the eight `decide +kernel` facts on C's source moved to
   Nano/Expr/SrcFacts.lean, once for SelfSrc and SelfC (both now elaborate in seconds); `numOkP` there runs in four
   chunks of `Cert.PC.all` (one run over 426 defs needed more than 14 GB, a chunk ~6.7 GB). SrcFacts peaks at 8.2 GB
   (the largest single fact, `noRw`, 7.9 GB); splitting `noNil` / `noSwap` / `noWild` / `noRw` over chunks of
   `SrcGen.W0` would bring it lower.
2. `Defs54`: find which `ok_*` owns the 71 s (marker run as above) and fix it in `gen_cert.py`.
3. SrcLink `Chk*` (1683 of ~2700 module-seconds): `Chk35`, `Chk12` take 90–125 s against a median near 25 s.
4. `leanchecker --fresh` (612 s) replays everything single-threaded; (1) and (2) would remove ~180 s of it.
5. Arm/apc itself is now 148 module-seconds. Next candidates: `Apc/Mach.lean` (10 s alone, 17 s tactic time),
   `Nano/Run/ArmRA.lean` (27 s alone: 20 s type checking, 8 s typeclass inference), `Nano/Run/JArmStepB.lean` (12 s;
   seven `show`/`refine` steps at ~3.3 s each). Splitting `F_alu` per op or sharing `mask32` facts would save seconds, not minutes.
6. The other inline `apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega` field proofs (branch
   offsets in A64DM / A64DMN) are cheap today; if a new encoding with a wide middle field gets slow, use `fld`.

## Gate

`LEAN_NUM_THREADS=2 ARM=1 ROOT=1 Testing/scripts/main_checks.sh`: exit 0, no FAIL. Threads capped at 2 for the root
build (see warning above). The `arm` time here is warm (Main/.lake already built by the cold run above: 1681 s).

| step | result | s |
|---|---|---|
| generated | PASS | 0 |
| joint | PASS | 2 |
| leanchecker | PASS | 966 |
| nocap | PASS | 1 |
| bridge | PASS | 410 |
| close_e2e | PASS | 29 |
| arm | PASS | 611 (warm) |
| x86 | SKIP (X86=1 not set) | |
| root | PASS | 2681 |
| selfhost | PASS | 105 |
| fuzz_lean | PASS | 160 |
| fuzz_qemu | PASS | 50 |
| fuzz_j | PASS | 28 |
| mathlib | PASS | 129 |
| leanc | PASS | 318 |
| nk_lean | SKIP (not in this tree) | |

# Building the ARM joint theorem (JointCloseDM) on Lean 4.35.0-rc3

Frozen (owner, 2026-12-02): `JointCloseSail.joint_close_sail`, `JointCloseSail.nano_correct_sail`, `JointCloseSail.nano_theorem_sail` (Sail ARM v9.4-A, `C_correct_native_release_armSail`) are proved and gated only at keep_round1_backend-divxor @ 051035f0 (S5: 1296 jobs, standard axioms, `leanchecker --fresh JointCloseSail` rc 0).
The file and the Sail libraries stay in-tree; they are not a required target and are not expected to build after 051035f0.

The plain `Main/lakefile.toml` + `Main/lake-manifest.json` are ARM-free: `lake build Joint` needs only the repo and `bridge/.lake/packages/con-leche`.
The ARM versions use a second lakefile and an explicit package file, so the shared manifest is never rewritten:

    cd Main
    lake -f lakefile-arm.toml --packages=lake-packages-arm.json build JointCloseDM

Measured (S5, 4.35.0-rc3, branch keep_round1_final-green-arm): 1454 jobs, 0 errors; `#print axioms` of `JointCloseDM.joint_close_dm` and
`JointCloseSail.joint_close_sail` = [propext, Classical.choice, Quot.sound]. The plain `lake build Joint` still passes (958 jobs).

## Setup (outside the repo; paths are relative to Main/, i.e. /home/user/...)
(a) DeepMind AArch64 semantics at /home/user/deps/code-verification, commit b0f729a (see Arm/apc/README.md):
    cd /home/user/deps && git clone --filter=blob:none --no-checkout --sparse https://github.com/google-deepmind/code-verification.git
    cd code-verification && git sparse-checkout set arm64-semantics/Arm64 arm64-semantics/ProofLib && git checkout b0f729a
(b) the partitioned Sail ARM model at /home/user/armv9-lean (built on 4.35):
    python3 Arm/gen/partition.py Arm/model /home/user/armv9-lean Arm/proofs/Arm
    echo leanprover/lean4:v4.35.0-rc3 > /home/user/armv9-lean/lean-toolchain     # build setting only, model text unchanged (hash 8f79d6b2... of Arm/model)
    cd /home/user/armv9-lean && lake build Armv9Core Armv9                        # 131 jobs, about 45 min at 3 threads; lake fetches lean-sail v10 from github
(c) con-leche as for the plain build (bridge/: `lake update con-leche`, then `lake build` there; Main shares bridge/.lake/packages).

## Required local patch (NOT in this branch)
`Nano/Run/JArmStepA.lean` must be the 4.35 version from keep_round1_lean435 @dec02b0 (the `e40_2` lemma decided by `decide` + `simp` instead of `rfl`):
without it `Nano.Run.JArmStepA` fails on 4.35 with `(kernel) deterministic timeout`, and with it the ARM closure builds. It was NOT checked on the root package's
4.34.1, so it is left out of this branch: `git checkout origin/keep_round1_lean435 -- Nano/Run/JArmStepA.lean` before the ARM build (the plain Joint closure does not import it).
Do not take root lean-toolchain / Arm/apc/lean-toolchain from keep_round1_lean435 (they set 4.35; RISC-V stays on 4.34.1).

## Notes
* `--tstack=400000` is set per library (NanoSrc, BridgeSrc, ArmProofSrc, ArmSailSrc, Joint) and deliberately NOT on ApcSrc/BlocksSrc: Blocks.A64DM fails with a kernel
  "deep recursion detected" when compiled with it.
* Both lakefiles share `Main/.lake/build`; the library flags agree, so switching between them does not rebuild shared modules.

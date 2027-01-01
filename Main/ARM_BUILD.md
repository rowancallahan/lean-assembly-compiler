# Building the ARM joint theorem (JointCloseDM) on Lean 4.35.0-rc3

The Sail ARM side (`JointCloseSail.*`, proved and gated at keep_round1_backend-divxor @ 051035f0) and the Sail ARM model were
removed from the main line in consolidation (2026-12-04, owner F2; recovery: Testing/notes/ARCHIVE.md). The ARM gate is DeepMind only.

The plain `Main/lakefile.toml` + `Main/lake-manifest.json` are ARM-free: `lake build Joint` needs only the repo and `bridge/.lake/packages/con-leche`.
The ARM versions use a second lakefile and an explicit package file, so the shared manifest is never rewritten:

    cd Main
    lake -f lakefile-arm.toml --packages=lake-packages-arm.json build JointCloseDM ApcSrc BlocksSrc   # ApcSrc/BlocksSrc: all of Arm/apc (JointCloseDM alone does not import e.g. Blocks.ExprDM)

Measured (S5, 4.35.0-rc3, branch keep_round1_final-green-arm, with the Sail libs then present): 1454 jobs, 0 errors; `#print axioms` of
`JointCloseDM.nano_theorem_dm` = [propext, Classical.choice, Quot.sound]. The plain `lake build Joint` still passes (958 jobs).

## Setup (outside the repo; paths are relative to Main/, i.e. /home/user/...)
(a) DeepMind AArch64 semantics at /home/user/deps/code-verification, commit b0f729a (see Arm/apc/README.md):
    cd /home/user/deps && git clone --filter=blob:none --no-checkout --sparse https://github.com/google-deepmind/code-verification.git
    cd code-verification && git sparse-checkout set arm64-semantics/Arm64 arm64-semantics/ProofLib && git checkout b0f729a
(b) con-leche as for the plain build (bridge/: `lake update con-leche`, then `lake build` there; Main shares bridge/.lake/packages).

## No local patch
Earlier notes said to check out `Nano/Run/JArmStepA.lean` from keep_round1_lean435 @dec02b0. That is no longer needed, and it no longer
works: that version is the divxor one (ALU ops 9/10) and does not compile on this tree. The in-tree file builds on 4.35.0-rc3 without the
kernel deterministic timeout (checked 2026-12-04 on keep_round1_proofclean: JointCloseDM 1383 jobs, `leanchecker --fresh` exit 0).

## Notes
* `--tstack=400000` is set per library (NanoSrc, BridgeSrc, Joint) and deliberately NOT on ApcSrc/BlocksSrc: Blocks.A64DM fails with a kernel
  "deep recursion detected" when compiled with it.
* Both lakefiles share `Main/.lake/build`; the library flags agree, so switching between them does not rebuild shared modules.

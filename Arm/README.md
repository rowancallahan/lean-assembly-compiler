# Arm

AArch64 for the nano compiler C. The ARM proof is against DeepMind's AArch64 model only (owner policy, 2026-12-02).

* `apc/`: DeepMind's AArch64 model (google-deepmind/code-verification @ b0f729a, not vendored; `apc/README.md`):
  `Blocks/` = per-instruction-form step lemmas, the rv2arm block proofs and the native-ARM back end's release theorem
  `C_correct_native_release_armDM` (Blocks/ArmDMRelease.lean), which `Main/JointCloseDM.lean` plugs into the headline;
  `Apc/` = the small middle-layer files `Blocks` imports.

Removed in consolidation (2026-12-04), recoverable from git tags: the Sail ARMv9.4-A model `model/`, its generator
`gen/`, the Sail proofs `proofs/`, `sail/`, `shrink/`, `Main/JointCloseSail.lean` (tag `sail-arm-frozen`); compiler #1's
AArch64 code generator `CompilerArm.lean` and its DeepMind instance `apc/Apc/{Wide,Opt,Calls,...}` (tag
`compiler1-final`). `Spec/ARM/Sail.lean` stays in `Spec/`, intentionally not built until the Sail ARM definitions are
updated.

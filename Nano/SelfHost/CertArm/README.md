# SelfHost/CertArm — the ARM translator `rv2arm` as Lean defs (GENERATED)

`Src.lean` is written by `Testing/nano/v2self/cert/gen_cert.py` (target `arm`) from
`Testing/nano/v2self/arm/rv2arm.lean` (comments stripped, namespace `RA`). Do not edit by hand; regenerate.
`Nano/Run/ArmRA.lean` imports it to prove `rv2arm` correct on Gen's words (`armOK` blocks); that is on the
DeepMind ARM headline's path. `Testing/nano/v2self/arm/test_arm.sh` checks that `Src.lean` matches the current text.

The meaning certificate `CertArm.sem_rv2arm` (PC, OutSpec, Specs, Defs0..3, All: the nano meaning of rv2arm's text
refines `RA.m`) is not used by any headline theorem and was moved off the main line (consolidation, 2026-12-04;
recovery: Testing/notes/ARCHIVE.md). The commands at the top of `Testing/nano/v2self/cert/gen_cert.py` write all of
`CertArm/`; on the main line only `Src.lean` is kept (`Testing/scripts/generated.py --list`, entry `certarm-src`).

**Generated data, not proof to maintain** (owner F7, 2026-12-04): regenerate, never hand-edit. Generator commands, inputs
and the recorded sha256s: `Testing/scripts/generated.py --list`; `--check` (a main_checks step) flags hand edits and stale
outputs.

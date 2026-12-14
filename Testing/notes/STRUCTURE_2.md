# STRUCTURE_2 (keep_round1_struct2, from keep_round1_final-green @ 50bf83ad)

Structure-only changes from STRUCTURE_SURVEY_1 (branch keep_round1_structure1). No statement, headline text or binary changed.

| item | what | files |
|---|---|---|
| S5(b) | `armDM_lift` / `armDM_lift_runs`: the 8 `Eq.subst … obs_spec … halted_of` lifts are one-liners | Arm/apc/Blocks/ArmDM{,E,N,Nano}Top |
| S7(a) | `BlocksIn` (`blocks_of`), `JRegs` (`jregs`), `status_reg`/`outLen_reg`; named fields `HRel.hb16/hbTop/topSp/top8/t5/cells`, `FrameOK.below/pnl/fit` replace `.2.2.1` chains | HostGen, HostOom, HostOk, TopOn, HeapEV, Templates, EVSFin |
| S7(b) | `fldnorm [at h]`: rewrites each `((wd n).extractLsb' i k).toNat` to the variable of `n` it equals (by `fldt`); `afetch ArmEnc.f`: the fetch step | Blocks/Enc (tactics), A64DMN, A64DM, ArmDM |
| S3 | `ObsMem`/`ObsRel` (Target.lean): the fields shared by the four J ↔ machine relations; `Mid`, `NMid` extend `ObsRel` (projections `hM.w`, `hM.x0`, … unchanged); `JTarget.Rel` and `GTarget.Rel` keep their shape and get `Rel.obs`. Frame lemmas once: `ObsRel.regs`, `ObsMem.store8/store1`, `ObsRel.store8/store1` | Target, GTarget, ArmTarget, ArmNat, NatA/Start, NatSim |
| S3 | the unused `Rel` family of Nano/Base/V2/Sim.lean removed (full root build + ARM closure pass without it) | Nano/Base/V2/Sim |

Skipped (TABLES session's files: `cmpF`/`ifHeadG` users): S7(a) in EVSTail, CapRun, EVSComp.
Adding a field to the observation relation now touches `ObsRel` (and the two `Rel.obs` projections), not four structures.

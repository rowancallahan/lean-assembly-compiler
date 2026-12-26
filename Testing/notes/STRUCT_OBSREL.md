# STRUCT_OBSREL: the target relations extend `ObsRel`

Branch `keep_round1_obsrel`, from `keep_round1_final-green` @ 52b8f82f. Scope: DUP_PARAM.md "needs design" row
run-targets 3.5. No Spec/ file, model, generated file, headline statement, lexer, parser or desugarer was edited. No
`sorry`, no new axiom. The J encoding-bit view (`jk`, `jA`, `JOK`, `ArmRA` bit lemmas; STRUCT-JBITS) was not touched.

## What changed

| | before | after |
|---|---|---|
| `JTarget.Rel` (Target.lean), `GTarget.Rel` (GTarget.lean) | restate `x0`, `keep`, `w`, `bw`, `fr`; `Rel.obs` rebuilds an `ObsRel` from them | `extends ObsRel T.reg T.scratch K (T.M.observe s0) (T.M.observe s) p.2`; `Rel.obs` is an `abbrev` for `toObsRel` (name kept) |
| frame lemmas on `ObsRel` | `ObsRel.regs` (Target); `ObsRel.store8`/`store1` only for A64's `store8 o a v` (ArmTarget) | plus, in PermTarget: `ObsRel.wr` (register write, memory kept), `ObsRel.store8_mem`/`store1_mem` (any new observation with the stored memory and the same registers). ArmTarget's two are now one-line instances |
| x86 `rel_set`, `rel_jump`, `rel_jumpSet`, `rel_store8`, `rel_store1` (XTarget.lean) | positional `⟨c, ?_, …⟩` with all 12 fields; `x0`/`keep`/`w`/`bw`/`fr` re-proved in each | `{ Ob with cfg, pc, code, bb, lk, x, inv }`, `Ob` from `ObsRel.wr` / `.regs` / `.store*_mem`; about 20 lines of per-lemma `w`/`bw`/`fr`/`keep`/`x0` proofs deleted |
| `rel_toG`, `rel_ofG` (GUniform) | copy the 5 fields | `toObsRel := h.toObsRel` |
| `rel_of_mid` (ArmTarget), `rel_of_nmid`, `nmid_of_rel` (NatSim) | positional constructors | `{ h.toObsRel with … }` / `ObsRel.regs` |
| `rvTarget` `rel_of` (RvTarget) | positional, 12 fields | nested constructor in the new field order (the bullets moved, their text is unchanged) |

Projections are unchanged (`h.w`, `h.x0`, `h.keep`, … resolve through the parent), so no reader of a relation changed.
`HostOn.rel_entry` is a `where` instance with named fields and compiles unchanged.

`git diff --shortstat` against the base (code + README line): 9 files, +134 / −97.

## Measured: what a new `ObsRel` field touches

Counted as declarations that name or position the observation fields, so that they must be edited when a field is
added to `ObsRel`.

| file | before | after |
|---|---|---|
| Target.lean | 4: `ObsRel`, `ObsRel.regs`, `JTarget.Rel`, `Rel.obs` | 2: `ObsRel`, `ObsRel.regs` |
| GTarget.lean | 2: `Rel`, `Rel.obs` | 0 |
| GUniform.lean | 2: `rel_toG`, `rel_ofG` | 0 |
| HostOn.lean | 1: `rel_entry` | 1 (the entry: the field must be proved there) |
| RvTarget.lean | 1: `rel_of` | 1 (the field must be proved from Sail's `RelW`) |
| ArmTarget.lean | 3: `rel_of_mid`, `ObsRel.store8`, `ObsRel.store1` | 0 |
| NatSim.lean | 2: `nmid_of_rel`, `rel_of_nmid` | 0 |
| PermTarget.lean | 0 | 2: `ObsRel.store8_mem`, `ObsRel.store1_mem` |
| Testing/x86/X86K/XTarget.lean | 5: `rel_set`, `rel_jump`, `rel_jumpSet`, `rel_store8`, `rel_store1` | 0 |
| **total** | **20 declarations, 8 files** | **6 declarations, 4 files** |

The 6 left are the definition, what a step does to the field (3 frames), the entry state, and the RISC-V bridge. A
field that `ObsRel.regs`'s hypotheses do not determine (it reads a register that is not kept, say) also changes the
statement of `ObsRel.regs`/`ObsRel.wr` and then their callers (`mid_regs`, `nmid_regs`, the three x86 lemmas): that
cost is the field's own and was there before.

## Not done

| item | why |
|---|---|
| `mid_regs`/`mid_store8`/`mid_store1` (ArmTarget, `Mid`) vs `nmid_regs`/`nmid_store8`/`nmid_store1` (ArmNat, NatA/Start, `NMid`) vs the x86 five | Same shape, three structures with different `pc`/`code` fields (word `k` of block `p.1`; word `q` of `A`; byte offset in an image). The shared part is now the `ObsRel` frame each one calls; what is left per target is `pc`, `code` and `x`, which differ. One lemma would need the three as instances of one "code view" structure. |
| `HRel` | One definition (HeapEV.lean), J-level, no per-target copy found. |
| run-targets 3.4 (`StepLaws` for `GTarget`), the `jk`/`jA`/`JOK` move | Out of scope here (the second is STRUCT-JBITS). |

## Verification

Container: 4 cores / 15 GB, Lean 4.35.0-rc3, con-leche 3b37939f, Kraken 120924f9, DeepMind code-verification b0f729a.

`X86=1 ARM=1 ARM_JOBS=2 Testing/scripts/main_checks.sh` at 3f6951e (code identical to this commit): no FAIL, 77m41s wall.

| step | result |
|---|---|
| generated, spec | PASS: 222 inputs/outputs as recorded; Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS: 8 finals on `[propext, Classical.choice, Quot.sound]` |
| leanchecker | PASS: `--fresh Joint`, `JointLean` |
| nocap, bridge, close_e2e (16/16), prelude | PASS |
| arm | PASS: JointCloseDM + ApcSrc + BlocksSrc build; `nano_theorem_dm` on the 3 standard axioms; `leanchecker --fresh JointCloseDM` exit 0 (2027 s) |
| x86 | PASS: X86K + JointCloseX86 build; `nano_theorem_x86` on the 3 standard axioms; image_check 28397 instructions, 0 mismatches |
| selfhost, fuzz_lean, fuzz_qemu, fuzz_j, leanc | PASS |
| prelude_reexport | SKIP: no `leanexport` here |
| rv, root, mathlib | SKIP: `../deps/sail-riscv-lean-435` is not on this machine |
| nk_lean | SKIP: not in this tree |

NOT verified here: `ROOT=1`. **`Nano/Run/RvTarget.lean` was edited and NOT compiled** (it needs the Sail model): in
`rel_of` the `refine` line is now `⟨⟨⟨?_, ?_, ?_⟩, h.x0, ?_⟩, h.cfg, ?_, ?_, h.bb, h.ww, ?_, ?_⟩` and the eight
bullets were reordered to w, bw, fr, keep, pc, code, x, inv with their text unchanged. `relW_of` reads `Rel` by
projection only and was not edited. S5 / slot 6 must run `ROOT=1 Testing/scripts/main_checks.sh`.

Build time: no cold baseline was built on this machine, so no before/after number. DUP_PARAM recorded 68m35s for the
same command on a 4-core / 15 GB box; this run took 77m41s (+13%) on a different container, of which `arm` was 2027 s
against DUP_PARAM's 1874 s for the leanchecker part alone. That is not a like-for-like comparison; the change itself
adds 35 lines and no module.

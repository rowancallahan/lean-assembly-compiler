# Review: run-targets (target-specific half of Nano/Run)

Branch keep_round1_integ2 @ 46e2b4b7, read-only review, 2026-12-10.
Scope: Nano/Run/{Arm*,JArm*,Nat*,NatA/*,NatT/*,Target,GTarget}.lean (49 files, ~10.6k lines). Compared against
Nano/Run/RvTarget.lean and Testing/x86/X86K/{XTarget,XStep,XLaws,XTop}.lean for the "one pattern" question.

NOT covered: no `lake build` was run (no build cache here), so section 2 is grep-only: unused variables/hypotheses and
deprecated-API warnings are not listed. Proof bodies of JArmStepA/B/C, ArmRA*, NatImgLaws, NatA/* were skimmed, not read.
Kraken/DeepMind/Sail models and Spec/ not opened beyond `grep`.

## 0. Do the three targets follow one pattern? Short answer: two patterns, one of them copied

| target | interface | def | laws | abstract machine facts | top |
|---|---|---|---|---|---|
| RISC-V | `JTarget` (1 word / J instr) | RvTarget.lean:13 | `rvSteps` :167, `rvLaws` :218 | none (Sail directly) | Nano/Main/RvTop.lean:42 |
| ARM rv2arm | `JTarget` (4 words / J instr) | ArmTarget.lean:27 | `armSteps` :1141, `armLaws` :1257 | `A64Sem` (A64Sem.lean:81) | Nano/Main/ArmTop.lean:38 |
| ARM native | `GTarget` (atoms, anchors) | NatTarget.lean:17 | `natLaws` :57 + `natLawsOK` NatSeg.lean:232 | `A64SemN` (A64SemN.lean:41) | Nano/Main/NativeNano.lean:166, NativeRelease.lean:13 |
| x86-64 | `GTarget` (1 block / J instr) | Testing/x86/X86K/XTarget.lean:15 | `xLaws` XLaws.lean:113 | `X86Sem` (XSem.lean:59) | X86K/XTop.lean:115 |

The top theorems go through `GTarget` only (GTarget.lean:13 header); `JTarget` targets are lifted once (GUniform.lean:54,
:140). That part is uniform. What is not uniform: x86 is one-step-per-J like a `JTarget` but cannot be one (bytes, not
32-bit words; variable block length), so it re-implements by hand what `JTarget` gives for free (rows 3.1-3.4).

## 1. Things that are wrong or do not make sense (ranked)

| # | where | what | fix |
|---|---|---|---|
| 1 | ArmEnc.lean:1-2 | Header says "UNPROVEN encodings" and "for a future `armTarget`". `armTarget` exists (ArmTarget.lean:27) and the same header, line 5, says the tie is PROVEN. Self-contradicting. | Rewrite first sentence. |
| 2 | ArmEnc.lean:130 | "`blt` not yet accepted by `armOK` (no N/V proofs yet)". `armOK` accepts it (ArmEnc.lean:153) and `armSteps.blt` is a real proof (ArmTarget.lean:1217). | Delete comment. |
| 3 | Target.lean:140 | "a target whose `lay` rejects it proves this vacuously": no target does; RV (RvTarget.lean:203) and ARM prove it for real. | Drop the clause. |
| 4 | NatTarget.lean:2, :27 | "what remains to prove about it (M3)". Proved: `natLawsOK` (NatSeg.lean:232). | Say "proved in NatSeg". |
| 5 | JArmStep.lean:1-2 | "(statement; one lemma per atom code, to be proved from `JArmBits`)". Proved in JArmStepA/B/C, assembled in JArmStepAll.lean. | Update. |
| 6 | JArmView.lean:5 | "instance `jArmBits` in Nano/Run/JArmBits.lean". It is in JArmInst.lean (confirmed by X86K/XTrans.lean:3). | Fix path. |
| 7 | ArmEnc.lean:2,30,41; ArmTarget.lean:1 | Paths `Machine/Target.lean`, `Machine/A64Sem.lean`, `Machine/ArmTarget.lean`: no `Machine/` directory exists; files are in Nano/Run/. (Same in SimX.lean:3,:187, outside my area.) | s/Machine\//Nano\/Run\//. |
| 8 | ArmNat.lean:1, ArmNatTm.lean:1, NatTarget.lean:1, GTarget.lean:2 | `C/GenArm.lean`: file is Nano/Codegen/GenArm.lean. | Fix path. |
| 9 | Target.lean:1; ArmEnc.lean:12; ArmNat.lean:2; NatImg.lean:6; NatA/Base.lean:2; NatT/Base.lean:2 | Cite Testing/notes/NANO_V2_ARM.md, NATIVE_ARM_PROOF_PLAN.md, NATIVE_ARM_TEMPLATES.md, NATIVE_ARM_ATOM_TASKS.md, NATIVE_ARM_M3_TASKS.md: none exist in the tree. | Remove or point to ARCHIVE.md. |
| 10 | ArmEnc.lean:6 | "all 14 J kinds": `J` has 15 constructors since `blt` (Target.lean:126-141). | 15. |
| 11 | GTarget.lean:2 | "(…; later x86-64)": x86 is already a `GTarget` (X86K/XTarget.lean:15). | Update. |
| 12 | NatTarget.lean:10, NatSeg.lean:10 | "DeepMind and Sail only supply `A64SemN`": ROADMAP line 54 says Sail ARM was removed from the main line. | Drop "Sail". |
| 13 | NatA/Start.lean:2,9; BPushI.lean:8; Mem.lean:9; Slli.lean:8 | Sections "for ArmNat … (to be moved into ArmNat)": never moved. Generic `NMid` step lemmas sit in per-atom files. | Move (3.6). |
| 14 | JArmView.lean:9-11; JArmCand/Pass/Core.lean:1; NatImg.lean:1; NatT/Base.lean:3; NatA/*.lean:1 | Worker-coordination text: "tell FABLE-M4", "NATIVE-ARM-PROOF (the owner of this file)", "T12 (round 2)", "E, 62b9613", "O's `ArmEnc.blk`" (ArmTarget.lean:2). Meaningless to a reader. | Replace by what the file proves. |
| 15 | NatT/Base.lean:1 | "one file per GenArm template kind": the directory has one kind (Li). | See 3.7. |
| 16 | NatEnc.lean:17-18 | "A2' interim": `jk (.blt …) = 0`, so the native translator rejects any J program containing `blt`. Not marked as a known limit anywhere I found. "A2'" is undefined in these files. | State the limit in the header; see 4.2. |
| 17 | A64Sem.lean:74 (used by NatTarget.lean:25, XTarget.lean:22) | `ArmLoader` is the loader contract of x86 as well. Misleading name; XTarget.lean:6 has to explain "`ArmLoader X W` (= `LoaderMaps`)". | Rename `PermLoader` (safe mechanical). |

## 2. Statically visible warnings / hints

| # | where | what | concrete fix |
|---|---|---|---|
| 1 | ArmRA.lean:7, ArmRA2.lean:5, ArmRA3.lean:5 | `set_option linter.unusedSimpArgs false` file-wide: hides real unused simp lemmas in ~1500 lines. | Remove the option, build, delete the args Lean reports (or scope with `in` to the few lemmas that need a shared simp set). |
| 2 | Target.lean:219; ArmTarget.lean:1134 | `set_option hygiene false` macros `jcase` / `acase` that capture `hS`, `hs`, `hc`, `hok` by name. A caller that names them differently gets a confusing error. `jcase` is also used from Testing/x86 (XLaws.lean:27+). | Take the hypotheses as macro arguments (`jcase hS hs hc`); then hygiene can stay on. |
| 3 | ArmEnc.lean:178 | `def hex8`: no reference anywhere in the repo (its `#eval` user is gone). | Delete. |
| 4 | ArmEnc.lean:173,175 | Two anonymous `example … := by decide` over `sample`: kernel work at every build, only a sample check, and `blt` is not in `sample` (:166-170). | Add `.blt` to `sample` or delete; `blk_len` (ArmTarget.lean:58) already proves length 4 for all `j`. |
| 5 | NatA/Base.lean (3 lines), NatT/Base.lean (4), JArmStepAll.lean (12) | Import-only files. | Fine as aggregation points; NatA/Base and NatT/Base add nothing over importing NatSim / ArmNatTm directly. |
| 6 | whole area | grep-clean: no `sorry`, `admit`, `axiom`, `native_decide`, `#eval`, `#print`, `#check`, `maxHeartbeats`, `partial`, `unsafe`, `implemented_by`, TODO/FIXME. | none |

## 3. Organization / extensibility

| # | issue | evidence | proposal | kind |
|---|---|---|---|---|
| 1 | The "permission target" boilerplate is copied 3 times: `m0`, `inv := PermOK`, `loader := ArmLoader`, and the proofs of `reg_map` shape, `m0_obs`, `inv_init`. | ArmTarget.lean:27-37 + :1260-1279; NatTarget.lean:17-25 + :58-75; X86K/XTarget.lean:15-22 + XLaws.lean:114-135 (bodies identical up to names) | One file `PermTarget.lean`: `DataK`, `PermOK`, the loader, `permM0`, and lemmas `perm_m0_obs`, `perm_inv_init`. Each target cites them. | safe mechanical |
| 2 | x86 imports `Nano.Run.ArmTarget` (1301 lines of rv2arm proof) only for `DataK`/`PermOK` (ArmTarget.lean:17-23) and gets `ArmLoader` from A64Sem. A 4th target would do the same. | X86K/XTarget.lean:9 | Same extraction as 3.1; put `InBlocks`/loader next to it, not in A64Sem.lean. | safe mechanical |
| 3 | Store frame lemmas exist twice: `ObsMem.store8/store1` (generic, ArmTarget.lean:731, :756) and x86's `rel_store8/rel_store1` with the same case analysis inlined (X86K/XTarget.lean:187, :227). `wok_lt` likewise re-proved (XStep.lean:155). | cited lines | Move `ObsMem.store8/1` to Target.lean (they mention no ARM), and make x86 go through `Rel.obs`. Needs x86's `storeX` stated via `JT.store8`. | needs design (small) |
| 4 | The per-J-kind dispatch is written 3 times: `StepLaws.step_ok` (Target.lean:144-166), x86 `stepX` (XLaws.lean:15-40), plus `StepLaws` is tied to `JTarget.Rel`. | cited lines | Generalize `StepAt`/`StepLaws` over a relation `R : (Nat × St) → State → Prop`; add `GTarget.Laws.ofSteps` for "every pc an anchor, nothing dead" images (x86's `seg`, `entry`, `vis_*`, `live_ret` at XLaws.lean:136-154 then come for free). | needs design |
| 5 | `Rel` field lists are triplicated: `JTarget.Rel` (Target.lean:79-95), `GTarget.Rel` (GTarget.lean:72-86), `Mid` (ArmTarget.lean:65-79); `ObsRel` (Target.lean:34) exists as the shared part but `JTarget.Rel`/`GTarget.Rel` restate `w`/`bw`/`fr`/`x0`/`keep` instead of `extends ObsRel`. Same for `reg_map`/`kept_map`/`ram`/`m0_obs`/`ret_ok` in both `Laws` (Target.lean:175-210 vs GTarget.lean:95-142). | cited lines | `GTarget.Rel extends ObsRel …`; define `JTarget.Rel` as `toG.Rel` on the uniform image (then `rel_toG` in GUniform disappears). | needs design |
| 6 | Generic `NMid` instruction steps live in per-atom files under "for ArmNat". | NatA/Start.lean:9-82, BPushI.lean:8, Mem.lean:9-23, Slli.lean:8 | Move into ArmNat.lean (or ArmNat2.lean if size matters). | safe mechanical |
| 7 | `NatT/` is a directory for one lemma: Base (4 lines), LiDef (29), Li (375). `NatA/` vs `NatT/` (atom vs template) is not explained in either directory. | `wc -l` | Merge to `NatLiDef.lean`/`NatLi.lean`, or move Li into NatA; one README line. | safe mechanical |
| 8 | File prefixes do not tell the three ARM routes apart, and `Nat*` reads as ℕ. rv2arm route: ArmEnc, ArmTarget, ArmRA/2/3, ArmEncOK. Native machine layer: ArmNat, ArmNatTm, Nat*, NatA/, NatT/. Translator program proof: JArm*. | file list | Subdirectories `Run/Arm/Rv2Arm/`, `Run/Arm/Native/`, `Run/Arm/Translator/` (and `Run/Rv/`, later `Run/X86/`). | safe mechanical (many import lines) |
| 9 | `JArmBits.lean` does not contain `JArmBits`: the structure is in JArmView.lean, the instance in JArmInst.lean, JArmBits.lean holds `e68_g40`/`e49_wordBytes` in namespace `NanoMain`. JArmGen.lean is also `NanoMain`; the other 13 JArm files are `JT`. | `grep ^namespace`; JArmBits.lean:1-3 | Rename JArmBits.lean → JArmBytes.lean; one namespace. | safe mechanical |
| 10 | JArmBitsL2 / L4a / L4b and JArmStepA / B / C are split by size, not by content ("group A", "group B": JArmStepA.lean:1, JArmStepB.lean:1). | headers | Name by content (branches / memory / li) or list the atom codes in each header. | safe mechanical |
| 11 | x86 reuses the ARM translator's accessor layer through an ARM-named instance (`JT.jArmBits.l2_*`, X86K/XTrans.lean:24-29) and imports `Nano.Main.NativeNano` (XTop.lean:9). The L2 fields are about reading RISC-V words `encG j`, not about ARM. | cited lines | Split `JArmBits` into `JViewBits` (L2, target-neutral) and the A64 encoder part (L4). | needs design (small) |
| 12 | Everything is in namespace `JT`, including x86-shared and ARM-only names (`armReg` is `ArmEnc`, `kept_out` is `JT`). | ArmTarget.lean:14, :1246 | Low priority; do with 3.8. | safe mechanical |
| 13 | Three ARM compile routes are alive: rv2arm (`C_correct_rv2arm`), GenArm (`C_correct_native`, still under hypothesis `NativeTemplatesOK`, NativeTop.lean:23, used at Arm/apc/Blocks/ArmDMNTop.lean:11), nano translator (`C_correct_native_release`). Only the last is the headline (TRUST_READ "ARM"). | cited lines | Decide which stay; if GenArm's `gen` field will not be proved, move NativeTop + ArmDMNTop to an archive. rv2arm alone is ~2800 lines here (ArmTarget + ArmRA* + ArmEncOK). | needs design (owner) |

### Adding a 4th target today (estimate, from what x86 needed)
Unavoidable, per target: Spec machine + register mapping; abstract step facts (`XSem`-like); image/encoder spec; per-kind
step proofs; translator program proof; top + release + Joint file; lakefile. That is fine.
Avoidable touching/copying, which rows 3.1-3.4, 3.11 remove: import of ArmTarget for `PermOK`; copy of `m0`/`inv`/`loader`
fields and of `m0_obs`/`inv_init` proofs (~20 lines); copy of store frame proofs (~80 lines in x86); hand-written
J dispatch (~25 lines) and trivial anchor laws (~17 lines); dependence on `jArmBits` and NativeNano.
No shared file needs editing for a new target (no central target list in my area): good.

### Adding a J constructor today (estimate: 9+ places)
Target.lean `StepLaws` field + dispatch arm (:126-166); `rvSteps`; ArmEnc `body` + `armOK` (:96-157); `armSteps`;
ArmRA per-kind lemma; NatEnc `jk`/`jA`/`jB`/`jC`/`jop` (5 matches, :19-90) + `candC`; NatImg atoms; x86 `xb` + `stepX`.
`blt` shows the cost: it is done for RV and rv2arm but left "interim" in the native route (1.16). No cheap fix; row 3.4
removes one of the places.

## 4. Soundness / trust (only with evidence)

| # | finding | evidence | risk |
|---|---|---|---|
| 1 | No proof escape in the area. | section 2 row 6 | none |
| 2 | Coverage, not soundness: native ARM rejects `blt`. `jk (.blt …) = 0` = "rejected" (NatEnc.lean:17-18, :34), so `compileNano` returns nothing for a source whose J code has a signed branch, while RV compiles it. The correctness theorem stays true (it speaks about accepted sources). Whether Gen emits `blt` for real programs I did not check. | cited lines | A reader may assume RV and ARM accept the same sources. Say so in README/TRUST_READ, or finish `blt` in JArm. |
| 3 | All target theorems in the area are conditional on a hypothesis structure (`A64Sem`, `A64SemN`, `X86Sem`) plus `hwin : 2^31 ≤ M.ramStart`. The instances are outside my area (Arm/apc/Blocks, X86K/KSem); I did not check them. `NativeTemplatesOK` is NOT discharged anywhere I found (ArmDMNTop.lean:11 still takes `H`). | NativeTop.lean:23-35; grep for `NativeTemplatesOK` | Low if no doc presents `compileNative` (GenArm) as proved. `Arm/apc/Blocks/AxiomsDMNTop.lean:5` prints its axioms, which can look like a release check. |
| 4 | Two machines named `armDM`: Spec/ARM/DeepMind.lean:27 (the statement's) and Arm/apc/Blocks/ArmDM.lean:29 (proof side, own `obsDM`), bridged by `armDM_lift` (ArmDMTop.lean:26). Outside my area and not checked; listed because the names invite confusion. | cited lines | Rename the proof-side one (`armDMP`). |
| 5 | `GTarget.Laws.off_le` comment allows offsets ≥ 2^64 for non-return pcs and the native image uses that (`2^64 + pc`, NatImg.lean header). Sound as stated (`entry` is modulo 2^64, GTarget.lean:112), but it is a trick a reader must know; it is explained only in comments. | GTarget.lean:113-116 | none; keep the comment. |

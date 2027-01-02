# Review: Nano/Run, machine-independent half (run-core)

Branch keep_round1_integ2 @ 46e2b4b7. Read-only review, 2026-12-10. Scope: the 83 `.lean` files of `Nano/Run` not
starting with Arm/JArm/Nat/Target/GTarget (14,483 lines) plus `Nano/Run/README.md`.

Method: static only. No Lean toolchain in the review container, so nothing was built; "build warnings" below are
predictions from the text. Checks run: header comment of every file read; README claims checked against the code;
every path named in a comment checked for existence; token-level search for declarations never referenced;
`set_option` / `#eval` / `sorry` / `axiom` / `TODO` grep; import closure for redundant imports; a textual scan for
hypotheses never named in their proof.

Not covered: proof bodies were not read line by line (only SafeX, J, RunsDef/RunsShift, Rel, Loop, Templates and the
duplicated loop block were read in full); `SimW`/`SimX` Sail lemmas, `NdCG*`, `CjUnique`, `Host*` were checked by
header and grep only.

Clean results: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `#eval`,
`#print`, `#check`, `TODO`, `FIXME` or linter-off option in the area. Every module has at least one importer.

## 1. Things that are wrong or do not make sense (ranked)

| # | Where | What | Fix |
|---|---|---|---|
| 1 | `README.md:10` vs `Testing/notes/TRUST_READ.md:1104-1119` | README says the folder is "all proof". TRUST_READ lists 13 Run files (NdSem 82 lines, NdProg 51, HeapEV 46, EVX, EVXP, EVXL, EVXT, EVXC, EVXF, RunsDef, RunsShift, Call, NdTop) inside the statement's closure: `memoryNeeded` is `Msp` (`RunsDef.lean:48`), defined from `RS` (`RunsShift.lean:12`) = `semAtF`. | Say in the README which files define the work bound and are therefore read by a reviewer of the statement. |
| 2 | `README.md:81` vs `Call.lean:12-33`, `Target.lean` | "one field per J constructor (14)". `J` has 15 constructors (`blt`, `Call.lean:33`) and `StepLaws` has 15 fields. | 14 → 15. |
| 3 | `README.md:50-52` vs `EVSDefs.lean:2`, `EVX.lean:3-4` | README: plain-run contracts `EVH`, `EVHw`, `DefX` "remain ... next to their S twins". They do not exist (no declaration of those names); EVSDefs says "the only contracts since the plain `Star` ones were removed". | Delete the README sentence. |
| 4 | `Loop.lean:1-6` | Header promises the fuel loop "by induction on the fuel" with invariant `P`. The file (27 lines) has no run theorem. Only `upd2` is used elsewhere (`EVSLoop.lean:116`, `CapRun.lean:615`); `LoopR`, `dec`, `head`, `Env` have no users (EVXL has its own `decE`, `loopHead`). | Delete the file; see 3.1. |
| 5 | `Templates.lean:1-5` | Header describes "IF (value mode)" specified by contract `PV`. The file has no IF template or theorem; it holds slot/frame helpers and `popN`. `PV` (`:11`), `EV` (`:54`), `EVw` (`:134`) are never used. | Rewrite header; delete the three structures. |
| 6 | `HeapEV.lean:3`, `EVSFin.lean:1` | Both name shapes `Fin1`/`Fin2`/`Fin3`. Only `Fin1` exists (`HeapEV.lean:39`), a plain `Star` shape with no user; `Fin2`, `Fin3` do not exist. | Delete `Fin1`; fix both headers. |
| 7 | `CallA.lean:2` | Header lists `call_liveA`; no such declaration (file has `proA`, `pro_runA` only). | Fix header. |
| 8 | `Call.lean:1-7` | Header describes a call statement with an abstract hypothesis `Body`. `Body` occurs nowhere else in the file; the file is now the J machine itself (`J`, `St`, `step`, `Star`, link layout). It is still titled "Astra-11 probe 2". | Rewrite header as "the J machine". |
| 9 | `Call.lean:50` vs `Call.lean:52-55` | Field doc: "return addresses are byte addresses `b + 4·pc`". The next field makes them `b + ly.off n` (16n on rv2arm, variable on native ARM). | Fix docstring. |
| 10 | `SafeRun.lean:7`, `EVSCall.lean:3` vs `JLay.lean:47` | "jalr: the target is base + 4j" / "base + 4·ret". `SafeX` requires `K.base + s.lo j`. | Fix both comments. |
| 11 | `JLay.lean:18`, `GenMain.lean:2,59`, `StartSafe.lean:2` | Machine-independent files say "Sail memory", "Sail-safe steps", "lifts them to Sail". JLay's own header says "no Sail model here". | Say "the target's". |
| 12 | Old paths in headers | `Proof/Call.lean`, `Proof/Templates.lean` (`CallExact.lean:1`); `Proof/Call.lean` (`Expr.lean:1`); `Proof/ExprExact.lean` (`ExprBridge.lean:2`); `Proof/Expr.lean`, `Proof/Bridge.lean` (`ExprExact.lean:1,3`); `Proof/NdSem.lean` (`NdCG.lean:2`); `Proof/EVX*` (`NdSem.lean:5`); `Proof/GenTop.lean` (`NdProgW.lean:1`, now `Nano/Codegen/GenTop.lean`); `Machine/RvTarget.lean` (`SimX.lean:3,187`); `Nano/V2/Gen.lean`, `Nano/V2/Enc.lean` (`Bridge.lean:2`, now `Nano/Base/V2/`); `C/GenArm.lean` (`A64SemN.lean:2`, now `Nano/Codegen/GenArm.lean`). | Mechanical rename. |
| 13 | Notes moved to `archive/` | `Testing/notes/NANO_V2_CG.md` (`Call.lean:2`), `BACKEND_GROWTH.md` (`Call.lean:31`, `SignedCmp.lean:2`), `NATIVE_ARM_PROOF_PLAN.md` (`A64SemN.lean:2`), `CLEANUP_PLAN` (`README.md:52`) are under `Testing/notes/archive/`. | Add `archive/`. |
| 14 | `README.md:1,15,17-22` | Line 1 admits the body uses old folder names (`Proof/Machine`, `Proof/Gen`, `Proof/Main`). Table says 131 files / 25,021 lines; current count is 131 files / 25,049 lines. | Rename in place; regenerate the count. |
| 15 | `JNorm.lean:8` | Refers to `JLay.SafeX`; the name is `SimW.SafeX`. | Fix (or see 3.5). |
| 16 | 46 of 83 files | Headers start with process labels ("Opus box E", "Astra-11", "EVS P7a", "part (B)", "A2'", "box D"). They name who wrote the file, not what it is; a new reader cannot resolve them. | Drop the labels. |
| 17 | `EVSLeaf.lean:1`, `EVSCall.lean:1`, `EVSTail.lean:1`, `EVSComp.lean:1` | "Same proofs as EVXP", "As EVXC", "(EVXT) as", "As EVX with SafeX runs": the EVX* files now hold semantics only, so there is no plain proof to compare with. "Safe retrofit" likewise describes history. | Reword. |

## 2. Build warnings and options visible statically

| # | Where | What | Fix |
|---|---|---|---|
| 1 | `NdCGt.lean:8`, `NdCGw.lean:8` | `set_option maxHeartbeats 1000000` without `in`: covers every theorem to the end of the file (239 and 191 lines). | Put `in` on the theorems that need it, so a slow new lemma is noticed. |
| 2 | `ExprBridge.lean:106` | `maxHeartbeats 2000000 in` for `encG_alu` (highest in the area). | Split by `op` into 8 lemmas, or state why in a comment. |
| 3 | `NdWidthB.lean:157` | `maxHeartbeats 1000000 in` on a `mutual` block. | Acceptable; add a one-line reason. |
| 4 | `SimW.lean:16,282,287`, `SimX.lean:24` | `maxRecDepth 100000 in` on `g5_wJ`, `encBt12_eq`, `encBt16_eq`, `encBt28_eq`. Three are the same lemma for offsets 12/16/28. | One lemma over the offset (see 3.6) leaves one override. |
| 5 | `CapRun.lean:188` | `finCap_of` takes `hP : EVHwS …`; the term-mode proof never uses it (certain: no tactic can pick it up). Expect an unused-variable warning. | Remove `hP` and update callers. |
| 6 | `SimW.lean:283,288`, `SimX.lean:25` | `hf : f3 < 8` is not named in the proofs (`unfold; rw; encbits`). Estimate: unused unless the `encbits` macro uses the context. | Build and check; drop if unused. |
| 7 | 19 files | 33 imports already implied by another import of the same file. Worst: `SemCases.lean:4-8` (4 of 5), `EVSDefs.lean` (4), `CapRun.lean` (3), `SimW.lean` (3), `SimXB.lean` (3). Harmless to the build; they hide the real layering. | Delete; list from the import-closure script (redo before editing). |
| 8 | `Loop.lean:14` and `Expr.lean:11` | `LoopT.upd2` and `upd_upd` are the same statement with the same proof. | Keep `upd_upd`. |
| 9 | `Rel.lean:41` | `relP_of` has no user. | Delete. |
| 10 | Area-wide | Estimate: about 330 further hypotheses are never named in their proof but the proof uses `omega`/`simp`, which can use them silently; a text scan cannot decide these. Most hits: CjUnique 32, NdCG 27, CapRun 22, RoomRun 19. | Take the real list from one `lake build` log. |
| 11 | `Call.lean:91`, `Expr.lean:92` | `Nat.pos_of_ne_zero`, `Nat.lt_of_lt_of_le`: current names, not deprecated in 4.35 as far as I know (estimate, not built). | None. |

Other declarations referenced only inside their own file (candidates for `private`, not dead): `Call.lean`
`step_b`, `step_w`, `Mc_src`, `copy_prefix`; `Expr.lean` `liB_prefix`; `GenRun.lean` `defsJ_ge`; `GenMain.lean`
`wlen`, `hs_len`, `par_sc`; `NdDef.lean` `patchR_get`, `toU_toNat_lt`, `toNat_toU`; `NdTop2.lean` 8 helpers.

## 3. Organization and extensibility

| # | Topic | Evidence | Proposal | Kind |
|---|---|---|---|---|
| 1 | Dead leftovers of the plain layer | `Loop.lean` (all but `upd2`), `Templates.lean:11,54,134`, `HeapEV.lean:39`, `Rel.lean:41` (rows 1.4-1.6, 2.9). | Delete; `EVXL` then imports `Call` instead of `Loop`. | safe mechanical |
| 2 | A new J instruction touches about 12 places | One `match` per file on the constructor: `Call.lean` (`J`, `step`), `JLay.lean:31` (`SafeX`), `ExprExact.lean:16` (`encG`), `RvEnc.lean:39,84` (`encJ`, `encJX`), `ExprBridge.lean:15` (`GoodW`), `SimXB.lean:10` (`GoodX`), `NoW.lean:12` (`dstOk`), `CjUnique.lean:87,96,106` (three key tables), `Target.lean` (`StepLaws` + dispatch), plus one field proof per target and `ArmEnc`/`NatEnc`. | Put the static data in one table per instruction (fields, ranges, destination register); derive `GoodX`, `dstOk` and the CjUnique keys from it. | needs design |
| 3 | Static ranges stated three times | `SafeX` (`JLay.lean:31-49`) repeats the register/immediate/offset ranges of `GoodW` (`ExprBridge.lean:15-30`) and `GoodX` (`SimXB.lean:10-14`); `JOK` (`JNorm.lean:27`) adds the jal range again. The ExprBridge comment says "as in `SimW.SafeX`". They already differ on purpose in small ways (`alu`: `rd ≠ 0` only in SafeX; `jal` range only in SafeX/JOK), which is easy to break. | `SafeX := JOK ∧ dynamic part`, with the differences named. | needs design |
| 4 | Two encoders and two range predicates for one machine | `encJ`/`GoodW` (11 constructors meaningful; `srli`, `bne`, `sb` are `False`, `ExprBridge.lean:27-29`) next to `encJX`/`GoodX` (all). The README says the non-X run predicates `Safe`/`SStar` were deleted; the non-X encoder and predicate were kept (`encJ` 6 files, `GoodW` 3 files). | Fold `GoodW` into `GoodX` and `encJ` into `encJX`. | needs design (proofs in ExprBridge, SimXB) |
| 5 | Namespaces do not say what things are | J machine in `CallProbe` (9 files); machine-independent layout and `SafeX` in `SimW` (`JLay.lean:7`, `RvEnc.lean:8`, `JNorm.lean:15`; the headers apologise: "names stay in namespace `SimW`"); 54 files in `Templates`, including contracts and whole-program theorems; `LoopT`, `CjU`, and `NanoMain` inside Run (`RunsDef`, `RunsShift`). | `CallProbe` → `J`/`JM`; `SimW` layout part → `JLay`. Large but purely textual. | safe mechanical (wide diff; do it alone) |
| 6 | File-name prefixes are historical | `EVX*` = semantics, `EVS*` = contracts and run rules, `Cap*`/`RoomRun` = failure rules, `Nd*` = node level, `NdCG{,v,t,w,m}` = exactness cases, `SimX`/`SimXB`. None of this is readable from the names; only the README decodes it. `ExprEV.lean` (36 lines) holds two helpers used only by `EVSLeaf`. | Subfolders `Run/J`, `Run/Sem`, `Run/Safe`, `Run/Exact`, `Run/Rv`, `Run/Host`; merge `ExprEV` into `EVSLeaf`, `EVXF` (17 lines) into `EVXP`, `EVSProg` (24) into `CapProg`. | safe mechanical (moves), names need design |
| 7 | Two slot-address definitions | `CallProbe.slotAddr p k S0` and `Templates.slotAddr p S0 k` (`Templates.lean:26`), different argument order, bridged by `ExprEV.lean:9` `slotAddr_eq`. | Keep one. | needs design (which side moves) |
| 8 | Success and failure rules duplicate their prefix | `EVSLoop.lean:96-160` vs `CapRun.lean:595-659`: 65 lines each, 46 identical, 19 differ ("head and decrement"). CapRun already factored this for IF (`CapRun.lean:216`). The README accepts the split; the shared prefix can still be one lemma per fragment. `CapRun.lean` is 850 lines, the second largest file. | Extract `loop_head_dec` (and the same for LET / PAIR if the pattern repeats; not checked). | safe mechanical |
| 9 | A new prim touches if-chains on prim numbers | `pn = 1 … 8` literals: `NdSem.lean` 16 sites (`primS :127-130`, `primLen :162-163`, `primT :166-167`, case split `:311-326`), `CapNode.lean` 15, `NdWidthB.lean` 6, `NdCGw.lean` 4, `Rel.lean:16` (`pn == 6 || pn == 7`), `NdRun`, `NdWidth`, `NdCG`. | One table `prim n ↦ (arity, semantics, template, length, releasing?)` as for the BIN ops (`OpTab`); `primS`/`primT`/`primLen` read it. | needs design |
| 10 | Run depends on SelfHost | `RunsShift.lean:6-7`, `SemCases.lean:4-7`, `GenMain.lean:4-5` import `Nano.SelfHost.Bridge.*`; so `RunsDef`, `GenMainN`, `Host*` sit above SelfHost while the rest of Run sits below it. `lt_room` (`RunsDef.lean:70`) must take `ShiftInv` as a hypothesis because its proof (`SelfHost/Bridge/MainShift4.lean:209`) is above it. | Move these files to their own folder (e.g. `Nano/Top` or `Run/Host`) so the two layers are visible. | safe mechanical |
| 11 | `SemCases.lean:1-3` | "split out of GenImpl / GenStageE": names that no longer exist in the tree (not found by search). | Drop. | safe mechanical |

## 4. Soundness / trust risks (with evidence)

| # | Where | Risk | Evidence | Suggested action |
|---|---|---|---|---|
| 1 | `RunsDef.lean:8-48`, `RunsShift.lean:12` | The meaning of `memoryNeeded` in the headline is a non-computable least-search over the J-level kinded semantics, not over the source language. `thr = lfind (GoodU p x) 0 (2^32)` with `open Classical`; `GoodU` quantifies over `RS` = `semAtF` of the code generator's own machine semantics (`NdSem.sv`, `NdProg`). A reader of the statement must read about 280 lines of Run (TRUST_READ:1104-1119) to know what the bound is. REVIEW.lean already says the OOM clause is "close to definitional". | As cited. | Not a bug. State it in the Run README (row 1.1) and keep the 13 files' definitions free of proof-only clutter. |
| 2 | `RunsDef.lean:45` | `lfind … 0 (2^32)` returns `2^32` when no `u ≤ 2^32` is good. `good_thr` (`:50-51`) shows `GoodU` holds at `2^32` vacuously (`hb + u ≤ 2^32` with `hb ≥ 2^31` cannot hold; proof is `omega`). So for a program that cannot fit, `Msp` is about 4 GiB rather than "undefined". | As cited. | Fine, but worth one sentence in the docstring of `Msp`: the value for programs that never fit. |
| 3 | `JLay.lean:31-49` vs `ExprBridge.lean:15-30` | Rows 3.3/3.4: the range predicates are maintained by hand in parallel. A mismatch cannot make a false theorem (each is used as a hypothesis and discharged), only an unprovable one, so this is a maintenance risk, not a soundness risk. | As cited. | See 3.3. |

No evidence of an unsound step was found in the area. The limits of that statement: static review, proofs not
re-checked, and `Testing/scripts/review_axioms.sh` not run here.

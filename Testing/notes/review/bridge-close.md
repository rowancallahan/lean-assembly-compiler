# Review: `bridge/Bridge/Close/` (area `bridge-close`)

Branch `keep_round1_integ2` @ 46e2b4b. Read-only review; this file is the only change.

**Scope.** `bridge/Bridge/Close/`: 111 `.lean` files (22,340 lines) plus `README.md`. No file in this folder is a
generated Cert/SrcLink file (only `PreNames.lean` holds a generated list, and its header says so, `PreNames.lean:4`).

**Method.** Not built (no `lake build` run): everything below is from reading and grep. Read in full or nearly:
`README.md`, `Gen`, `Final`, `Prelude`, `PreludeX` (defs), `Rename` (defs), `FullLpMain`, `FullOkMain`, `ProgCkSuf`,
`ProgCkEmit`, `ProgCkSplit` (defs), `LoopParser`, `FullTy`, `FullIt`, `FullLpCtx`, `DefThm.cases_step`. For the other
~95 files: header comment, import list, declaration names, and targeted greps. Proof bodies were not checked.

**Not covered.** Proof bodies of the large files (`LoopNoCEmit` 1,478, `Loop` 1,209, `NokComplete` 931, `Prefix` 854,
`RecNodup` 681, `Hd`, `NTr`); real compiler warnings; whether each `import` is needed (only the two cases in table 2
are confirmed); `Testing/denotes_real/` drivers beyond the header of `CloseE2E.lean`.

Clean results: no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `opaque` in the folder;
no `TODO`/`FIXME`; all 111 modules are in `BridgeReal`'s roots (`bridge/lakefile.toml`); `PreludeX.lean`'s sha256
matches `EXP_PRELUDEX` in `Testing/denotes_real/check_prelude.sh:9` (569db36c…).

## 1. Things that are wrong or do not make sense

| # | where | what | fix |
|--:|---|---|---|
| 1 | `Gen.lean:1,4`; `Final.lean:3`; `Testing/denotes_real/CloseE2E.lean:1` | Headers describe "ONE Bool check `CloseOk K kf o pre`". No `CloseOk` exists. The checks are `PreOk pre` (`Gen.lean:152`) and `ProgCk`/`ProgCkN` (`Gen.lean:193,198`). | Rewrite the three headers with the current names. |
| 2 | `README.md:12,14` | Lists `FullG1..6`, `Demo`, `LoopDemo`. None exists (removed in consolidation rows D3b/D2, `Testing/notes/CONSOLIDATION.md:279-280`). | Delete the two mentions. |
| 3 | `FullOkMain.lean:2` | "The loop slice (ALT-C) is the one hypothesis until it lands; then `fullOkEv_emitXs'` drops it." It landed (`FullLpMain.lean:14,21`), and `fullOkEv_emitXs'` does not exist. | Say the hypothesis is discharged by `lpSlice_emitXs` in `FullLpMain`. |
| 4 | `FullPdIt.lean:3,130` | "`.pd`: WIP" and a section titled "(WIP)". `pdB_full` (`:74`), `pdSlice` (`:448`) and `PdNok.pdSlice_emitXs` (`PdNok.lean:103`) are proved. | Drop "WIP"; name the three theorems. |
| 5 | `FullPAux.lean:1`, `FullPAuxGen.lean:1`, `FullPAuxTab.lean:1`, `FullPCs.lean:1`, `FullPCsSyn.lean:1` | Headers name the module `Bridge.Close.FullAux`, `FullAuxGen`, `FullAuxTab`, `FullCs`, `FullCsSyn`. The files are `FullP*`; and `FullAux.lean` is a different, existing file. `FullPCs.lean:1` also cites `FullAuxGen.aux_full`. | Use the real module names. |
| 6 | `Prelude.lean:3,9,11` | (a) cites `Joint.joint_close`, which `Main/Joint.lean:9` calls an earlier form; (b) lists `preludeX` as 5 theorems, but it has 7 (`deceq_bool`, `bool_sep` missing, `PreludeX.lean:99-106`); (c) calls the hypothesis `accPre`; it is `PreludeOk.acc` (`Final.lean:350`). | Update the header. `check_prelude.sh:14` only prints this file's hash, so no expected hash changes. |
| 7 | `Rename.lean:5-6` | Header names `ev_rename`, `ren`, `builtinB`. Actual: `ev_ren` (`:130`), `renX` (`:25`), `builtins` (`:14`). | Rename in the header. |
| 8 | `CasesStep.lean:6` | "The model step is `cases_step` (CasesStep2)". No `CasesStep2`; `cases_step` is at `DefThm.lean:169`. | Point to `DefThm`. |
| 9 | `ProgCkSuf.lean:1` | "the other four conjuncts": `ProgCkE` has three besides `allSuf` (`ProgCkEmit.lean:20-26`); the fourth fact of `emitXs_progCk_facts_ev` is discarded at `ProgCkSuf.lean:28`. | "the other three". |
| 10 | `Gen.lean:196-199` | Docstring of `ProgCkN`: "`ProgCk` holds of the renamed program". The body calls `ProgCk0`; `ProgCk` is recovered later in `Final.lean:339-340`. | Say `ProgCk0`, and that the name check follows from `renamed_names`. |
| 11 | `LoopParser.lean:1` | Refers to "the old `ParserEarlier` fact"; that name occurs nowhere else in `bridge/`. | Drop the historical clause. |
| 12 | `README.md:19-23` | Count table says 22,337 lines; actual 22,340 (proof 22,133). `bridge/README.md` totals inherit the drift. | Recount (estimate: 3 lines, from `Gen.lean` 205→208). |
| 13 | `Testing/notes/TRUST_READ.md:248-565` (refers into this area) | Line numbers and file lengths are stale: `PreOk` listed at 144, is `Gen.lean:152`; `PreludeOk` 346, is `Final.lean:349`; `gen4Stmt` 306, is `Ite.lean:277`; `Ite.lean` "512 lines", is 482; `decHead` 29, is `DeqHead.lean:30`. | Regenerate with `trust_closure.sh` after the next change to these files. |
| 14 | `FullLpSann.lean:1`, `FullLpSdd.lean:1`, `FullLpShd.lean:1`, `FullLpSite.lean:1`, `FullLpSzA.lean:1`, `FullLpSzX.lean:1` | Six identical headers: "a side fact of the loop group's full-table check". The reader cannot tell them apart. Their results: `lpCtx_ann`, `lpCtx_dd`, `lpCtx_hdBs`, `lpCtx_iteZ`, `lpCtx_hz`, `lpCtx_hauxZ`. | One line each naming the result and which `lpParts_of_groups` argument it feeds. |
| 15 | `DdRen.lean`, `FullWf.lean`, `LoopNoCEmit.lean` (1,478 lines), `LoopNsc.lean`, `ShNInj.lean`, `FullPInh.lean` | No file header at all. | Add a 2-line header each. |
| 16 | 99 of 111 headers | Headers carry work-package tags (`PROGCK-ALT-C` ×34, `CLOSE-B` ×31, `EXPR-1`, `GEN-FACTS`, `T6`, `T7`, `G5`, `INTEGRATOR`, …) that are explained only in `Testing/notes/archive/`. | Either a short legend in `README.md` or remove the tags. |
| 17 | `LoopTemp.lean` | "Temp" means "temporary model" (`:1`), but the name reads as a temporary file. | Rename to `LoopTempModel` or `LoopSuccTyped` (needs lakefile root + 2 importers). |

## 2. Build warnings and hints visible statically

| # | where | what | fix |
|--:|---|---|---|
| 1 | `DefThm.lean:179-180` | `cases_step` takes `hnC` and `hnM` and never uses them (the proof uses only `hkC`, `hkM`, `:213-216`). Callers must still supply them. | Remove both and the matching arguments at call sites (`Kinds.lean`). Confirmed by reading; the only confirmed unused hypothesis. |
| 2 | `LoopNoC.lean:378-384`, `LoopNoCEmit.lean:1476-1478`, `LoopNsc.lean:146-147`, `FullLpMain.lean:40` | 13 `#print axioms` lines print on every build. | Keep at most the one on `progCkE_emitXs`, or move all to a gate script that compares the output. |
| 3 | `FullTy.lean:1-9` | Empty module: header, imports, `namespace`/`end`, no declaration. Imported by `FullLpH.lean` only. | Delete the file, its lakefile root, and the import in `FullLpH.lean` (which then needs `FullIt`/`StepB` directly if it used them through this file). |
| 4 | `LoopParser.lean:10-17` | The file's one theorem `emitXs_loop_selfOk'` restates `LoopNsc.emitXs_loop_selfOk` (`LoopNsc.lean:112`) and proves it by that name. Its `import Bridge.Gen.Calls` is only for the `open`. | Delete the file; use `emitXs_loop_selfOk` in `FullLpSelf.lean`. |
| 5 | `FullPInh.lean:23`, `ItTab.lean:114` | `set_option linter.deprecated false in` on `infer_mk` / `infer_prod`. The deprecated name is not visible from the source. | Build once without the option, replace the name the warning gives, drop the option. |
| 6 | `NokComplete.lean:428`, `FullLpSite.lean:101` | `maxHeartbeats 4000000` on `case_appN` and `auxIte_app_case`. The second says it "mirrors" the first; both are the same case split. | See table 3 row 4: one shared lemma removes one override. |
| 7 | `NTr.lean:353-354`; `NokComplete.lean:704,734` | `maxRecDepth 20000` + `maxHeartbeats 2000000` on `ntr2`; `2000000` on `decX_eqU`, `decX_eqN` (two near-identical proofs). | `decX_eqU`/`decX_eqN`: state once over the instance term. `ntr2`: split per constructor into lemmas. Needs a build to confirm. |
| 8 | `FullAux.lean:15,23`, `FullSide.lean:67`, `NGood.lean:136`, `Prefix.lean:289,398,560`, `ProgCkSplit.lean:47` | Names that occur once in `bridge/`, `Main/`, `Testing/denotes_real/` (so never used): `thmOk_close`, `thmOk_parts`, `eq_ne_self`, `wfk_N`, `allSuf_cons`, `df_single`, `cnsts_spine`, `ProgCkN'`. Grep by last name component; a use through dot notation would be missed (estimate: unlikely for these). | Delete after one build confirms. |
| 9 | 474 uses of `decide`, of which ~75 `decide +kernel` (`PreM` 17, `ItTab` 12, `FullPInh` 11, `Final` 11, `AvoidShape` 10) | Not a warning. They evaluate fixed prelude tables in the kernel; build-time cost not measured. | None now; note for build-time work. |

## 3. Organization and extensibility

| # | what | evidence | kind |
|--:|---|---|---|
| 1 | The same lemma proved twice or three times, kept apart by sub-namespaces (`P`, `LpSdd`, `NokC`) or `private`. `itRK_it` ×3; `renN_renS` ×2; `shOfE_trS` ×2; `lastArg_apps_bvar`, `bvarsE_bvar`, `lastArg_apps_append` ×2; `renX_lift`, `renX_inst`, `renX_uses`, `renX_dropHead` ×2; `renX_eq_app`, `renX_eq_c`, `renN_ite` ×2; `nameRoot_str` ×2; `closeTab_pre` ×2; `ddAll_of` ×2; `nok_app` ×2 (one generalised). | `AvoidDef.lean:57` / `FullPAuxGen.lean:17` / `RecNodup.lean:95`; `AvoidNames.lean:32` / `FullAux.lean:34`; `AvoidShape.lean:23,51,59,67` / `Stored.lean:152`, `FullLpT.lean:38,46,54`; `DdRen.lean:6,15,25,34` / `FullLpSdd.lean:10,19,30,39`; `FullLpSann.lean:134,148,162` / `FullLpSdd.lean:108,115,122`; `FullAux.lean:79` / `RecNodup.lean:554`; `FullPAuxTab.lean:13` / `FullSide.lean:49`; `FullLpSdd.lean:62` / `NokComplete.lean:297`; `NTr.lean:331` / `NokComplete.lean:207` | safe mechanical: keep one copy at the common import (`Rename` for `renX_*`, `Gen` for `closeTab_pre`/`itRK_it`/`shOfE_trS`). About 20 declarations. |
| 2 | Same name, different statement, in sibling namespaces: `str_ne` (`FullLpN.lean:146` vs `P.str_ne` `FullPAux.lean:17`), `wfk_piV'` (`FullWf.lean:39` vs `FullPAux.lean:34`), `noC_of_allC'` (`FullPAuxTab.lean:51` over `allCP`, `FullPdIt.lean:39` over `allCE`). | as listed | safe mechanical: rename by what differs (`str_ne_self`, `wfk_piV_from`). |
| 3 | Namespace `Bridge.Close.P` (6 `FullP*` files + `FullLpKS.lean:12`) exists only to avoid the clashes of rows 1-2. | `FullPAux.lean:12` … `FullPInh.lean:3` | safe mechanical once row 1 is done: drop the namespace. |
| 4 | `auxIte_app_case` re-does `NokComplete.case_appN`'s case split for a second predicate; `FullLpSann`/`FullLpSdd` re-derive rename inversion lemmas. | `FullLpSite.lean:101-102`, `NokComplete.lean:428-430` | needs design: one induction principle over "application node of an emitted term" that both predicates instantiate. |
| 5 | `FullLp*` is 27 files; suffix letters follow the `LpParts{N,S,H,C,T,A,K}` structures (`FullLp.lean:89-169`), but `K2`, `KS`, `All`, `All2`, `Ok`, `Main`, `Self`, `Ctx` and the six `S*` files are not explained anywhere. 9 of them are under 60 lines. | `FullLpCtx` 28, `FullLpMain` 40, `FullLpAll2` 43, `FullLpK2` 44, `FullLpAll` 46, `FullLpA` 49, `FullLpC` 51 lines | safe mechanical: merge `All`+`All2`+`Ok`+`Main` into one assembly file and `K`+`K2`+`KS` into one; add a letter legend to `README.md`. |
| 6 | Small single-purpose files that are glue for one caller: `FullIt` (15), `FullOkMain` (15), `Typed` (16), `LoopParser` (19), `FullTy` (9, empty), `ShNInj` (31), `ProgCkSuf` (33), `FullPEv` (35). | line counts | safe mechanical: fold `FullIt` into `ItTab`, `FullOkMain` into `FullOkEv`, `ProgCkSuf` into `ProgCkEmit`. |
| 7 | Lemmas in another module's namespace: `ShNInj.lean:2` (`namespace Bridge.GenNorm`), `FullLpSann.lean:5` (`namespace Bridge.Gen.Ann`). | as listed | safe mechanical: move `shN_inj` to `Bridge/GenNorm.lean`, the `Ann` lemma to `Bridge/Gen/Ann.lean`. |
| 8 | Statement definitions sit inside proof files. `README.md:16-17` counts 1 spec file, but the headline's `PreludeOk` reaches `PreOk` and its helpers: `Gen.lean` (93 lines by TRUST_READ), `Ite.lean` (34), `DeqHead.lean` (4), `PreNames`, `PreM`, `Kinds`. `Gen.lean` mixes them with proof-only checks (`ProgCk0`, `allSuf`, `shapeB`) and a stray lemma `lamX_inj` (`Gen.lean:201`, used only by `FullLpS`, `FullLpSelf`, `LoopNoCEmit`). | `Gen.lean:108-157` vs `:159-206`; `Testing/notes/TRUST_READ.md:412-432` | needs design: split `Gen.lean` into `PreOk.lean` (statement side) and `ProgCk.lean` (proof side). ROADMAP:43-46 already plans the Spec/ move; this split is its first step. |
| 9 | Adding a record kind to `RK` (`Kinds.lean:19-26`) touches many files: 23 files match on `.lp`, 7 match the other four kinds by constructor, plus one FullOk slice per kind (`FullOkEv.lean:3-8`) and a special case in `allSuf` (`Gen.lean:96-98`). | `grep -l '\.lp nS\|RK\.lp\|\| \.lp '` = 23 files | needs design: a per-kind record (names, read-set, check, step) with the fold, `RecNodup`, `Avoid*` and `Names` proved once over it. |
| 10 | The program-root list is written twice. | `closeRoots` `Gen.lean:174`; literal `["nanoProg","m","k","kb"]` `AvoidDef.lean:155`; `"nanoProg."` string facts `AvoidSelf.lean:193-194`, `DdRen.lean:47` | safe mechanical: use `closeRoots` in `AvoidDef`; one `renS_toList` lemma in `Rename`. |
| 11 | Long repeated binders: `o : List (String × X × X)` 178 times, `sig : String → Option (List Sh × Sh)` 130 times, the same two `open` lines in 35 files. | grep counts | safe mechanical: `abbrev Prog`, `abbrev Sig` in `Rename`/`Kinds`; `variable` blocks. |
| 12 | `ProgCk`, `ProgCk0`, `ProgCkN`, `ProgCk'`, `ProgCk0'`, `ProgCkN'`, `ProgCkE`, `SufE`, `SufOften`, `FullOk`: ten variants across `Gen`, `ProgCkSplit`, `ProgCkEmit`, `ProgCkSuf`. Only `ProgCkE` and `ProgCkN` are read by `Main/Joint.lean` (`:48,99`). | `Gen.lean:183-199`, `ProgCkSplit.lean:20-47`, `ProgCkEmit.lean:20`, `ProgCkSuf.lean:12,18` | needs design: now that `progCkE_emitXs` (`FullLpMain.lean:34`) holds for every accepted program, `Joint` could take `ProgCkN` existentially and the primed variants could become local `have`s. |

## 4. Soundness and trust

No soundness defect found. Items a reader of the trust story should know, each with evidence:

| # | what | evidence |
|--:|---|---|
| 1 | The folder has no escape hatch: no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`. `decide +kernel` is kernel evaluation and adds no axiom. Not confirmed by a build here; the `#print axioms` lines of table 2 row 2 would show it. | grep over `bridge/Bridge/Close/*.lean` |
| 2 | `PreludeOk` (`Final.lean:349-351`) is a hypothesis of the headline and is not proved in Lean for the concrete prelude. It is established by an evaluation run (`Testing/denotes_real/check_prelude.sh:21`, `CheckPrelude.lean`). This is documented (`Final.lean:346-348`, `bridge/README.md` last line). If no `pre` satisfied it the headline would be vacuous; the script is the only guard. | as cited |
| 3 | The per-program check is no longer a hypothesis: `progCkE_emitXs` (`FullLpMain.lean:34-36`) gives `∃ K kf, ProgCkE K kf o` for every `emitXs`-accepted `o`, with no side condition. | read in full |
| 4 | `check_prelude.sh` pins `PreludeX.lean` by hash (`:9,13`, matches now) but only prints the hash of `Prelude.lean` (`:14`), where `closePre`, `dropNames` and `closePins` are defined (`Prelude.lean:21-36`). A change to `closePre` is caught only because the script re-runs the check, not by the hash. Low risk; comparing the hash would make the pin complete. | `check_prelude.sh:9-14` |
| 5 | `close_frag`'s (δ) conjunct speaks of the value the generator emits; for a fuel loop that is the `Nat.rec` translation, and "no Lean theorem relates the two beyond the equations `n.zero`/`n.succ`". This is stated in the header, not hidden; the run-of-`m` conjunct is the one the headline uses. | `Final.lean:6-8`, `Final.lean:327-331` |
| 6 | Stale header names (table 1 rows 1, 6, 13) sit on the files a trust reader opens first (`Gen`, `Final`, `Prelude`, TRUST_READ). They cost reading time, not soundness. | table 1 |

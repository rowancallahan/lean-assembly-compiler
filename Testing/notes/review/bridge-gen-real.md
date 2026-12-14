# Review: bridge/ Gen* and Real* (everything in bridge/ outside Close/)

Branch keep_round1_integ2 @ 46e2b4b7. Read-only review; nothing was built. Paths are relative to `bridge/Bridge/`
unless they start with `bridge/` or `Testing/`.

Scope covered: 108 files, 20,723 lines (`wc -l`): 20 root files, `Gen/` (42 + 6 in `InferN/`), `Real/` (40), plus
`bridge/README.md`, `Gen/README.md`, `bridge/lakefile.toml`.

How it was checked: every file header read; `Real/Tr.lean`, `Gen/Prog.lean`, `ModelExists2.lean` and the statement of
`GenMain.general_frag` read in full; everything else by grep (imports, namespaces, options, duplicate names, users of
each definition across `bridge/`, `Main/`, `Testing/`).

NOT covered: proof bodies were not read line by line; no build was run, so real linter output (unused variables,
unused simp arguments, deprecations) is not in this report; `Close/` only as a consumer.

Clean results: no `sorry`, `axiom`, `native_decide`, `#eval`, `#print`, `#check`, TODO or FIXME in the area.

## 1. Things that are wrong or do not make sense (ranked)

| # | Where | What | Fix |
|---|---|---|---|
| 1 | `ModelExists2.lean:1-2` | Header says "DRAFT, NOT BUILT ... not in any lakefile root" and describes a build risk. It is a root (`bridge/lakefile.toml:33`), it is a finished 10-line proof (`:28-36`), and the headline path calls it (`GenMain.lean:195`). | Rewrite header: built, used by `general_frag`, depends on con-leche's `checkDecls_sound` and `acval_params`. |
| 2 | `Transfer.lean:13` | STATUS says "not part of this package's build, which does not build con-leche". It is a root of `BridgeReal` (`bridge/lakefile.toml:33`). `:8` cites `Typing.lean`, which does not exist. | Replace the STATUS line; name the real file (`Real/Engine.lean`). |
| 3 | `EvSkeleton.lean:1-2,15-16` | Says "SUPERSEDED ... by EvBridge.lean" and "as MiniDenotes.lean"; neither file exists (the Mini spike was removed, `bridge/lakefile.toml:29-30`). The only thing used from the 188 lines is `Fa2` (`:69-71`), by `Gen/InferN/Call.lean:14,25` and `Gen/InferN/Main.lean:89`. It also defines a second `tr` (`:52`) next to the spec `tr` (`Real/Tr.lean:38`). | Move `Fa2` to a small util file, delete the rest (see 3.4). |
| 4 | `Real/NanoSDen.lean:1-4` | Header is a copy of `NanoADen`'s: it describes `br_mul64`/`br_add64`, `*`/`+`. The file proves subtraction (`conv_subLit`, `:29`). | Rewrite the header for `-`. |
| 5 | `Real/EngineLam.lean:3-5` | Header lists `wfk`, `substD`, `den_move` as this file's content. They are defined in `Real/Scope.lean:14,27,39`. This file holds `den_substD` (`:23`) and `beta_den` (`:81`). | Drop the three bullets or point to `Scope.lean`. |
| 6 | `Gen/Check.lean:1-7,80-90` | Header presents `GenOkC` as "the Bool stream check behind the generator", "evaluated by `#eval`", feeding "`Bridge.General`". `Bridge.General` does not exist; `GenOkC`, `GenOkS`, `GenOkP`, `preThms`, `progNames`, `genTab`, `genThms` have no user outside this file (grep over bridge/, Main/, Testing/). Only `hasDefn`/`hasThm`/`preOk`/`lookup_sem` and the table defs are used. | Delete the dead defs, retitle the header to what is left. |
| 7 | `Gen/README.md:13` | Lists demos `Demo`, `DemoFrag`; no such files. `:9` presents `GenOkC` as a live check (see row 6). | Remove both mentions. |
| 8 | `bridge/README.md:10` | Lists `Main` (per-construct demos) under `Bridge/*.lean`; there is no `Bridge/Main.lean`. | Remove. |
| 9 | `Real/NatPin.lean:2`, `Real/NanoDen.lean:71` | Refer to `Bridge.Main` and `Bridge.Real.Data.DsM`; neither exists. | Reword ("the stream check is `natPin`, used by `GenMain.general_frag`"). |
| 10 | `GenMain.lean:13` | "the statement of `Bridge.nano_input`": no such theorem anywhere in the repo. | Remove or name the real consumer. |
| 11 | `Real/NanoTiny.lean:4`, `NanoR.lean:4`, `NanoL.lean:4`, `NanoA.lean:3`, `NanoC.lean:3`, `NanoF.lean:3`, `NanoLet.lean:3`, `NanoP.lean:3`, `NanoS.lean:2`, `EngineAdd.lean:2` | Each says the emitted `o*` was obtained by `#eval` in `Testing/denotes_real/CheckNano.lean` (or `CheckTiny.lean`). Those files do not exist, so the literals `oM`, `oR`, ... have no stated provenance. | Either restore a check file or say "literal, not re-checked". |
| 12 | `Gen/Gen.lean:6`, `Gen/Write.lean:2`, `Real/VType.lean:7` | Refer to a check named `GenOk`. The defined names are `GenOkF` (`Gen/Frag.lean:135`), `GenOkFL`, `GenOkC`. | Say `GenOkF`. |
| 13 | `Typed.lean:9` | "Still open: `emit ... → Wf`". `Check.lean:1-4` says it does not hold in general. One of the two is out of date; and nothing uses `Wf` downstream (row 3.4). | Delete with the file, or state which is current. |
| 14 | `Gen/Infer.lean:1-3` | Header describes `inferX` as the aux-def type source. `inferX` (`:28`) has no user outside the file; only `spine`, `dropPi`, `piTele` are used. | Delete `inferX`, rename file to what it holds. |
| 15 | `Gen/BufPrelude.lean:5` | "the equations the bridge would read are not generated yet", but `GenBuf.lean:1-8` handles all five buffer prims from stored equations. Looks stale (estimate; not traced). Only user: `Testing/denotes_real/GenFragE2E.lean`. | Update or move the file to Testing. |
| 16 | `Gen/ShapeB.lean:1-3` | "copied verbatim here so that `Close.shapeB e = ShapeB.shapeB e` is `rfl` once both are merged". Two copies exist (`:19`, `Close/Gen.lean:166`) and no lemma links them. | Keep one (see 3.3). |
| 17 | `GenMain.lean:8` | "the generator runs it per program (`hm`, plus `ProgOk`)". `Gen/XshProg.lean:1-4` proves this for every `emitXs`-accepted program; no per-program run is needed any more. | Reword. |
| 18 | `bridge/README.md` table, `Gen/README.md` table | Line counts 43,938 and 10,727; `cat | wc -l` gives 43,063 and 9,772 today. Either stale or a different counter. | Regenerate or drop the numbers. |
| 19 | `bridge/lakefile.toml:1,4`, many headers | Cite `DENOTES_SPIKE.md`, `DENOTES_GENERAL §x`, `EXPR.md §10/§12` without a path; all three are in `Testing/notes/archive/`. `UNIVERSE_NOTE.md` / `Universe.lean` (`ModelExists2.lean:4`) do not exist. | Give the archive path once in `bridge/README.md`; drop dead cites. |
| 20 | headers, e.g. `ModelExists2.lean:4`, `Gen/ShapeB.lean:1`, `Gen/MidTab.lean:2`, `Gen/DdAll.lean:2`, `Gen/ProgMono.lean:1`, `Transfer.lean:13` | Work-item code names (FABLE-MINI, ALT-A, CLOSE-B, NOK-COMPLETE, GEN-FACTS, DENOTES-3/4, DENOTES-S2) with no glossary. A new reader cannot resolve them. | Replace by the file or theorem they stand for. |
| 21 | No header at all | `GenScope.lean`, `Gen/Ann.lean`, `Gen/AuxEqsOk.lean`, `Gen/Calls.lean` (961 lines), `Gen/DefEqsOk.lean`, `Gen/EmitScope.lean`, `Gen/HeadsSc.lean`, `Gen/IteThmsOk.lean`, `Gen/Local.lean`, `Gen/NoContZ.lean`, `Gen/PreThmsOk.lean`, `Gen/InferN/{Call,Ite,Lit,Pair}.lean`. | One-line header each. |

## 2. Build warnings and hints visible statically

No build was run; unused variables and hypotheses could not be measured. What grep shows:

| # | Where | What | Fix |
|---|---|---|---|
| 1 | `Gen/Ann.lean:3` | `set_option linter.unusedVariables false` for the whole 634-line file, so its unused hypotheses are hidden. | Remove the option, build, delete or `_`-prefix what the linter reports. |
| 2 | `Gen/InferN/Lit.lean:57` | `maxHeartbeats 4000000` on `case_bin` (20x default), with `maxRecDepth 100000` at `:56`. | Split the proof per operator (the statement is already generic in `n`); at least add a comment saying why. |
| 3 | `Gen/AuxEqsOk.lean:267`, `Gen/InferN/Main.lean:103` | `maxHeartbeats 1000000` on `aux_app`, `case_app`. | Extract the argument-list step as a lemma. |
| 4 | `Gen/IteThmsOk.lean` (4), `Gen/InferN/Lit.lean` (4), `Gen/InferN/Ite.lean` (3), `Gen/PreThmsOk.lean` (2), `Gen/InferN/Pair.lean` (2), `Gen/AuxEqsOk.lean:90` | 16 uses of `set_option maxRecDepth 100000 in`. | Likely caused by `simp`/`decide` on large closed terms; prove once as named `decide +kernel` facts and reuse. Needs a build to confirm. |
| 5 | `Gen/IteThmsOk.lean:73-111` | 18 lines of the form `simp [...]; try decide +kernel`. `try` hides whether `simp` already closed the goal; if it did, Lean would report an error without `try`, so some are dead. | Build once without `try`; keep `decide +kernel` only where a goal remains. |
| 6 | `GenMain.lean:21-36`, `Gen/Check.lean:8-21` | Imports of modules whose namespace is never mentioned in the file and that nothing else uses: `Real.NanoCDen`, `NanoNDen`, `NanoFDen`, `NanoLetDen`, `NanoSDen`, `NanoP`, `LamDemo` (grep: zero references to these namespaces in bridge/, Main/, Testing/). | Delete the imports; then the modules are leaves (see 3.5). Estimate: heuristic by namespace, confirm with a build. |
| 7 | `Gen/EqHead.lean` (`GenIte`), `Gen/Frag.lean` (`GenPrims`), `Gen/NoFuel.lean` (`Gen.XshOk`), `Gen/ProgAll.lean` (`Gen.MainSig`), `Real/IndStored.lean` (`NatLit`), `Real/NanoN.lean` (`NanoC`), `Real/NanoNDen.lean` (`NanoCDen`), `Real/Scope.lean` (`ModelExists2`, `Tiny`), `Real/Tiny.lean` (`ModelExists2`) | Import's namespace never mentioned in the importing file. May still be needed transitively. | Candidates only; try removing one at a time. |
| 8 | `GenCases.lean:195,269` | `List.lookup_cons` in `simp only`; check for a deprecation warning on 4.35 (not verified). | Build and follow the suggested name. |
| 9 | `Gen/KDs.lean:29-90`, `Gen/LeanSrc.lean:44,58` | `unsafe def`, `@[implemented_by]`, `partial def`. Expected for an elaboration-time loader and a printer; see 4.2. | None, but keep them out of proof imports. |

## 3. Organization and extensibility

| # | What | Evidence | Fix | Kind |
|---|---|---|---|---|
| 1 | Two unrelated things are both called "Gen". Root `Gen*.lean` (16 files) is the GENERAL theorem; `Gen/` is the record GENERATOR. | `GenMain.lean:1` vs `Gen/README.md:1`; `Gen/Gen.lean` next to `GenR.lean`. | Move the root files to `Bridge/General/` (`GenR` → `General/Inv`, ...). | safe mechanical (many import lines) |
| 2 | Shared constants live in files named as demos, so demo files are load-bearing. | `AddOne.L1` used 101 times, `AddOne.pu/lu/hAddN`; `Tiny.natC`, `Tiny.succC` (56); `NanoTiny.mainX`, `spine_c`, `apps_c_inj` (81); `EngineAdd.opEq` (11); `NanoLDen.tab`/`thmsP` is "the prelude". | New `Real/Consts.lean` (names, levels, `natC`, `mainX`) and `Real/Prelude.lean` (`tab`, `thmsP`, `eqs`, conv lemmas); demos import them. | needs design (what is "the prelude") |
| 3 | Duplicate definitions and lemmas. | `nm`, `nm2`, `L1`: `Real/AddOne.lean:21,22,31` and `Real/NanoDen.lean:17,18,21` (and `Close/PreludeX.lean:19`). `apps`: `AddOne.lean:38`, `Engine.lean:36`. `nev`, `piV`: `AddOne.lean:35,37`, `Engine2.lean:18,19`. `ofNatC`: `AddOne.lean:48`, `NanoDen.lean:29`. `spine_apps`: `Engine2.lean:218`, `NanoTiny.lean:25`, `Typed.lean:107`. `lookup_append_none`: `Gen/Frag.lean:251`, `Gen/ProgCkFacts.lean:91`, `GenNames.lean:271`. `sc_inst`: `Gen/EmitScope.lean:89`, `Gen/InferSubst.lean:7`, `Real/TySubst.lean:12`. `xsh_le`: `Gen/InferN/Main.lean:13`, `Gen/ProgMono.lean:12`, `Gen/XshOk.lean:23`. `progOkB_mono`: `Gen/Ann.lean:612`, `Gen/ProgMono.lean:40`. `mapM_mem`: `Gen/AuxEqsOk.lean:194`, `Gen/NoFuel.lean:289`. `substB_comp`/`substB_apps`: `Gen/InferSubst.lean:35,46`, `GenCases.lean:157,15`. `renS`, `trName_renS`, `namesOk_ren`: `Gen/NamesOk.lean:49,60,67` vs `Gen/RenProg.lean:410`, `Gen/ProgCkFacts.lean:185,193`. `renX_c`, `renX_shTy`, `renN_casesOn`, `noNC_renX`: `Gen/RenProg.lean:29,32,412,420` vs `Gen/ShapeB.lean:166,169,192,200`. `shOf_shTy`, `sigTy_shTy`: `Gen/RenProg.lean:453,460`, `Gen/XshProg.lean:16,20`. `sc_bvarsE`, `sc_N_shTy`, `sc_trS`, `sc_mono`: `GenScope.lean:27,103,35,14` vs `Gen/XshOk.lean:40,57`, `GenIte.lean:105`, `Engine2.lean:174`. `shapeB`: `Gen/ShapeB.lean:19`, `Close/Gen.lean:166`. `emit_cl` x4: `Gen/Calls.lean:488`, `Gen/EmitScope.lean:202`, `Gen/NoFuel.lean:341`, `Gen/XshOk.lean:449`. | Same-name pairs in different namespaces were not compared statement by statement (estimate: most are copies). Put list/lookup lemmas in one `Util.lean`; keep one copy of each rename lemma in `Gen/RenProg.lean`. | safe mechanical, one pair at a time |
| 4 | Dead or nearly dead files. | `Typed.lean` (195) + `Check.lean` (300): the only outside use is `Check.spine_eq` (`Close/Orig.lean:99`). `EvSkeleton.lean` (188): only `Fa2`. `Gen/Prog.lean:103-124`: `Aux`, `Norm`, `liftId`, `genProg`, plus `lamFree` (`:23`), have no user; this file is counted as SPEC, so dead code is in the trusted read. | Move `spine_eq` and `Fa2` to a util file; delete the three files (about 680 lines) and the tail of `Prog.lean`. | safe mechanical |
| 5 | Growth-step demos are built as part of the proof library. | Leaves after 2.6: `Real/NanoC`, `NanoCDen`, `NanoN`, `NanoNDen`, `NanoF`*, `NanoFDen`, `NanoLet`, `NanoLetDen`, `NanoS`, `NanoSDen`, `NanoP`, `LamDemo`, `LamRegime` (about 700 lines). *`NanoF` is used by `GenCases.lean`. | Move the true leaves to `Real/Demo/` or `Testing/`, in their own lake lib. | safe mechanical after 2.6 |
| 6 | `Gen/` imports `Close/`, against the stated order Real → Gen → Close (`README.md` MAP step 4). | `Gen/ProgCkFacts.lean:8` (`Close.Gen`), `Gen/RenProg.lean:3`, `Gen/ShapeB.lean:6` (`Close.Rename`). | Move `Close/Rename.lean` (a spec file) below `Gen/`, and `ProgCkFacts` into `Close/`. | needs design (Rename is spec; path is cited in trust notes) |
| 7 | File name and namespace disagree. | `Bridge.Gen.InferN` is the namespace of `Gen/AllEqsOk`, `AuxEqsOk`, `DefEqsOk`, `IteThmsOk`, `Local`, `PreThmsOk`, `ThmOk`, `InferSubst`, and part of `Gen/Frag`. `GenNames.lean`, `GenScope.lean` are in `Bridge.GenNorm`. `Real/Conv.lean` is in `Engine`; `Real/Scope.lean` in `EngineLam`; `Real/IndStored.lean` in `Ind`; `EvSkeleton.lean` in `Skel`; `Real/NatPin.lean`, `Transfer.lean` in bare `Bridge`. | Either rename namespaces to match files or say in `Gen/README.md` that `InferN` is the "Thm.ok for all programs" namespace. | safe mechanical but wide; low priority |
| 8 | Adding one primitive touches many files, and the list of primitive names is retyped as a literal. | `"bpush"` appears in 15 bridge files. Name-list literals: `Real/VType.lean:170,459`, `Gen/XshProg.lean:192`, `Gen/XshOk.lean:408`, `Gen/ProgAll.lean:78`, `Gen/Calls.lean:298`, `Typed.lean:39,46,170`. Dispatch is a `by_cases` chain on the name: `GenMain.lean:133-141`. | Define `primNames` once next to `VType.primSig` (`Real/VType.lean:53`) and derive the membership lemmas from it. Longer term: a record per primitive (signature, head, stored equations, case lemma) and `cases_frag` by lookup. | first part safe mechanical; record design needs design |
| 9 | `bridge/lakefile.toml:33` lists about 230 roots by hand; `:19-20` lists a 60-module closure by hand. Every new file needs a lakefile edit, and a forgotten one is silently not built. | The line itself; `ModelExists2` header (1.1) shows the confusion this causes. | `globs = ["Bridge.+"]` for `BridgeReal`. | safe mechanical (check `Main/` builds the same set) |
| 10 | No `Real/README.md`, while `Gen/` and `Close/` have one. `Real/` mixes four layers: stream facts (`Stored`, `NatLit`, `IndStored`, `IndHeads`), engine (`Levels`, `Spine`, `Engine*`, `Conv`, `Scope`, `TySubst`, `TabMono`), spec (`Tr`), growth steps (`Tiny`, `AddOne`, `Nano*`). | File list. | Add a README with those four groups; optionally subfolders. | safe mechanical |
| 11 | `Engine.lean` / `Engine2.lean` / `EngineAdd.lean` / `EngineLam.lean`: numbered and suffix names say nothing. `ModelExists2` has no `ModelExists`. `GenLen` vs `GenLenN` (`len` vs `len'`). | Headers. | `Engine2` → `EngineStream` (heads from the stream + checker); `ModelExists2` → `ModelExists`. | safe mechanical |
| 12 | Large single files. | `GenIte.lean` 1211, `Gen/Calls.lean` 961, `GenCases.lean` 772, `Gen/RenProg.lean` 728, `Real/NanoLDen.lean` 673 (a "growth step" file that holds the shared arithmetic library). | Split `NanoLDen` into prelude tables and Conv arithmetic lemmas (ties in with row 2). | needs design |

## 4. Soundness and trust risks (only with evidence)

No unsound step was found. The items below are about what a trust reader could get wrong.

| # | Where | Risk | Evidence | Suggested action |
|---|---|---|---|---|
| 1 | `ModelExists2.lean:1-2` | The model-existence step of the headline is labelled "DRAFT, NOT BUILT". A reader auditing trust may discard it or conclude the headline rests on an unbuilt file. | Row 1.1; used at `GenMain.lean:195`. The proof itself is complete and short. | Fix the header; list `model_exists'` and `CvalParams` in the trust notes if not there. |
| 2 | `Gen/KDs.lean:80-98` | `#load_ds` turns a file into a kernel definition through `unsafe` code under `@[implemented_by]`. The kernel checks the resulting term, but nothing proves the term equals what con-leche's parser reads from the file. | Code at `:80-98`. Users: only `Testing/denotes_real/kdec/Rdite.lean`; not imported by `Main/`. | Keep it out of `BridgeReal`'s roots (it is one today, `bridge/lakefile.toml:33`) so no headline module can import it by accident. |
| 3 | `Gen/Prog.lean` (spec) | The spec file of `genDef` carries 25+ lines of unused definitions, and `remap` has a silent default (`(self.map ..).getD 0`, `:42`) that is only reachable when `isSelf` is true, i.e. never with `self = none`. Harmless, but it is in the file a trust reader must read. | `:23`, `:42`, `:103-124`; grep shows no users. | Trim (row 3.4). |
| 4 | `Real/Tr.lean:24-31` | `trName` treats a component `"0"` under root `_private` as numeric. The comment claims no nano identifier is under `_private`; that claim is prose in the spec file. I did not find where it is proved (not searched in `Close/`). | The comment at `:24-27`. | Cite the lemma that gives it (or state that it is an assumption) in the comment. |
| 5 | `GenMain.lean:178-192` | `general_frag` concludes "if `encL out` denotes `Y` then main denotes `Y`"; it does not by itself say `encL out` denotes. | Statement at `:186-190`. Existence is supplied later (`encL_den`-style lemmas matched in `Close/Final.lean`, `Main/Joint.lean`); not checked further. | Say so in the docstring at `:175`, so the theorem is not cited alone. |
| 6 | `Real/Nano*.lean` literals | The emitted programs `oM`, `oR`, ... are hand-pasted literals whose stated check file is gone (row 1.11). They are demos, not on the headline path (after 2.6). | Rows 1.11, 3.5. | Move to Testing or restore the check. |

## Suggested order of work

1. Header fixes of section 1 (rows 1-12): text only, no build risk.
2. Remove dead imports (2.6), then dead code (3.4), then move demo leaves (3.5).
3. One `primNames` (3.8) and one util file for duplicated list lemmas (3.3).
4. Lakefile glob (3.9), `Real/README.md` (3.10).
5. Design items: the Gen/General rename (3.1), prelude extraction (3.2), Gen → Close inversion (3.6).

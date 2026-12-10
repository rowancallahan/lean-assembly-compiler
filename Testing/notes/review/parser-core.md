# Review: parser-core (Nano/Parser except ParInv*, NumP*)

Base: `keep_round1_integ2` @ 46e2b4b7. Read-only; this file is the only change.
Scope: 49 files, about 17.3k lines: `ParSpec*`, `ParInduct`, `ParRun*` (35), `ParTreeOK`, `ParRep`, `ParSerLen`,
`MainTyP`, `DBPar`, `SelfOKP`, `Par1`, `NumC`, `NumSpec`, `NumSound`, and `Nano/Parser/README.md`.

**Method and limits.** Static only: no Lean toolchain or `.lake` in this container, so nothing was built. Section 2 is
what grep and a small script can see; rows marked *estimate* need a build to confirm. Read in full: all file headers, the
README, `ParSpec` outline and examples, `ParInduct` structure, the option/macro sites. Proof bodies were scanned by
script, not read. Not covered: line-by-line reading of `Par1.lean` / `NumC.lean` (code), `NumSpec` rules against Lean's
elaborator, proof bodies of `ParRunLoop` / `ParRunExprMain` / `ParRunSelf` / `ParSpecTail`.

Clean results: no `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `opaque`, `TODO`/`FIXME` in
the 49 files. Every `vNNN` function cited in a comment exists in `Par1.lean`. A script found no declaration in the area
whose name occurs only once in the repo, apart from the three in row 3.6.

## 1. Things that are wrong or do not make sense

| # | Where | What | Fix |
|--:|---|---|---|
| 1.1 | `ParRunArgs.lean:1-5` | Header describes `AtomSpec`, `atomSeg_spec`, `ParenH`, `args_spec`. None exists anywhere in the repo. The file (28 lines) holds only `StarN.nil_inv`, `pArgs_nil`, `pArgs_cons`, `ArgsMatch`. | Rewrite the header to the four real names, or merge the file (row 3.3). |
| 1.2 | `ParRunCallSpec.lean:2` | Header's main lemma `tyMatch_of` does not exist. The file's real results are `toNdL_dropInp`, `InpPair.get`, `def_inpPair` (:171) and the `ArgsMatch` builder (:45). | Name the real lemmas. |
| 1.3 | `ParRunCInv.lean:4` vs `:26,:33` | Header names a third invariant `StashOK`. No such definition: the code has `StashB` and an inline disjunction `st.stash.isSome ∨ StashB fs`. | Rename in the header, or define `StashOK` and use it at :33. |
| 1.4 | `README.md:41` | Lists `ParRunShape/Small/CInv/Bnd/Names/Obl/Arena/TreeOK.lean`, which reads as `ParRunTreeOK.lean`. The file is `ParTreeOK.lean` (namespace `ParRun`). | Rename the file to `ParRunTreeOK.lean` (it is Layer 2 and in namespace `ParRun`), or fix the list. |
| 1.5 | `README.md:16` | "total 103 files, 32,843 lines". Actual: 104 files, 32,683 lines. `ParInduct.lean` was added after the count. | Regenerate the table. |
| 1.6 | `README.md:34-49` | The "Files" list omits `ParInduct`, `NumC`, `NumSpec`, `NumSound`, `SelfOKP`, `ParTreeOK` (as itself). `ParInduct` is the file a new grammar clause must touch and is missing from the map at `:3-9` too. | Add them. |
| 1.7 | `README.md:22` | "Par1 (`Nano/V2Self/C`, the parser)". Path no longer exists; the file is `Nano/Parser/Par1.lean`. Lines 18-33 also use `Proof/Main`, `Proof/Bridge`, `Proof/Own/OwnWF` (the title admits older names, but this is the first thing a reader meets). | Replace the old paths. |
| 1.8 | `README.md:4-5` | "Operator codes, tags and precedences come from `Nano/Base/OpTab.lean` (`ParSpec.opInfo` …)". `ParSpec.opInfo` (`ParSpec.lean:102-104`) is a hand-written literal table; `ParSpec` imports only `Lex2Spec`. The two tables are linked by `MainTyP.opInfo_tab` (:271), not by construction. | Say "duplicated in, and checked against". See 3.5 and 4.2. |
| 1.9 | `ParSpec.lean:3`, `ParRun.lean:1`, `NumSpec.lean:1,2,14`, `Par1.lean:1`, `ParSpec.lean:505` | Cite `Testing/notes/NANO_V2_IR.md`, `NANO_V2_PARINV_DESIGN.md`, `EXPR.md`, `SYNTAX_EXP.md`, `NANO_V2_ASTRA12.md`. All five now live in `Testing/notes/archive/`. | Add `archive/` to the paths. `ParSpec` and `NumSpec` are trusted statement files, so their pointers matter most. |
| 1.10 | `NumSpec.lean:3-6` | The justification of the trusted numeral rule cites "Lean 4.34.1" with source line numbers (`Init/Prelude.lean:1280`, `Init/Notation.lean:302-309, 390, 394`, `289-290`). Toolchain is `4.35.0-rc3` (`lean-toolchain`). Line numbers were not re-checked for 4.35. | Re-check and restate against 4.35, or cite declaration names instead of lines. |
| 1.11 | `ParSpecTail.lean:3` | Cites `tl_up` ("before G5 they were identical"). `tl_up` does not exist; only `tl_up_ex` (:442). History inside a header. | Drop the historical clause. |
| 1.12 | `ParInduct.lean:13` | "Users: OwnWF, SelfOKP, MainTyP, DBPar, ParSerLen". Missing the sixth user `bridge/Bridge/Gen/NoContZ.lean` (the only user of `p_induct` itself, per INDUCT.md §1 and §5). | Add it. |
| 1.13 | 35 of 49 files (e.g. `DBPar.lean:1` "Opus box E", `ParRunArgs.lean:1` "box G", `ParRunArena.lean:1` "parser lead", `SelfOKP.lean:1` "G5, B5", `ParSerLen.lean:1` "box D, item hXl", `Par1.lean:1` "Astra round 12") | Headers identify work by who or which work package did it. "box X" is explained only in `Testing/notes/archive/NANO_V2_PARINV_DESIGN.md`. A new reader cannot decode these. | Replace by what the file is for, or add a five-line legend to the README. |
| 1.14 | `README.md:90-91` | "Still open: Nat defaulting of literal-only operands (B)". `NumSpec.lean:8-13` describes exactly that rule as implemented and trusted. Looks stale; not verified against SYNTAX_EXP.md. | Owner to confirm and update. |
| 1.15 | `README.md:79-80` | "No dead declarations remain". Row 2.3 and 3.6 show at least two unused hypotheses and one generated-family base name with no direct user; small, but the claim is absolute. | Soften, or fix the rows. |

## 2. Build warnings and hints visible statically

| # | Where | What | Fix |
|--:|---|---|---|
| 2.1 | `ParRunArena:6`, `ParRunBnd:6`, `ParRunCInv:6`, `ParRunCallSpec:6`, `ParRunFlat:5`, `ParRunLoop:6`, `ParRunSelf:3`, `ParRunWFInv:6`, `ParRunWFPres:4`, `ParRunWFStep:4` | File-wide `set_option backward.isDefEq.respectTransparency false`. 10 of the 11 files in the whole repo that use it are here. It is a `backward.*` compatibility switch: it can be removed by a later toolchain, and file scope hides which proofs need it. No comment says why. | Remove per file and rebuild; where a proof breaks, scope it with `set_option … in` on that theorem and add a one-line reason. Needs a build (est. 1-2 h). |
| 2.2 | `ParRunSmall.lean:121` | `set_option maxHeartbeats 1000000 in` on `small_step_G` (5× default), already split 4 ways by `enum_lemmas G over [0,1,2,3]` (:120). The only heartbeat override in the area. | Acceptable; add a comment with the measured need, or split `Frame.grp` (:53) into more groups and drop it. |
| 2.3 | `ParRunWFPres.lean:150` (`he`), `ParTreeOK.lean:161` (`hk`) | *Estimate, by script:* hypothesis never used in the proof body. `wf_gen`'s `he : effF … = some g1` and `call_arena`'s `hk : k ≤ st.vals.length` (the caller at `ParTreeOK.lean:181` discharges it with `by omega`). Expect `unused variable` linter warnings. | Delete the binders and the arguments at the call sites (`ParRunWFPres.lean:181-184`, `ParTreeOK.lean:181`). |
| 2.4 | `ParInduct.lean:47` and `:191` | `set_option linter.unusedVariables false` then `… true` 144 lines later. Works, but turning it back to `true` assumes the outer value; anything inserted between is silently unlinted. | `section Obligations … end` around `:47-:190` with the option inside the section. Safe mechanical. |
| 2.5 | `SelfOKP.lean:305` | `#print axioms refParse_selfOK` prints on every build. Axioms are already pinned by `Testing/scripts/review_axioms.txt`. | Delete the line (or move it to the gate script). |
| 2.6 | `ParSpec.lean:494-592` | About 45 `#guard` lines plus helper defs (`lexAcc`, `lexAll`, `parseStr`, `ex1…ex5`, `mainTail`) run at every build of the trusted spec file and of all its dependents' rebuilds. | Move to `Nano/Tests/ParSpecExamples.lean`. See 3.4. |
| 2.7 | `ParRunExprInv:6`, `ParRunSmall:62`, `ParRunWFFr:13`, `ParRunWFInv:14`, `ParRunWFStep:28` | `set_option hygiene false in` macros that capture a hypothesis named `h`. Not a warning, but a proof breaks silently if a statement renames `h`. | Take the hypothesis as a macro argument (`step_norm h`). See 3.2. |
| 2.8 | `ParRunBnd.lean` imports `ParRunCInv`, `ParRunArena`, `ParRunWFPres`; `ParRunLoop.lean` imports `ParRunHdr`, `ParRunSelf`, `ParRunDefs` | Redundant by transitivity: `ParRunArena` already imports `ParRunWFPres`; `ParRunHdr` already imports `ParRunDefs`. No warning, just noise. | Drop `ParRunWFPres` and `ParRunDefs` from those lines. |

No deprecated-API hits for the names I grepped (`List.get?`, `Option.bind_eq_some`/`map_eq_some` without `_iff`,
`simp_arith`, `List.join`, `List.bind`, `.enum`). This is a short list, not a full deprecation check.

## 3. Organization and extensibility

| # | Where | What | Kind |
|--:|---|---|---|
| 3.1 | `ParRunWF.lean:107` `Frame.isTy` and `ParRunObl.lean:15` `isTyF` | Two identical definitions (same four constructors `tyAtom tyCross tyPair rparen`). | Safe mechanical: delete `isTyF`, use `Frame.isTy`. |
| 3.2 | `ParRunWFFr.lean:13` `step_norm`, `ParRunWFInv.lean:14` `si_auto`, `ParRunWFStep.lean:28` `ghost_auto` (and `ParRunExprInv.lean:6` `inv_auto`, `ParRunSmall.lean:62` `small_frame`) | The first three start with the same `simp only [stepF] at h <;> repeat' split … simp only [<same 13 lemmas>] … repeat obtain … subst_vars`. | Safe mechanical: one `step_norm` in `ParRunStar.lean`; the others become `step_norm <;> …`. |
| 3.3 | `ParRunArgs` (28 lines), `ParRunPrim` (33), `ParRunRow` (38), `ParRunWFFr` (44), `ParRunBody` (60), `ParRep` (21) | Six files under 60 lines in a 35-file family. `ROADMAP.md:625` already asks to merge the `ParRunWF*` family (5 files, 567 lines). | Safe mechanical: `ParRunArgs` → `ParRunCallSpec`; `ParRunRow` → `ParRunHdr` (its only importer); `ParRunWFFr`+`WFInv`+`WFStep` → one `ParRunWFFrame` (210 lines; README:57-58 says the split was for elaboration limits, so time the merged file). |
| 3.4 | `ParSpec.lean` (594 lines) | The trusted grammar is lines 24-492; lines 494-592 are tests. An auditor reads 100 lines that are not statement. | Safe mechanical: move to `Nano/Tests/` (2.6). |
| 3.5 | New binary operator | Touches `OpTab.row`, `ParSpec.okTag` (:30), `ParSpec.opInfo` (:102), the header list (:5-6, :13), `Par1`, and is caught by `MainTyP.opInfo_tab`. `opInfo_tab` sits in `MainTyP` (typing), not next to either table. | Needs design: define `opInfo` from `OpTab` (then `ParSpec` imports `Base/OpTab`, which changes the trusted import set), or keep the copy and move `opInfo_rng`/`opInfo_tab` to a small `ParSpecOp.lean`. |
| 3.6 | New task frame (`ParRun.lean:55`, about 60 constructors) | Per-frame tables in 9 files: `Frame.code`, `stepF` (`ParRun:104,248`), `Frame.grp` (`ParRunSmall:53`), `isD` (`ParRunShape:8`), `final`/`effF`/`isTy` (`ParRunWF:51,56,107`), `keepsCtx`/`keepsBs` (`ParRunWFFr:26,31`), `modeOK`/`isFl`/`isLPS` (`ParRunCInv:9-19`), `isOutF` (`ParRunDef:10`), `prOK`/`inA` (`ParRunBnd:14,82`), `isTyF` (`ParRunObl:15`); `cases f` proofs in 15 files. Most tables end in `| _ => default`, so a new frame is silently given the default (e.g. `grp = 3`, `isD = false`) with no build error. | Needs design: collect the Boolean classifiers into one `structure FrameInfo` and one `Frame.info` table in `ParRun.lean` without a wildcard arm, so a new constructor fails to build in one place. *Estimate:* 1 day; statements unchanged if the old names become projections. |
| 3.7 | New grammar clause | `ParSpec` + `ParInduct` + 6 property files (INDUCT.md §3), plus the fuel inductions not ported: `ParSpecLen.lenTy` (:38), `ParSpecTail` `tl_same` (:22), `tl_down`, `nobot`, `tl_up_ex` (:442), which re-trace the 8 functions again (two of them are 157 lines each). Then Layer 2: `stepF` and the matching `ParRun*` family file. | Needs design: `lenTy` and `nobot` are one-parse properties and should fit `p_induct` as stated; `tl_same`/`tl_down` relate two parses and need a two-parse variant. INDUCT.md already records this as open. |
| 3.8 | Namespaces | Proof files declare into other files' namespaces: `ParInduct`, `ParSpecLen`, `ParSpecTail`, `SelfOKP` → `ParSpec` (the trusted spec's namespace); `DBPar` → `Templates`; `MainTyP` → `NanoMain`; `ParRep` → `ParInv`; `NumSound` → `NumP`. `Nano/README.md:33` notes namespaces are older than the layout. | Needs design for the `ParSpec` case (see 4.1); the rest is safe mechanical but touches many use sites. |
| 3.9 | Layering | `MainTyP.lean` (Parser) imports `Nano.SelfHost.Bridge.MainTy`; `SelfOKP.lean` (Parser) imports `Nano.Ownership.OwnWF`, which imports `MainTyP`. So Parser → SelfHost and Parser → Ownership → Parser at folder level, against the pipeline order in `README.md`. | Needs design: `MainTyP`, `SelfOKP`, `DBPar` are "facts other stages take" and could live in a `Nano/Parser/Facts/` subfolder, or with their consumer. |
| 3.10 | `ParRep.lean` | 21 lines, one definition, namespace `ParInv`, imports `ParInv.lean`, only importer `ParInvRep.lean`. Header says "definitions", but it sits downstream of the Layer-3 entry file. | Safe mechanical: fold into `ParInvRep.lean`. |
| 3.11 | File names | `ParRunPrim` (prim tables vs `primSig`) vs `ParRunPrimS` (the primary, task 3) differ by one letter and mean different things; `ParRunDef` vs `ParRunDefs`; `ParRunExpr` / `ExprInv` / `ExprMain`. | Safe mechanical: `ParRunPrimS` → `ParRunPrimary`, `ParRunPrim` → `ParRunPrimTab`. |
| 3.12 | `ParInduct` users | Clause hypotheses are positional (`intro cx tl x r … _ _ _ nw nb`, INDUCT.md §5). The names declared at `ParInduct.lean:50-190` are documentation only. | Needs design: none cheap; noted so the cost is known. |

Row 3.6 note on dead names: `MainTyP.opInfo_tab` (:271) and `ParRunSmall.small_step_G` (:122) have no textual user;
both are intended (a check theorem, and the base of an `enum_lemmas` family used as `small_step_0…3` at :135-138).

## 4. Soundness and trust risks

No unsoundness found. These are audit-surface points, each with evidence.

| # | Where | What | Suggested action |
|--:|---|---|---|
| 4.1 | `ParInduct.lean`, `ParSpecLen.lean`, `ParSpecTail.lean`, `SelfOKP.lean` (all `namespace ParSpec`) | `ParSpec` is a statement word of the headline (`README.md` of the folder, :4). Four proof files add definitions (`ExprCl`, `LenTy`, motives, …) to the same namespace. A reader who audits "everything named `ParSpec.*`" gets proof-side definitions mixed in, and a proof file could shadow-extend the trusted namespace without touching `ParSpec.lean`. | Move proof-side declarations to `ParSpecLemmas` / `ParInduct` namespaces with `open ParSpec`. |
| 4.2 | `ParSpec.lean:102-104` vs `Nano/Base/OpTab.lean:50-77`; `MainTyP.lean:267-272` | The trusted operator table is a second copy. The two link lemmas say: every `opInfo` result has an in-range code (`opInfo_rng`), and every table row's tag maps to its code and precedence (`opInfo_tab`). They do not say that every tag `opInfo` accepts is a table tag (an extra arm mapping a new tag to an existing code would pass both). `opInfo` itself is the trusted definition, so this is a review point, not a proof gap. I compared the 10 rows by eye: they agree. | Add the converse (`opInfo t = some (op, p) → t = (row op).tag ∧ p = (row op).prec`), 3 lines with `split`/`decide`. |
| 4.3 | `NumSpec.lean:1-6` | `numOkP` is trusted (a conjunct of `pOf`). Its argument for agreeing with Lean rests on cited Lean sources of version 4.34.1; the project is on 4.35.0-rc3 (row 1.10). | Re-check the cited elaborator facts on the current toolchain. |
| 4.4 | `ParSpec.lean:461-467` | `refParse` uses fuel `8 * toks.length + 8`; the header says "a bound that is never reached". For accepted inputs this is covered: `ParRunProg.accepts_sound` (:118) gives `Accepts → refParse = some p`. There is no statement in this area that the fuel suffices for inputs Par1 rejects, so "never reached" is only proved on the accepting side. Affects completeness wording only. | Reword the header: "sufficient whenever Par1 accepts (`accepts_sound`)". |
| 4.5 | `ParRunSmall.lean:1-5`, `ParRun.lean:7-9` | The width-cap argument (no 64-bit wrap) depends on `Small` being preserved for every frame; `Frame.grp` (:53) has a `| _ => 3` default, so a new frame joins group 3 and must be proved there. This is safe (the proof would fail), noted only because of 3.6. | None beyond 3.6. |

## Top five by value / cost

1. Fix the three headers that name lemmas that do not exist (1.1, 1.2, 1.3) and the README counts and paths (1.4-1.7). Text only.
2. Remove `isTyF` (3.1), the two unused hypotheses (2.3), `#print axioms` (2.5). Mechanical, a few lines each.
3. Scope the ten file-wide `backward.isDefEq.respectTransparency false` (2.1). Needs a build.
4. Move the `#guard` block out of `ParSpec.lean` and proof-side declarations out of `namespace ParSpec` (2.6, 3.4, 4.1).
5. One frame-classifier table without wildcard arms (3.6): the largest extensibility gain in Layer 2.

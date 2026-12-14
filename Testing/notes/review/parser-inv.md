# Review: parser invariant proofs (`Nano/Parser/ParI*`, `Nano/Parser/NumP*`)

Scope: 49 `ParI*` files (ParInduct + 48 `ParInv*`, 11,366 lines) and 7 `NumP*` files (7,027 lines), branch
`keep_round1_integ2` @ 46e2b4b7. Read-only, static review (grep, scripts, reading headers and selected proofs).

**Not covered / limits**
- Nothing was built: the container has no `.lake`, no `lean`/`lake` and no Sail model. Real linter output (unused
  variables, deprecations) was NOT obtained. Table 2 lists only what is visible in the text.
- Headers of all 56 files were read; proof bodies were only sampled (ParInvRun, ParInvState, ParInvCont, ParInvOps,
  ParInvDefs, ParInvArm, ParInduct, NumPDef). No proof was checked for logical content beyond its statement.
- "Dead declaration" and "unused import" results come from a token-count script over all tracked `.lean` files (estimate).

Paths below are relative to `Nano/Parser/` unless they start with another folder.

## 1. Things that do not make sense or are wrong (ranked)

| # | Evidence | Problem | Fix |
|---|---|---|---|
| 1 | `ParInv.lean:4-7` | Header describes `Completes` and `completes_step` as the framework and says "the remaining work is one lemma per task code". Neither name exists anywhere in `ParI*`, `ParRun*` or `Nano/Main` (grep: only these header lines). The proof is finished and goes through `RepAPI` (`ParInvTop.lean:14`). | Rewrite header: what the file defines now (layout, `v99` loading, `TokensAt`, `ParserSound`, `step`). |
| 2 | `README.md:7,9` of this folder vs `ParInvRun.lean:285` | README says "entry `ParInv.lean` `parserSound`". The theorem is in `ParInvRun.lean` (namespace `ParInv`); `ParInv.lean:114` only has the statement `ParserSound`. | Say "`ParInvRun.lean`, `ParInv.parserSound`". |
| 3 | `ParInvAtom.lean:2-3` vs `ParInvAtom.lean:52` | Header: "The handler itself waits for `rep_v5` without the bounds". `h_argAtom` is proved in the same file. | Delete the sentence, list `h_argAtom`. |
| 4 | `ParInduct.lean:15` | "Users: OwnWF, SelfOKP, MainTyP, DBPar, ParSerLen". Actual users of `p_induct`/`p_fuel`/`ExprCl` (grep): `MainTyP`, `DBPar`, `ParSerLen`, `bridge/Bridge/Gen/NoContZ.lean`. `OwnWF` and `SelfOKP` do not mention it. | Correct the list. |
| 5 | `ParInvRep.lean:2` | Points to `Testing/notes/NANO_V2_PARINV_DESIGN.md`; the file is at `Testing/notes/archive/NANO_V2_PARINV_DESIGN.md`. | Fix path. |
| 6 | Headers understate the contents: `ParInvArm.lean:1-2` (only task 79; file also has `h_zeroDone` :249, `h_armBind` :491), `ParInvAssign.lean:1` ("pieces for task 68"; `h_assign` :417 is the full handler), `ParInvBuild.lean:5` (only `h_mkBin`; also `h_binLoop` :296), `ParInvClose.lean:1` (only task 83; also `h_flatL` :146, `h_flat` :195), `ParInvNum.lean:1` (numeral reader; also handler `h_shiftNum` :101), `ParInvSelf.lean:1` (task 46; also `h_mkCont` :171), `ParInvTy.lean:1` (task 62; also `h_tyAtom` :98), `ParInvExpr.lean:1-3` (no handler named; has `h_expr`, `h_rparen`, `h_ifElse`). | A reader cannot find a handler from the headers. | One line per file: "handlers: name (task n, vNNN)". Better: one generated table (see 3.2). |
| 7 | 64 comment hits: "box C" 23, "box G" 14, "box B" 6, "box D" 3, "parser lead" 18, "Astra 11" (`ParInv.lean:1`), "taken over from the parser lead" (`ParInvArm.lean:1`), "Box C owns this file" (`ParInvRep.lean:2`) | Names of past work assignments. They say who wrote a lemma, not what layer it belongs to; "box B" really means "ParRun / Layer 2", "box C" means "Rep / Layer 3 core". | Replace by layer/file names (box B → `ParRun`, box C → `ParInvState`), drop the rest. |
| 8 | `ParInvOps.lean:350-351` | Comment "Lean 4.34.1: rw then exact; Lean 4.29: simpa", with a `first \| … \| simpa` that keeps both. Toolchain is 4.35.0-rc3 (`lean-toolchain`). One branch is dead. | Keep the branch that fires, delete comment. 30 `first \|` in the area; others not checked for the same pattern. |
| 9 | `ParInvTop.lean:2` vs `ParInvState.lean:142` | Top glue documents `Rep h fs st` (type `Buf → List Frame → St → Prop`, `ParInvTop.lean:14`); the real invariant is `Rep h ts st fs`. `ParInvRun.lean:211` adapts with `RepR`. Two argument orders for the same idea. | Rename the `RepAPI` parameter (e.g. `R`) or align the order. |
| 10 | `NumPBase.lean:2` … `NumPWalk.lean:2`, 35 `[NumPnn]` markers | Section markers name files that no longer exist (NumP0…NumP27). `NumPWalk.lean:857` holds `[NumP25]` after `[NumP19]`, `NumPClass` holds 20–24: numbers no longer follow file order. | Replace markers by plain section titles (`/-! ## … -/`). |
| 11 | `NumPDef.lean:157` and `ParInvState.lean:142` | Two unrelated relations both called `Rep` (namespaces `NumP`, `ParInv`). Not a clash, but confusing in search. | Rename the NumP one (`MarksRep`). |
| 12 | `ParInvValRep.lean:28,38`; `ParInvDefs.lean:564`, `ParInvFinish.lean:18` | `IsInpW` is a closed Prop proved unconditionally (`isInpW`), yet `h_defs` and `h_defEnd_core` take it as hypothesis `hW` and every caller passes `isInpW` (`ParInvRun.lean:259,270`, `ParInvFinish.lean:90`). Looks like an obligation that was open once. | Use `isInpW` inside, drop `hW`. |

No `TODO`, `FIXME`, `XXX`, `sorry`, `admit` in the area (grep).

## 2. Build warnings / hints visible statically

| # | Evidence | What | Concrete fix |
|---|---|---|---|
| 1 | `ParInvRun.lean:41` | `set_option backward.isDefEq.respectTransparency false` for the WHOLE file (247 lines of glue incl. `api_of_rep`), no comment saying which step needs it. It is a backward-compatibility switch. | Find the failing step(s), scope with `set_option … in` on those theorems, add one line of reason. Needs a build. |
| 2 | `ParInvDefs.lean:560` | `set_option maxHeartbeats 400000 in` on `h_defs` (219 lines, `:564`). Scoped, 2x default. | Acceptable. Lower-risk fix: split the ACCEPT half and the OPEN half (statement is already a conjunction, `:567`) into two lemmas. |
| 3 | `ParInduct.lean:47,191` | `linter.unusedVariables false … true` around the 8 clause structures; reason given at `:46` (named hypotheses as documentation). The re-enable sets `true` rather than restoring the previous value. | Wrap in `section … end` with `set_option … false` inside, so the option is restored, not forced. Safe. |
| 4 | `NumPDef.lean:441-453, 696-711, 1013` | 12 near-identical lines `simp (config := {decide := true}) only [hdr, List.getD_cons_zero, …]`, one per tag. `(config := …)` is the old syntax. | One local macro or a `first`-combinator over tags; write `simp +decide only […]`. |
| 5 | script, estimate | Declarations whose name occurs only at its definition in all tracked `.lean`: `LI.lbs` (`NumPLw.lean:107`), `MI.castS` (`NumPWalk.lean:125`). 2 of 987. | Delete after a build confirms. |
| 6 | imports | Redundant (already transitive) imports: `ParInvFinish.lean:7` (`ParInvValRep`, via `ParInvDefs`), `ParInvValRep.lean:5-7` partly, `NumPClass.lean:3` (`NumPBase`, via `NumPCol`), `NumPMain.lean:3`, `ParInvRun.lean:7-40` (34 imports, most transitive). Harmless for Lean, noisy for readers. | In `ParInvRun` keep the direct ones. "Unused" in the strict sense could not be confirmed without a build. |
| 7 | whole area | No `#eval`, `#print`, `#check`, `#guard`, `native_decide`, `axiom`, `unsafe`, `partial`, `implemented_by` (grep). | Nothing to do. |
| 8 | 22 lines > 200 chars, longest 438 (`ParInvAssign.lean:206`) | Style only. | Wrap when touching. |

Unused-variable / unused-hypothesis warnings: not determined (no build). A text heuristic found no reliable candidate.

## 3. Organization / extensibility

| # | Evidence | Finding | Kind |
|---|---|---|---|
| 1 | 133 deep projections `.2.2.2.2…` in 26 `ParInv*` files, e.g. `ParInvRun.lean:124,131,251` (`r.1.2.2.2.2.2.2.2.2.2.2.2.2.2`), `ParInvArm.lean` 14 lines, `ParInvHdr.lean` 12; also ~30 `obtain ⟨…10+ fields…⟩` | `Rep` is a 14-way `∧` chain (`ParInvState.lean:142-156`). Adding, removing or reordering one conjunct (= one new `St` field or heap cell) breaks every positional access. This is the main cost of extending the parser state. | needs design, mechanical to carry out: make `Rep` a `structure` with named fields (`toks`, `binds`, `defs`, `arena`, `out`, `tasks`, …). Same for the nested `DefsRep` (`rD.2.2.2.2.1.1.1.2.2.2.2.2.2.1`, `ParInvRun.lean:130`). |
| 2 | 45 `Frame` constructors (`ParRun.lean`), `FrameArgs` (`ParInvState.lean:23`), 47 `h_*` handlers in 29 files, 52 case arms in `api_of_rep` (`ParInvRun.lean:247`) | A new task touches: `Par1` (code `vNNN`), `ParRun.Frame` + `stepF`, `FrameArgs`, the frame rules in `ParInvStep` (+ the `ShP` copies), one handler file, one arm in `api_of_rep`, plus Layer-2 invariants. The task number ↔ `vNNN` ↔ `Frame` ↔ handler mapping exists only in scattered headers. | safe mechanical: one table (README or `ParInvRun` header) "task / v-function / Frame / handler lemma / file". The count itself needs design to reduce. |
| 3 | `ParInvShP.lean:3` ("restates the component frame rules … (same proofs)"), `RNRep.frame`/`KidsR.frame` (`ParInvRep.lean:93,103`) vs `RNRep.frameP`/`KidsR.frameP` (`ParInvShP.lean:18,28`); `frameArgs_frame`, `_frameN`, `_frameP`, `_frame_nf` (`ParInvStep.lean:113,129`, `ParInvShP.lean:57`, `ParInvBuild.lean:66`); `row_frame'` (`ParInvAssign.lean:221`) vs `row_frameP` (`ParInvShP.lean:97`) | Frame rules exist in up to 4 variants. If `ShTabAgree` implies `ShPres` (expected from `ParInvShP.lean:2-3`, not checked), the `frame` versions can be corollaries of the `frameP` versions. | needs design (small): prove `ShPres` versions once, derive the others; then move all frame rules into one file. |
| 4 | literals in `ParInv*`: `184384` 98x/16 files, `147520` 87x/13, `4096` 150x/26, `8192` 87x/15, `12352` 36x/10, `155712` 25x/9, `180288` 24x/8 | Layout numbers are written out although `Par1.lean:16-31` names them (`d3 = 12352`, `d7 = 147520`, `d9 = 180288`, `d11 = 185408`); derived ones (`184384`, `155712`) have no name at all. Any layout change means hundreds of edits. | needs design: named derived constants + a simp set that unfolds them, used in statements. Mechanical after that. |
| 5 | `ROADMAP.md:625` (owner): merge `ParInvExpr`/`ParInvExpr2`, `ParInvVal`/`ParInvValRep`. Both pairs still exist (135+126 lines, 157+497 lines). Small files: `ParInvBind` 37, `ParInvAppend` 40, `ParInvIntern` 59, `ParInvFin` 67, `ParInvLook` 74, `ParInvCall` 76, `ParInvApi` 77, `ParInvPrim` 77, `ParInvIte` 89. | 48 files, split by who wrote them, not by topic. Suggested groups (estimate): core (`ParInv`, `Rep`, `Ops`, `State`, `Step`, `ShP`, `Hash`, `Intern`), top (`Fin`, `Top`, `Api`, `Init`, `Run`), expression handlers, let handlers, call/arg handlers, def/header handlers. `ParInvExpr2` cannot simply be appended to `ParInvExpr`: it imports `ParInvBuild`, which imports `ParInvCall` → `ParInvExpr`. | Val/ValRep and the let family (`Let`, `LetEnd`, `LetSemi`, `LetPair`): safe mechanical (moves only), check import order. Expr/Expr2: needs a reorder first. |
| 6 | handler-file names vs content: `ParInvClose` (also flatten), `ParInvArm` (loop arms + zeroDone + armBind + generic `rep_arm`, `rep_sslot`, `rep_binds_clear`, `rep_flag`), `ParInvNum` (reader + handler); generic lemmas inside handler files: `ShOpt.same` (`ParInvArm.lean:10`), `ShapeCode.bound`/`.ls_code` (`ParInvAssign.lean:387,390`), `ShapeCode.nt_code` (`ParInvAtom.lean:16`), `ShapeCode.det` (`ParInvPrim`), `getElem_app3_*` (`ParInvCont.lean:21-43`, pure list facts) | Shape-code facts are spread over 4 handler files; generic `rep_*` update lemmas sit next to one handler. | safe mechanical: move `ShapeCode.*`/`ShOpt.*` to `ParInvRep`, `rep_*` field updates to `ParInvStep`, list facts to `BufL`. |
| 7 | handler names: mostly `h_<frame>`, but `h_defs` (task 60), `h_defClose`, `h_defEnd` + `h_defEnd_core`, `prim_nonid`, `v133_full`; cell-level lemmas `vNNN_eq`/`_eff`/`_cap`/`_full`/`_scan`/`_dead`/`_ok` | Suffix meanings are not written down anywhere. | safe mechanical: 6-line legend in the folder README. |
| 8 | `NumPBase.lean:5-6` imports `Nano.Ownership.OwnPBase` and `Nano.Run.NdProgW` (→ `Nano.Codegen.GenTop`); uses `OwnP` arithmetic and `Templates.NB/NBL` (defined in `Run/NdCG.lean:225,236`, used ~100x in `NumP*`). `ParInv.lean:9`, `ParInvIntern.lean:6` import `Nano.Codegen.BufL`. | The parser folder's proofs depend on Ownership, Run and Codegen. `NumPBase` pulls the whole Gen top for two predicates. `BufL` is a general buffer library living under Codegen. | needs design: move `BufL` and the `uw` arithmetic of `OwnPBase` to `Nano/Base`; import `NdCG` (or wherever `NB` lives minimally) instead of `NdProgW` if the build allows. |
| 9 | longest proofs: `arena_cont` 297 lines (`ParInvCont.lean:86`), `h_defs` 219, `lw_node_succ` 212 (`NumPLw.lean:511`), `arena_v5gI` 203 (`ParInvOps.lean:260`), `h_stateTy` 193 (`ParInvHdr.lean:413`); `NumPLw.lean` is 1,938 lines | Hard to repair after a toolchain bump. | needs design (split along the existing `have` blocks). Low priority. |
| 10 | `NumP*` vs `ParInv*` | Two different proof styles for the same kind of machine (NumP: per-loop `U…_ok` lemmas; ParInv: `Rep` + handlers + `RepAPI`). `NumP*` files are named after the old part numbers' topics and are consistent among themselves. | Only note it in the README; unifying is not worth it. |

## 4. Soundness / trust (only with evidence)

| # | Evidence | Finding |
|---|---|---|
| 1 | grep over all 56 files | No `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by`, `extern`. `decide := true` appears only inside `simp only` in `NumPDef` (kernel-checked). No risk found in the text. Axiom use of the final theorems was not re-checked (no build); the repo's own gate (`Testing/scripts/review_axioms.txt`) covers that. |
| 2 | `ParInv.lean:114-115`, `ParInvState.lean:4-5`, `ParInvRun.lean:285` | `ParserSound ts := y16 ts ≠ [] → ∃ p, ParsesProgram ts p ∧ y16 ts = serialize p`. Soundness direction only (accepted ⇒ in the grammar). Nothing here says the parser accepts every grammatical program; a parser that rejects everything satisfies it. The headers say so; anyone citing "parser proved correct" should carry this. Premises: `TokWF ts`, `ts.length < 2^24`. |
| 3 | `ParInvRun.lean:41` | `backward.isDefEq.respectTransparency false` does not affect soundness (the kernel re-checks), but the file's proofs depend on old elaborator behaviour and may break on the next toolchain. Maintenance risk, not a trust risk. |
| 4 | `ParInv.lean:4-7` (table 1 #1) | A reader of the header would believe the proof is organised around `Completes` and still has open work. It does not; the risk is only a wrong mental picture during review. |

## Suggested order (cheap first)

1. Header fixes: table 1 #1-#6, #8, #10 (comments only, one commit).
2. Handler table (3.2) and suffix legend (3.7) in `Nano/Parser/README.md`.
3. Drop `hW : IsInpW` (1.12), delete the 2 unused lemmas (2.5), scope the option in `ParInvRun` (2.1). Needs a build.
4. Moves only: 3.5 (Val/ValRep, let family), 3.6.
5. `Rep` as a structure (3.1), then named layout constants (3.4). These two decide how costly the next parser feature is.

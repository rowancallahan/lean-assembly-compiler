# Review: Nano/Codegen and Nano/Expr (area `codegen-expr`)

Read-only review of branch keep_round1_integ2 @ 46e2b4b7. Nothing was built or run: every row is from reading the
files and grep. "Estimate" marks a number or consequence I did not measure.

Method: all 12 Codegen and 29 Expr files skimmed (headers, imports, options); read closely: `Nano/Base/OpTab.lean`,
`Nano/Base/CmpTab.lean`, `Testing/notes/TABLES.md`, `ExprSpec` (binX, iteX, emit), `EmitInduct`, `Eval`, `EvDet`,
`DecSpec`, `Chk`, `Gen` (g31, g57, range checks), `GenRef` (ifHdM), `Fixup`, the short Expr modules, Codegen README.

Not covered: the proof bodies of `GenRef` (3353 lines), `GenWidth`, `GenTop`, `Correct`, `EvDet`; the nano programs
`Emit.lean` / `Dec.lean` beyond their operator handling; `GenArm` / `JArm` bodies; unused variables and hypotheses
(needs a build log); the generated files `CData`, `LeanC`, `EmitStr`, `DecStr`.

## Table consistency (OpTab / CmpTab), summary

* `Gen.g31`'s funct table (Gen.lean:137-141) agrees with `OpTab.row.rv` on all 10 codes (checked by hand, row by row).
  Its `else` arm is xor; `OpTab.bad.rv` is (0, 0) = add. They differ only for codes outside 1..10, which Gen's range
  check `b - 1 < 10` (Gen.lean:242) rejects.
* `GenRef.ifHdM` (GenRef.lean:257) reads `CmpTab` (`br.f3`, `swap`); `ifHdM_C` (GenRef.lean:266) ties it to C's `g37`.
* `ExprSpec.binX` reads `lc` (ExprSpec.lean:43); `emit` takes `OpOk` / `CmpOk` (ExprSpec.lean:235, 244).
* Not table-driven inside this area: rows 1.4, 1.5, 3.1, 3.2 below.

## 1. Things that are wrong or do not make sense (ranked)

| # | where | what | fix |
|---|---|---|---|
| 1.1 | Nano/Expr/RvExpr.lean:1-10, CExprTop.lean:1-10, EntryC.lean:1-9, CLeanExpr.lean:1-7, CNat.lean:1-10 | Five modules contain no declaration (only imports, `namespace`, `end`). Their headers still state theorems: `expr_rv`, `self_expr_rv` (no such theorem anywhere in `Nano/`), "the slice is not empty", "`C_lean` with `C_expr`", "`natC` are NumSpec's numeral classes, kernel-checked". | Delete the five files, or restore the theorems. See 4.1 for the claims that depend on them. |
| 1.2 | Nano/Expr/CExpr.lean:4, :6 | Header: "Nano/Expr/CNat.lean checks `ExprC.natC` = NumSpec's classes, so `oC` is also `emitAll`'s output" and "see Nano/Expr/CExprTop.lean". Both targets are empty (1.1). | Remove the two sentences or restore the check. |
| 1.3 | Nano/Codegen/JArm.lean:1, JArmTop.lean:1 | "PROTOTYPE, UNPROVEN, not part of the proven compiler". README.md:66 and Nano/README.md:15 say "proved in the native ARM release theorem"; Nano/Main/NativeNano.lean:1-6 cites `e64_natEncJ` as proved. | Rewrite the two headers to say what is proved and where. |
| 1.4 | Nano/Expr/Emit.lean:1-2, :425; Testing/nano/expr/gen_emitstr.py:7-12 | Header: "Same output as the reference `ExprSpec.emitProg`". E writes phrase `14 + op` with no range check, and the phrase table has 7 operators (phrases 15..21). The reference `binX` has 10. For op 8, 9, 10 (`^^^`, `/`, `%`) E would write phrases 22..24 (`ite`, `Eq`, …). Static reading, not run. `check_E.sh` is not called by `main_checks.sh`. | Add the three phrases (shifts later phrase ids) or reject op > 7 in E; wire `check_E.sh` into the checks. |
| 1.5 | Testing/nano/expr/gen_decstr.py:9-12 vs Nano/Expr/DecSpec.lean:22-27 | Same gap for the decoder: D's name table ends at `HShiftRight.hShiftRight`; reference `binS` has xor, div, mod. Dec.lean:1-2 says "the same text as the reference". | As 1.4, for D. |
| 1.6 | Nano/Expr/EmitInduct.lean:9 | "the 16 obligations": there are 15 (`ConstCl` … `ArgsConsCl`, lines 34-127; 15 fields in `EmitCl`, lines 449-464). | Write 15. |
| 1.7 | Nano/Expr/EvalEmit.lean:6-8 vs :27 | Header: "Proved so far: … bin (ops 1..7) … Next: let, pair, call …". Docstring at :27 says ops 1..10. The "next" work was done in `Correct.lean` with the relation `Ev`, not with `evalX`. | Delete the file (3.3) or rewrite the header. |
| 1.8 | Nano/Expr/Eval.lean:3-5 | "Step 2 (`eval_emit : evalX (emitXs p) = Sem κC p`) is next". No such theorem exists; `evalX` is used only in Eval, EvalLeaf, EvalEmit. The headline uses `Ev` (Correct.lean:1-3). | State that `evalX` is an executable evaluator used for `#guard` only, and that `Ev` is the proved meaning. |
| 1.9 | Nano/Codegen/Fixup.lean:1-4 | Header describes "the fixup lemma" about `g19` / `g20` patching. The file holds one arithmetic lemma, `off_eq` (:11). | Rewrite header (or 3.5). |
| 1.10 | Nano/Codegen/README.md:1, :6, :8-10, :50-51 | Title "Proof/Gen"; paths `Proof/Machine`, `Machine/ExprExact`, `Machine/CallExact`, `Machine/RvEnc`, `Machine/NdCG*`: the folder is `Nano/Run`. Line 3 says functions `g10`..`g56`; Gen.lean has `g1`.. and `g57`-`g60` (Gen.lean:176-222). `JArm.lean`, `JArmTop.lean` are not listed under Files. | Update paths, range and file list. |
| 1.11 | Nano/Expr/*.lean (14 mentions), e.g. ExprSpec.lean:1, Emit.lean:1; Gen.lean:2 | "Testing/notes/EXPR.md" and "Testing/notes/NANO_V2_IR.md": both are in `Testing/notes/archive/`. | Fix the paths. |
| 1.12 | Nano/Expr/MachExpr.lean:6-7, Entry.lean:5 | Lists `Arm/sail/ArmSail/ExprSail.lean`: `Arm/` holds only `apc/`. Also lists RvExpr.lean, which is empty (1.1). | Drop or mark as not in this tree. |
| 1.13 | Nano/Codegen/Gen.lean:35 vs :211-212 | `g_997`: "`b + 2^63 < a + 2^63`"; `g57`: "`if a + 2^63 < b + 2^63`". CmpTab row 3 is left < right (CmpTab.lean:76-77). | Make :35 say `a + 2^63 < b + 2^63`. |
| 1.14 | Gen.lean:1 ("Astra round 8"), Fixup.lean:1, GenRef.lean:1 ("Astra-11"), DBNode.lean:1 ("Opus box E"), "A2'" (GenRef.lean, 14 places; Gen.lean:35, :211, :220; GenAll.lean:84), JArm.lean:1 ("E3") | Session code names with no definition in the area. | Replace by what they mean ("signed IF" for A2'), or define once in the README. |
| 1.15 | Nano/Codegen/DBNode.lean:1-4 | Lives in `Codegen`, namespace `Templates`, about parser/typing facts; only user is Nano/Parser/DBPar.lean:2. | Move next to DBPar (safe mechanical) or rename the namespace. |

No `TODO` / `FIXME` / `sorry` / `axiom` / `native_decide` / `implemented_by` in either folder (grep).

## 2. Build warnings and overrides visible statically

| # | where | what | fix |
|---|---|---|---|
| 2.1 | Nano/Expr/CNat.lean:5, CLeanExpr.lean:3 | `set_option maxHeartbeats` in files with no declaration. | Goes with 1.1. |
| 2.2 | Nano/Expr/CExpr.lean:10, CLean.lean:9 | `maxHeartbeats 0` for the whole file. | Scope with `in` to the kernel-heavy theorem(s); state a finite bound if one is known. |
| 2.3 | Nano/Expr/Emit.lean:13, Dec.lean:11 | `linter.unusedVariables false` for the whole file (nano programs, ~700 and ~370 lines). Hides real unused parameters. | Estimate: remove and prefix the unused binders with `_` only if nano's subset accepts that; otherwise keep and say why in one comment. |
| 2.4 | Nano/Expr/Eval.lean:105-114 | Two example programs and three `#guard`s that run lexer + parser + emitter + evaluator at every build. | Move to `Nano/Tests/` or `Testing/`. |
| 2.5 | Nano/Expr/CLean.lean:8, :10 | `maxRecDepth 1000000`, `Elab.async false` file-wide. Comment explains async only. | One comment line for the depth. |
| 2.6 | Nano/Expr/SelfSrc.lean:15-21 | `maxRecDepth 200000 in` four times. | One `section` with the option. |
| 2.7 | Nano/Expr/EmitInduct.lean:411 | `linter.unusedSectionVars false in` on the mutual block; reason given in the comment. | Acceptable; alternatively pass the hypotheses explicitly. |
| 2.8 | Nano/Codegen/GenTop.lean:267 | `cleanup.letToHave false in`, no comment. | Add the reason. |
| 2.9 | Nano/Codegen/Fixup.lean:6 | `import Nano.Codegen.BufL` unused in Fixup (0 uses); GenRef (24 uses of BufL names) gets BufL only through Fixup, and uses no Fixup name (0 uses of `off_eq`). | GenRef imports BufL directly; see 3.5. |
| 2.10 | Nano/Expr/EvalLeaf.lean (1 theorem), EvalEmit.lean | Imported by nothing outside the chain Eval → EvalLeaf → EvalEmit. | 3.3. |
| 2.11 | Nano/Expr/DecSpec.lean:33 | `partial def decE`. | See 4.3. |

Unused variables, unused hypotheses and deprecated API were not checked (no build).

## 3. Organization and extensibility

| # | what | evidence | fix | kind |
|---|---|---|---|---|
| 3.1 | Three more per-operator lists in `Nano/Expr` repeat the `lc` column: `Eval.binV` (Eval.lean:17-21), `ExprSpec.binNames` (ExprSpec.lean:383-384), `DecSpec.binS` (DecSpec.lean:22-27). TABLES.md:45 says "Expr emitter, `Correct`, `EvalEmit`: nothing" for a new operator. That is not true: `Correct.lean:321-322` proves the bin case by `Ev.bin rfl`, which needs a `binV` arm; `EvDet.binV_name` (EvDet.lean:21) needs `binNames`. | cited lines | Add the three to the checklist now. Then derive: `binNames` = the `lc.1` of rows 1..10; `binV n` = lookup by `lc.1` returning `lean`; `binS` needs a new `sym` column. | checklist: safe mechanical; derivation: needs design (`simp_all [binV]` proofs in EvDet/EvalEmit unfold the string match) |
| 3.2 | The nano programs E and D keep their own operator tables in Python (gen_emitstr.py:7-11 `OPS`, gen_decstr.py:9-12 `NAMES`), already out of step with OpTab (1.4, 1.5). | cited lines | Generate `OPS` / `NAMES` from `OpTab.row` (a small Lean `#eval` dump read by the scripts), and list both in TABLES.md step 3. | needs design |
| 3.3 | Two meanings of the Expr fragment: `evalX` (Eval.lean:45, fuelled function) and `Ev` (Correct.lean, relation). Nothing relates them; only `Ev` reaches the headline. `Correct` needs from Eval only `V`, `spine`, `binV`, `prim`, `Prog`. | `grep evalX`: only Eval, EvalLeaf, EvalEmit | Delete EvalLeaf and EvalEmit (orphans). Split Eval into `Val.lean` (what Correct uses) and the executable evaluator with its `#guard`s under Tests. | delete: safe mechanical; split: safe mechanical |
| 3.4 | Orphan modules (imported by nothing): `CExprTop`, `CLeanExpr`, `EntryC`, `RvExpr` (all empty), `EvalEmit`, `Dec`, `NoCapIff`. `NanoSelf`'s globs (lakefile.toml, NanoSelf lib) do not include `Nano.Expr.+`, so the default targets build an Expr module only if another stage imports it. `NoCapIff` is built by name in main_checks.sh:72; `Dec` only by `lake build Nano` or `build_D.py`. The lakefile comment "all of Nano (= NanoSelf + NanoBase)" also omits Expr and Lib. | orphan scan by grep of `^import`; lakefile.toml | Add `"Nano.Expr.+"` to NanoSelf's globs (estimate: adds Dec, NoCapIff and the kernel-heavy CLean to the default build; check memory first) and fix the comment. | needs design (build cost) |
| 3.5 | `Fixup.lean` is 19 lines with one lemma used only in Nano/Run (NdCG.lean:50, StartCode.lean:90). | grep `off_eq` | Move `off_eq` to `Nano/Run/RvEnc.lean` (it already depends on `SimW.ofInt_bv'`), delete Fixup, GenRef imports BufL. | safe mechanical |
| 3.6 | Naming of the comparison premise differs between the two clauses of one file: `BinCl` takes `OpTab.OpOk op` (EmitInduct.lean:44), `IteCl` takes `(cmp = 1) ∨ (cmp = 2)` (EmitInduct.lean:54). Same proposition (`CmpOk` is an `abbrev`), but a new comparison then needs an edit here and in the four bridge users. | cited lines | Write `CmpTab.CmpOk cmp`. | safe mechanical (estimate: users match on `rfl \| rfl`, unchanged) |
| 3.7 | `iteX` dispatches `if cmp = 1 … else` (ExprSpec.lean:87), and `cond_ev` carries a helper `h21 : (2 = 1) = False` to reduce it (Correct.lean:342-345). Known and listed in TABLES.md ("Not done"). A third comparison would silently take the `<` shape. | cited lines | A `CmpTab` column for the Lean term shape (`beq` / `lt`), `iteX` matches on it. | needs design |
| 3.8 | Value-mode and tail-mode proofs of the same node are duplicated in GenRef: e.g. the IF item at :1205 and :2294, :1253 and :2339 (identical `rw` lines); 46 dispatch lemmas `v_*` / `t_*` / `g36_*` / `g37_t*`; file is 3353 lines. | grep counts | Split GenRef into `GenRef/{State, Rel, Value, Tail}`; factor the shared IF/LET item step over the mode. | split: safe mechanical; factoring: needs design |
| 3.9 | `GenArm.lean` repeats Gen's driver around different templates (e.g. Gen.lean:358 = GenArm.lean:340). A change to Gen's work-item loop has to be made twice, and only one copy is proved. | cited lines | Covered by the Codegen README's "abstract emitter" plan; no action before that. | needs design |
| 3.10 | Three unrelated things share `Nano/Codegen`: the proved RISC-V generator (Gen*, BufL, Fixup), the native ARM generator (GenArm), the J → ARM translator (JArm*). | file list | Subfolders `Codegen/Rv`, `Codegen/Arm`, or at least the README file list (1.10). | safe mechanical (82 files import `Nano.Codegen.Gen`: path change is large; README-only is the cheap option) |
| 3.11 | `Nano/Expr` has no README; 29 files, of which 4 generated, 5 empty, 2 nano programs, the rest spec + proof. Reading order is only recoverable from "EXPR.md §9 step N" in headers, and that file is archived. | file list | A short README: reference (`ExprSpec`, `DecSpec`), meaning (`Eval`/`Correct`/`EvDet`/`EvSem`), entry (`Entry`, `Chk`, `ChkEmit`, `EntrySrc`, `MachExpr`), C itself (`CData`, `CExpr`, `LeanC`, `CLean`, `SelfSrc`), nano programs (`Emit`, `Dec`, `*Str`). | safe mechanical |
| 3.12 | Helper duplicated between the two nano programs: `C.e0` (Emit.lean:16) and `C.w0` (Dec.lean:14) are the same function. | cited lines | Leave: each program must be a self-contained nano text. Say so in a comment. | no action |

## 4. Soundness / trust risks (with evidence)

| # | risk | evidence | consequence |
|---|---|---|---|
| 4.1 | Documentation claims kernel-checked facts that are no longer stated anywhere. | CNat.lean has no theorem but CExpr.lean:4 relies on it ("so `oC` is also `emitAll`'s output"); RvExpr.lean:1-2 names `expr_rv` / `self_expr_rv`, which do not exist in `Nano/`; bridge/Bridge/Real/NanoTiny.lean:5, :20 still refers to `expr_rv`. | No false theorem. A reader of the headers (or of TRUST-style notes built from them) would believe a RISC-V Expr instance and the `natC` = NumSpec check are proved in this tree. `C_expr` itself (CExpr.lean:35) is about `oC` from `emitAllL` with the generated `natC`; the link to `NumSpec.slotNat` is currently unproved. |
| 4.2 | E and D (the self-hosted emitter and decoder) are tested, not proved, and the test is not in the gate. | Emit.lean:1-2 and Dec.lean:1-3 claim equality with the reference by `check_E.sh` / `check_D.sh`; neither script appears in `Testing/scripts/main_checks.sh`. The operator gap 1.4 / 1.5 is the kind of drift this allows. | The proved entry point goes through `emitXs` / `chkText` (ChkEmit.lean), not through E, so the headline is unaffected. The claim "same output" is unverified for ops 8..10 (static reading). |
| 4.3 | `decE` is `partial` (DecSpec.lean:33), so `decText` (Chk.lean:65) is opaque to the kernel. | `entryD_*` (Chk.lean:82) hold for any `decText`, because `chkD e = chkText (decText e) e` re-checks the text: sound. | `chkD e = true` cannot be proved by `decide` / `rfl` in the kernel for a concrete `e`; it can only be evaluated by compiled code. If someone later discharges it with `native_decide`, that adds the compiler to the trusted base. Making `decE` structural (fuel or `termination_by` on `X`) removes the issue. Inference from Lean's treatment of `partial`; not tested. |
| 4.4 | Unknown-code behaviour differs between C and the table. | `g31`'s `else` is xor (Gen.lean:140-141); `OpTab.bad.rv` = (0, 0) (OpTab.lean:46). CmpTab documents the same for comparisons (`bad` = `bltu`, matching `g37`). | None today: `g31_exact` takes `1 ≤ p ≤ 10` (Nano/Run/ExprExact.lean:33) and Gen rejects other codes (Gen.lean:242). Worth one sentence in OpTab's header, since CmpTab made the opposite choice (its `bad` row mirrors C). |

No `axiom`, `sorry`, `native_decide`, `unsafe` or `@[extern]` in `Nano/Codegen` or `Nano/Expr`.

## Suggested order

1. Rows 1.1, 1.2, 4.1 (empty modules and the claims hanging on them): decide delete vs restore.
2. Rows 1.4, 1.5, 3.1, 3.2: operator tables in Expr (checklist first, then generation).
3. Rows 1.3, 1.6-1.13, 2.9, 3.5, 3.6: comment and import fixes, all mechanical.
4. Rows 3.3, 3.4, 3.11: Expr layout and build coverage.

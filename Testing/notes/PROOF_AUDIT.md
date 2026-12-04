# PROOF_AUDIT: where the proofs can get smaller or simpler later

Read-only audit of the proof tree at keep_round1_final-green (a6ec7029), 2026-12-04. No `.lean` file, lakefile, script or
Spec/ file was changed; this note is the only file on the branch. Every "verified" below means: done in a scratch copy
(a git worktree under the session scratchpad, out of git), built, and thrown away.

**What could be built here:** Main/ `lake build Joint JointLean` (1,045 jobs, 19m15 wall, 4 cores, clean). **What could
not:** the root package (needs `../deps/sail-riscv-lean-435`, not in this container) and JointCloseDM (needs the
DeepMind checkout). So REVIEW / RvTop / JointCloseDM items are checked statically only, and are marked so.

Scripts used (session scratchpad, not committed): a declaration parser + token-reachability pass over every tracked file;
static import closures; an environment pass (`import Joint, JointLean`: every constant reachable through types AND
proof terms from the two headline modules, plus every name that occurs as a token in a REVIEW/DM-only file, so
anything the other headlines might use is kept); a "replace long proofs by a tactic" harness (one compile per file;
Lean reports per declaration).

## Ranked table

Lines = current lines of the code concerned → estimated lines after. "Headline" = touches a module in the import
closure of Joint / JointLean / JointCloseDM / REVIEW (statements are unchanged in every item except T1).
"Verified": yes = scratch build of Joint + JointLean with the change, finals still `[propext, Classical.choice,
Quot.sound]`; mock = compiled on a stand-in, not the real dependency; no = not built.

| id | item | files | lines now → after | risk | effort | headline | verified |
|---|---|---|--:|---|--:|---|---|
| D1 | dead declarations, Joint closure (list A1) | 96 files (Nano/Parser, Lexer, Expr, bridge) | 1,663 → 0 | low | 1 h | yes | **yes** |
| R1 | `Regs.lean`: one `xr : Fin 32 → Register` table instead of 31 copied proofs | Nano/Base/Riscv/Steps/Regs.lean | 1,351 → ~230 | low | 2 h | yes (REVIEW) | mock |
| D3a | dead declarations in REVIEW/DM-only modules (list A4, headline part) | Nano/Base, Nano/Run, Arm/apc, … | 1,792 → 0 | low | 2 h | yes | no (static) |
| W1 | `ParRunWFFr`: `ks_all` replaces 46 `ks_*` theorems | ParRunWFFr, ParRunWFPres | 138 → 3 | low | 15 min | yes | **yes** |
| W2 | same for `cx_*` (34) and `bs_*` (40) | ParRunWFFr | ~340 → ~40 | low | 1 h | yes | no (needs an exclusion hypothesis, see W) |
| D2 | gate-only bridge demo layer (list A3: `Real/Nano{A,C,F,L,Let,N,R,S}{,Den}` demos, `General`, `Gen/Check` `*_gen`, …) | ~40 bridge files | 2,610 → 0 | med (gate list) | 3 h | no (reached only via BridgeReal roots) | no |
| D3b | gate-only whole modules with no textual user (`Close/FullG1–6`, `FullAuxLhs`, `Gen/InferN/Callees`, `Gen/MidTab`, …) | ~15 bridge files | 1,128 → 0 | med (lakefile roots) | 1 h | no | no |
| D4 | unreachable but kept in D1's scratch build (`@[simp]`, `mutual`, `EvSkeleton`, `TySubst`; list A2) | 18 files | 307 → ~0 | med | 2 h | yes | no |
| P4 | same-namespace primed copies (`stF_none'`, `findD_snoc'`, `pLoop_noop'`, …) | ~20 files | ~150 → 0 | low | 2 h | yes | no |
| P2 | one fuel-induction principle for the parser's 8 mutual functions | OwnWF, SelfOKP, MainTyP, DBPar, ParSerLen | 1,244 → ~650 | med | 1–2 d | yes | no |
| P3 | one induction principle over `emit` (14 cases) | bridge Gen/Calls, EmitScope, NoFuel, XshOk | 1,084 → ~550 | med | 1–2 d | yes | no |
| P5 | ARM decode lemmas `dec_*` (one generic per encoding class) | Arm/apc/Blocks/{A64DMN,Reg,Mem,Imm,Branch} | ~150 → ~50 | med | ½ d | yes (DM) | no |
| T2 | compact the PreOk tables (`br64`, `zl/zr/ss` helpers) | bridge GenBits, GenBuf, GenIte | ~190 trusted → ~130 | low | 2 h | yes (trusted) | no |
| T1 | generate the PreOk expected-statement tables from TinyG.lean's export | bridge GenBits/GenBuf/GenIte/GenLenN/… | ~400 hand-written trusted → generated | med, **owner** | 1 d | yes (trusted) | no |
| B1 | `ParRunSmall` (133 s, slowest module): split `small_step` per frame | Nano/Parser/ParRunSmall.lean | 125 → ~200 (lines up, time down) | low | ½ d | yes | no |
| B2 | NumP / OwnP chains: import only what is used (fan-out) | Nano/Parser/NumP*, Nano/Ownership/OwnP* | 0 lines; critical path 85→64 s, 76→44 s | low | 2 h | yes | no (computed) |
| B3 | merge NumP0–27 / OwnP0–30 / MainBridge / MainConv* into fewer files | 4 families, 87 files | header lines ~250 → ~40 | low | 2 h | yes | no |
| N1 | `grind` for long proofs | 6 files, 92 theorems | **no gain**: 0 of 92 closed | — | — | — | yes (negative) |
| N2 | `decide +kernel` in GenBits' `tyb` macro | bridge/Bridge/GenBits.lean | **no gain**: 73 s vs 68 s | — | — | — | yes (negative) |

## Do first (10 safest, biggest)

1. **D1** delete the 208 verified-dead declarations of list A1 (−1,663). The deletion script recipe is in "Method" below.
2. **R1** rewrite Regs.lean around `xr` / `xval_eq` / `xset_eq` (−~1,120; the mock went 92 s → 1.6 s).
3. **D3a** delete the 194 statically dead declarations in REVIEW/DM modules (−1,792), with a root build + review_axioms.
4. **W1** `ks_all` (−135, verified, same build time).
5. **W2** `cx_all` / `bs_all` with an explicit frame list (−~300).
6. **D3b** drop the gate-only modules with no textual user from BridgeReal's roots and the tree (−1,128).
7. **D2** move the per-construct demo layer out of BridgeReal (−2,610); first decide with the owner whether the
   `Real/Nano*` demos still serve as tests.
8. **P4** remove the same-namespace primed copies (−~150).
9. **D4** the 33 declarations D1 left in (−~300, by hand).
10. **B2** fan out the NumP / OwnP imports (build time only).

## Totals

- Low-risk items (D1, R1, D3a, W1, W2, P4, T2, B3): **~5,400 proof lines** (D1 1,663 + R1 ~1,120 + D3a 1,792 + W1 135 +
  W2 ~300 + P4 ~150 + T2 ~60 + B3 ~210). Of these, 1,798 lines are verified by a build here (D1 + W1).
- Medium-risk items (D2, D3b, D4, P2, P3, P5): about **5,300 more** (2,610 + 1,128 + ~300 + ~600 + ~530 + ~100).
- Against 114.9k hand-written proof lines (CONSOLIDATION §3.1): low-risk ≈ −4.7%, all ≈ −9%.

## Items

**D1 — dead declarations in the Joint/JointLean closure (verified).** The environment pass found 376 declarations
not reachable from Joint/JointLean nor named in any REVIEW/DM-only file. Three kinds are invisible to such a pass and
were excluded after scratch builds failed: `rfl`-lemmas used by `simp`/`omega` without a term reference, `@[simp]`
lemmas, `mutual` members; plus names used in `#eval`/`example` lines (ParSpec's `ex4`, `mainTail`). What remains (208
declarations, 1,663 lines, 96 files, list A1) was deleted in the scratch tree: `lake build Joint JointLean` succeeds
(1,045 jobs) and all 8 finals print `[propext, Classical.choice, Quot.sound]`. Shared front-end modules (Parser, Lexer,
Ownership) are also in REVIEW's closure; REVIEW was not built here, but every name occurring in a REVIEW/DM-only file
was kept, so the risk is a name used only through notation/macros there. Run review_axioms.sh after doing it.
Biggest: `Bridge.Typed` (`ev_shape` 103, …), `Bridge.Close.Prefix` (`dd_df`, `allSuf_of_full`, `infer_heads`, …),
`Bridge.Check` (`pwfChk_sound`), `Bridge.Gen.Local`, `Bridge.Gen.DefEqsOk`, `Bridge.Real.TySubst`.

**R1 — Regs.lean.** `Proven.xval_insert_x1` … `xval_insert_x31` are 31 copies of one 35-line match (1,085 lines),
used only by `xval_xset` in the same file; `xval_insert_other`, `xval_xset`, `xset_get_other`, `xset_contains` are
32-arm matches too. Replacement: `def xr : Fin 32 → Register` (31 arms), `xval_eq : xval m j = if j = 0 then 0 else
(m.get? (xr j)).getD 0` and `xset_eq` (each a 32-arm `rfl` match), `xr_inj`/`xr_mem` by `decide`, then one
`xval_insert_xr` and 4–6-line proofs of the four used theorems; the 31 `xval_insert_xk` are unused elsewhere and go.
Checked on a mock (`Register` with x1..x31 + 3 others, `RegisterType := BitVec 64`, same `Std.ExtDHashMap`): old file
92 s, new 232 lines 1.6 s, same statements. Risk on the real model: `decide` on `xr_inj`/`xr_mem` against Sail's large
`Register` enum's `DecidableEq` may be slow; fallback is a 31-arm match. (`fin_cases` is Mathlib, not available.)

**D3a / D3b / D4 — dead outside the Joint closure, and leftovers.** Static pass: a declaration is dead if its name
(any dotted component) occurs nowhere in the repo outside its own body and other dead bodies; attribute, instance,
structure/inductive declarations and everything in Main/, REVIEW.lean, Testing/, Nano/Tests/, Spec/ are roots.
Conservative (shared short names keep things alive). Lists A4 (D3a: headline modules, e.g.
`Nano.V2B.sim_r/sim_i/sim_br/…` in Nano/Base/V2/Sim.lean 245, `Proven.Mach.Machine.execA_ok` and 15 more in
Nano/Base/Compiler/Arr.lean 233, `Proven.Top.implements_of_compileL`/`CompileCorrectRV` in Riscv/Back/LinkL.lean 178,
Nano/Run/ArmNatTm.lean 135, Riscv/Back/TopCore.lean 119, Arm/apc/Apc/Mem8.lean 104; D3b: gate-only bridge modules) and A2
(D4). Not built (no Sail RV / DeepMind here).

**D2 — gate-only bridge layer.** 206 declarations / 2,610 lines in Joint-closure modules are reached only from
BridgeReal's lib roots or Testing drivers, never from a headline: the per-construct demos `den_mA/mC/mF/mL/mT/mN/mR/mS`,
`tabOk`, `eqsOk`, `thmsOk`, `thms*_ok_all` in `Real/Nano*Den`, the `ev_main*`/`ev_body*` of `Real/Nano{A,C,F,L,Let,N,R,P,S}`,
`Bridge.Gen.Check` `*_gen`, `AddOne` demos, `LamDemo`. This answers CONSOLIDATION P9's question: yes, they are kept alive
only by `General` / BridgeReal. Their files stay (other declarations in them are used). Needs the gate list (BridgeReal
roots in bridge/lakefile.toml) changed with them.

**W1 / W2 — ParRunWFFr.** The 46 `ks_<frame>` theorems all have the proof `step_norm <;> simp [KOK, finalsLast,
Frame.final, Frame.isTy] <;> omega`. `theorem ks_all {f st k st'} (h : stepF f st = some (k, st')) : KOK f k := by cases f
<;> step_norm <;> …` compiles; with the 46 removed and ParRunWFPres's 45 call sites pointed at `ks_all`, Joint and
JointLean build; ParRunWFFr stays at 11 s. W2: an unconditional `cx_all`/`bs_all` fails on the frames that lack a
`cx_`/`bs_` today (assign/group and the `bt_` frames), so they need a hypothesis listing the allowed frames (a Bool
`Frame.keepsCtx`), unverified.

**P2 — parser fuel induction.** `OwnWF.qE_step … q_all`, `SelfOKP.sE_step … s_all`, `MainTyP.pE_step … p_all`,
`DBPar.qE_step … q_all`, `ParSerLen.qE_step … q_all` each prove a property of the 8 mutual parser functions (`pExpr`,
`pBin`, `pLoop`, `pApp`, `pCallDef`, `pArgs`, `pAtom`, `pTup`) by the same fuel induction, repeating the same
`unfold … split at h; Option.bind_eq_some_iff.1 h` plumbing (1,244 lines over 5 files; `q_all` is textually identical
in OwnWF and ParSerLen). One principle `ParSpec.p_induct (motives QE … QU) (one closure obligation per function, stated
on the sub-results)` would keep only the per-property arithmetic. Estimate only.

**P3 — emit induction.** bridge `Gen/Calls`, `Gen/EmitScope`, `Gen/NoFuel`, `Gen/XshOk` each prove 14 lemmas
`const_case loc_case bin_case ite_case let_case pair_case pair_other call_case prim_case nil_case loop_case cont_case
args_nil_case args_cons_case` with identical statements up to the property (`EP cx`) and identical `rcases h1 : emit …`
plumbing (1,084 lines). Same remedy as P2. Estimate only.

**P4 — primed copies.** Same text, same namespace, different file (usually to avoid an import): `NanoMain.stF_none'`
(MainShift3, 39 = MainConvX5's `stF_none`), `ParRun.findD_snoc'` (= `ParInv.findD_snoc`, 15), `ParSpec.pLoop_noop'`
(same file as `pLoop_noop`, 10), `Bridge.Gen.lastArg_bvarsE'` (10), `ExprSpec.eraseDups_len_le'` (9),
`Bridge.Close.suffix_map'` (8), `SimW.ofInt_bv'` (7), `Bridge.Close.lamX_inj'`, `isAt_form`/`isAtForm`,
`getElem?_name_ne` ×2, `Templates.slot_wok'`, `GenRef.tg_lt'`, `NanoMain.kinds_cases'`, `Bridge.Real.NanoADen/NanoSDen.conv_out`
and `cong_cons1`; also `ParRun.findD_ltG/findD_ltP/findD_lt` (3 equal proofs). Each needs the import edge checked.

**P5 — ARM decode lemmas.** `Proven.Apc.Blocks.dec_addR/subR/andR/orrR/eorR/…` (10 × 6 lines, same proof),
`dec_ldrW/strW/ldrbW/…` (6 × 7), `dec_movzW/movkW/movnW` (3 × 6), `dec_addiW/subiW`, `dec_cbzW/cbnzW`. A lemma per
encoding class parameterised by the opcode bits. Not built (DeepMind deps).

**T1 / T2 — the PreludeOk tables (TRUST_READ finding 3).** `PreOk` checks the prelude stream against hand-written
con-leche terms: `GenBits.thmsBits` (27 `Thm` records, `headsB`), `GenBuf.thmsBuf`/`headsU`, `GenIte.headsEq/headsI/thmsIte`,
`GenLenN.thmsN`, `Close.Ite` `deqThms`/`basePreEqs`, … Every one is a theorem already written in plain Lean in
Testing/denotes_real/TinyG.lean (408 lines; e.g. `br_and64`, `land_ss`). T1: generate these tables from TinyG's export
(the generator joins `generated.py`), and prove `oldTable = newTable` by `decide` once before switching, so the trusted
reading becomes TinyG.lean + a small generator instead of ~400 lines of `Expr` builders. Owner item (trusted definition
text changes, values do not). Replacing the abstract `pre` by the concrete `closePre` in the statement is NOT
proposed: `PreludeOk closePre` is checked by `#eval` on an 8 MB stream (check_prelude.sh) and is out of kernel reach.
T2 (no owner change of meaning, still trusted text): `brAnd64/brOr64/brXor64/brDiv64/brMod64` are one shape
(`br64 name f g`), `landZL/lorZL/lxorZL`, `…ZR`, `…SS` likewise, `headsB`'s triples (`hHead`, `iHead`, `inst…UInt64`) are
one helper; ~60 lines.

**B1 — slow modules** (lake's per-module time in this build; profile with `-Dprofiler=true`, CPU shared, so relative):

| s | module | where the time goes | fixable? |
|--:|---|---|---|
| 133 | Nano.Parser.ParRunSmall | tactic execution 77 s: one theorem `small_step`, `cases f` (45 frames) × splits × 9 goals, each trying a ~25-way `first` | yes: one theorem per frame group (Lean elaborates separate theorems in parallel) or order/trim the `first` list; unverified |
| 75 | Bridge.GenBits | tactic execution 66 s: `tyb` (`exact tyB rfl`) evaluates `infer` by elaborator `rfl`, ~4.5 s per use | `decide +kernel` does not apply (types have metavariables; N2); open |
| 61 | Bridge.Gen.InferN.Lit | `refine` ~5 s each in `case_ofNatU/case_ofNatN` (defeq evaluation of `N_spine`/`inf_apps` on literals) | open |
| 46 | Nano.SelfHost.Bridge.MainConvX7 | tactic execution 11 s (rest unaccounted/parallel) | — |
| 42 | Nano.Lexer.Lex2Sound | `simp` 50 s (single `simp` calls up to 8 s) | `simp only` with explicit lemma sets; unverified |
| 33 | Bridge.Close.NTr | tactic 14 s, typeclass inference 9 s | — |
| 32 | Nano.Codegen.GenRef | tactic 20 s | — |
| 29 | Nano.Parser.ParSpecTail | `simp` 25 s | as Lex2Sound |
| 28 | Bridge.GenIte, Bridge.Close.LoopNoCEmit | type checking 15 s / 13 s (kernel) | — |
| 24 | Nano.Parser.NumP27 | `simp` 11 s | — |

Build total: sum of module times 3,798 s (con-leche included), wall 19m15.

**B2 / B3 — numbered chains.** SIMPLIFY_AUDIT §3.5 calls OwnP0–30, MainBridge*, MainConv* "splits for build
parallelism". They are strict linear chains (each imports only the previous one), so they give no parallelism. From
the constants each module actually uses (environment pass; notations/macros not counted): NumP5 needs only NumP1,
NumP20 only NumP0–1, NumP22 nothing in the family, OwnP23 only OwnP0/3, OwnP27 only OwnP0, … With minimal imports the
critical path drops NumP 85.5 → 64.2 s and OwnP 76.2 → 44.0 s. Merging instead (B3) saves only header lines and
per-module load time; it would lengthen rebuilds after an edit. Either is optional.

**N1 / N2 — negative results (item 3 of the brief).** Every theorem with a proof of ≥ 6 lines in OwnWF, ParSpecTail,
ParInvDefs, DsSound, ParSerLen, ParRunHdr (92 theorems) was replaced by `grind` (400k heartbeats each) in a scratch
copy: **0 succeeded**. No other tactic replacement was found that I could verify beyond R1 and W1. `fin_cases`/
`interval_cases` are Mathlib only.

## Method (to redo D1 later)

1. `cd Main && lake build Joint JointLean`.
2. Environment pass: import Joint, JointLean; roots = all constants of the Joint/JointLean modules + every constant of
   Nano/Bridge/Spec whose last name component occurs as a token in a file outside the Joint closure; walk
   `getUsedConstantsAsSet` (types and values) plus inductive constructors; report unreached user declarations with
   `findDeclarationRanges?`.
3. Drop: `@[…]` declarations, `mutual` members, syntax-generated names (`term…`, `tactic…`), names occurring in
   `#eval`/`example`/`attribute` lines, and anything whose name occurs in a kept declaration's text (repeat to a fixpoint).
4. Delete the remaining ranges, rebuild, `#print axioms` the 8 finals; then root `lake build` + review_axioms.sh,
   bridge `lake build BridgeReal`, and ARM=1 on S5 before merging.

## Appendix: declaration lists

### A1. Dead in the Joint/JointLean closure, deletion VERIFIED (scratch build of Joint + JointLean, finals on the 3 standard axioms): 208 declarations, 1663 lines

| file | lines | declarations (name:lines) |
|---|--:|---|
| `bridge/Bridge/Typed.lean` | 169 | `binX_eq`:4, `iteOk_cmp`:2, `iteX_eq`:3, `primInfo_res`:2, `binHead_res`:2, `binV_res`:2, `fa2_get`:9, `fa2_len`:2, `fa2_append`:5, `fa2_reverse`:4, `psSh_primInfo_res`:1, `prim_shape`:14, `nil_apps`:1, `binV_names`:2, `wfL_len`:3, `evL_len`:3, `ev_shape`:105, `evL_shape_of`:5 |
| `bridge/Bridge/Close/Prefix.lean` | 134 | `deqOk_ag`:7, `decOk_ag`:3, `allSuf_of_full`:24, `recNames_append`:2, `off_suffix`:11, `df_suffix`:17, `allSuf_of_df`:18, `allSuf_of_order`:9, `dd_df`:32, `df_dedupRK`:5, `tyOk_heads`:6 |
| `bridge/Bridge/Gen/Local.lean` | 114 | `inf_tab_local`:4, `consts_tr`:25, `consts_bvarsE`:3, `consts_decOf`:17, `consts_N_aux`:61, `consts_N`:4 |
| `bridge/Bridge/Gen/DefEqsOk.lean` | 92 | `ownEqs_sub`:32, `defEqs_ok`:52, `defEqs_own_ok`:8 |
| `bridge/Bridge/Real/NanoTiny.lean` | 76 | `oneX_eq`:1, `ev_one`:17, `evl_args`:6, `ev_body`:23, `ev_main`:29 |
| `bridge/Bridge/GenIte.lean` | 75 | `hty_iteT`:8, `hty_ltN`:9, `hty_decN`:5, `hty_instB_u`:16, `hty_instB_n`:7, `hty_beqU`:6, `hty_beqN`:6, `hty_eqB`:5, `hty_deqU`:5, `hty_deqN`:5, `trName_ideqU`:1, `tr_beqInstU`:2 |
| `bridge/Bridge/Close/PdInputs.lean` | 66 | `itRK_pd`:5, `thmRK_pd`:5, `defRecs_pd`:32, `pd_hty`:14, `emitXs_pd_hty`:10 |
| `bridge/Bridge/Real/EngineLam.lean` | 60 | `den_reset`:60 |
| `bridge/Bridge/Close/ProgCkSplit.lean` | 52 | `DFOrder`:4, `lpAt_of_lpFull`:6, `progCk0_of_allSuf`:9, `nodup_of_progCk0'`:4, `progCk0_of`:6, `progCk_of_allSuf`:6, `progCk_of`:6, `progCkN_of_allSuf`:6, `progCkN_of`:5 |
| `bridge/Bridge/Gen/DefTab.lean` | 43 | `fragPre_names`:4, `fragPre_lookup_user`:6, `trNames_nodup`:6, `defTab_prog`:27 |
| `bridge/Bridge/Gen/NoContZ.lean` | 30 | `ncN_mkPairFlat`:5, `emitXs_noFuel`:25 |
| `bridge/Bridge/Close/Ite.lean` | 29 | `deqUT_stmt`:1, `deqNT_stmt`:1, `dec_tr`:27 |
| `bridge/Bridge/Check.lean` | 27 | `pwfChk`:8, `pwfChk_sound`:19 |
| `bridge/Bridge/Gen/Ann.lean` | 27 | `AL_aok`:3, `emitXs_ann'`:17, `emitXs_ann_prog`:7 |
| `bridge/Bridge/Gen/InferN.lean` | 26 | `chkArgs_mono`:5, `chk_cons`:10, `chk_cons_eq`:11 |
| `bridge/Bridge/Real/NanoDen.lean` | 25 | `encL_ty`:11, `den_m`:14 |
| `bridge/Bridge/Gen/Calls.lean` | 22 | `Lt_dropInp`:7, `Lt_mkPairFlat`:5, `findDef_lt`:10 |
| `bridge/Bridge/Real/EngineAdd.lean` | 22 | `addOne'`:22 |
| `bridge/Bridge/Close/Hd.lean` | 20 | `lfree_auxThm_stmt`:5, `lfree_casesThm_stmt`:11, `lfree_sc`:4 |
| `bridge/Bridge/Gen/RenProg.lean` | 20 | `xshApp_gen`:20 |
| `bridge/Bridge/Close/Typed.lean` | 19 | `extend_typed`:19 |
| `bridge/Bridge/GenNames.lean` | 18 | `nodup_app`:7, `auxName_one`:2, `defNames_spec`:3, `allNames_nodup`:6 |
| `Nano/Expr/Correct.lean` | 18 | `setSlots_len`:6, `findB_get`:9, `ArgsOK`:3 |
| `bridge/Bridge/Close/Extend.lean` | 18 | `extend_defn`:18 |
| `Nano/SelfHost/Bridge/MainBridge9.lean` | 18 | `finC_cons`:18 |
| `Nano/Run/HeapEV.lean` | 17 | `Fin2`:8, `Fin3`:9 |
| `bridge/Bridge/Gen/ProgAll.lean` | 16 | `namesOk_emitXs`:5, `progOnly_all`:7, `progOnly_all'`:4 |
| `bridge/Bridge/Close/AuxEq.lean` | 16 | `extend_thm`:16 |
| `bridge/Bridge/Real/Tiny.lean` | 15 | `substFn_nil`:1, `tiny_model`:14 |
| `Nano/Parser/ParRunArena.lean` | 15 | `callInv_reach`:13, `callInv_star`:2 |
| `bridge/Bridge/Close/AvoidX.lean` | 15 | `hcall_of`:15 |
| `bridge/Bridge/Gen/ProgCkFacts.lean` | 13 | `emitXs_progCk_facts`:13 |
| `bridge/Bridge/Close/FullWf.lean` | 12 | `ecl_stmt`:5, `wfk_stmt`:7 |
| `bridge/Bridge/Close/FullPInh.lean` | 12 | `inhS_tyOk`:12 |
| `bridge/Bridge/Close/FullTy.lean` | 12 | `sortTy_trS`:9, `deqB_full`:3 |
| `bridge/Bridge/Real/AddOne.lean` | 12 | `addOne_model`:12 |
| `Nano/Ownership/OwnP25.lean` | 12 | `join_le`:12 |
| `bridge/Bridge/Close/Inst.lean` | 11 | `rm_piD_inv`:11 |
| `Nano/SelfHost/Bridge/MainOk.lean` | 11 | `parsed_main`:11 |
| `Nano/Main/SemStable.lean` | 11 | `defMeanX_eq`:11 |
| `bridge/Bridge/Close/FullAux.lean` | 10 | `closeName_isAt`:10 |
| `bridge/Bridge/Close/Loop.lean` | 10 | `piV_den`:10 |
| `Nano/Run/Expr.lean` | 10 | `binL_ge`:1, `bin_run`:9 |
| `bridge/Bridge/Close/FullPCs.lean` | 10 | `auxcs_full`:10 |
| `bridge/Bridge/GenScope.lean` | 10 | `sc_decOf`:10 |
| `Nano/SelfHost/Bridge/MainBridge15.lean` | 10 | `join_le1`:10 |
| `bridge/Bridge/Close/FullSide.lean` | 9 | `pre_eq`:1, `closeTab_eqName`:8 |
| `Nano/Base/V2/Sem.lean` | 9 | `runL_append`:9 |
| `Nano/Run/Templates.lean` | 8 | `ifHead`:2, `ifHeadLt`:2, `InvOK`:4 |
| `bridge/Bridge/Gen/XshProg.lean` | 8 | `progOk_emitAll_main`:8 |
| `bridge/Bridge/GenMain.lean` | 8 | `not_frag`:3, `R_outside`:5 |
| `bridge/Bridge/Gen/NamesOk.lean` | 7 | `namesOkL_plain`:7 |
| `bridge/Bridge/Close/NTr.lean` | 7 | `isCasesP`:4, `isIteP`:3 |
| `bridge/Bridge/Close/Avoid.lean` | 7 | `decOk_off`:7 |
| `bridge/Bridge/Close/NGood.lean` | 6 | `ecl_tr`:1, `lfE_tr`:1, `letFree_tr`:1, `ecl_N`:1, `lfE_N`:1, `letFree_N`:1 |
| `Nano/Lexer/Lex2Sound.lean` | 6 | `op_s23`:1, `kw_s23`:1, `s5_92`:1, `drop_tail`:3 |
| `Nano/Expr/ExprSpec.lean` | 6 | `natList_eq`:6 |
| `Nano/Parser/ParInvHash.lean` | 6 | `topR_le`:6 |
| `bridge/Bridge/Close/RecNodup.lean` | 5 | `defNm_isAux`:2, `isAt_isAux`:3 |
| `bridge/Bridge/Transfer.lean` | 5 | `tele2`:5 |
| `bridge/Bridge/Real/Engine2.lean` | 5 | `headSem_thm`:5 |
| `Nano/Lexer/DsSound.lean` | 4 | `add4`:1, `add12`:1, `beq_f`:1, `cell_ne0`:1 |
| `bridge/Bridge/Gen/Frag.lean` | 4 | `bufHeads`:4 |
| `bridge/Bridge/Real/NanoLDen.lean` | 4 | `hty_toU64`:3, `mem'`:1 |
| `Nano/Parser/NumP1.lean` | 4 | `w2_lt`:1, `w2_getD`:2, `w2_ne3`:1 |
| `bridge/Bridge/Close/LoopNsc.lean` | 4 | `ParserEarlier`:4 |
| `bridge/Bridge/GenBuf.lean` | 4 | `toL`:2, `thmsBuf_ok`:2 |
| `bridge/Bridge/Gen/Check.lean` | 4 | `genOkC_of`:4 |
| `Nano/Parser/NumP4.lean` | 3 | `u63_not`:3 |
| `bridge/Bridge/Real/IndStored.lean` | 3 | `stripPis_piN`:3 |
| `bridge/Bridge/Close/LoopNoC.lean` | 3 | `allC_sRemap_f`:3 |
| `bridge/Bridge/Gen/ShapeB.lean` | 3 | `emitXs_shapeB`:3 |
| `bridge/Bridge/Close/Gen.lean` | 3 | `freshB`:3 |
| `Nano/Run/Bridge.lean` | 3 | `g5_jal0`:3 |
| `Nano/Run/Call.lean` | 2 | `pro`:2 |
| `bridge/Bridge/Gen/IteThmsOk.lean` | 2 | `itm_subst`:2 |
| `bridge/Bridge/Real/NanoC.lean` | 2 | `srcC`:2 |
| `Nano/Parser/NumP14.lean` | 2 | `u15_zero`:2 |
| `Nano/Parser/NumP2.lean` | 2 | `k_ne`:2 |
| `bridge/Bridge/GenR.lean` | 2 | `flat_of_base`:2 |
| `bridge/Bridge/Close/Heads.lean` | 2 | `it_key`:2 |
| `bridge/Bridge/GenBits.lean` | 2 | `thmsBits_ok`:2 |
| `bridge/Bridge/Real/TabMono.lean` | 2 | `argsC_mono`:2 |
| `bridge/Bridge/GenNorm.lean` | 2 | `fstC`:1, `sndC`:1 |
| `bridge/Bridge/Real/NanoF.lean` | 2 | `srcF`:2 |
| `bridge/Bridge/Close/AtOk.lean` | 2 | `mapM_some'`:2 |
| `Nano/Parser/NumP0.lean` | 2 | `NBk`:2 |
| `bridge/Bridge/Real/NanoA.lean` | 1 | `srcA`:1 |
| `bridge/Bridge/Real/NanoRDen.lean` | 1 | `mem_thms`:1 |
| `Nano/Parser/NumP21.lean` | 1 | `encGr_eq`:1 |
| `bridge/Bridge/Real/NanoP.lean` | 1 | `srcP`:1 |
| `bridge/Bridge/Real/NanoR.lean` | 1 | `srcR`:1 |
| `bridge/Bridge/Real/NanoLet.lean` | 1 | `srcT`:1 |
| `Nano/Run/Loop.lean` | 1 | `stepPre`:1 |
| `bridge/Bridge/Real/NanoL.lean` | 1 | `srcL`:1 |
| `bridge/Bridge/Real/NanoN.lean` | 1 | `srcN`:1 |

### A2. Unreachable from Joint/JointLean, but not deleted in the scratch build (`@[simp]`/attribute, `mutual` members, or kept for a kept user); unverified: 33 declarations, 307 lines

| file | lines | declarations (name:lines) |
|---|--:|---|
| `bridge/Bridge/Real/TySubst.lean` | 87 | `substD_substB`:14, `substD_apps`:4, `hasTy_subst`:57, `argsTy_subst`:12 |
| `bridge/Bridge/EvSkeleton.lean` | 82 | `tr_apps`:3, `ρE_cons`:3, `Fa2_map`:4, `D_const_inv`:3, `D_foldl_inv`:9, `tr_apps_append`:3, `two_args`:8, `ev_denotes`:44, `evL_denotes`:5 |
| `bridge/Bridge/Close/LoopParser.lean` | 64 | `clt_annot`:56, `cltL_annot`:8 |
| `bridge/Bridge/Close/Prefix.lean` | 36 | `infer_heads`:22, `chkArgs_heads`:14 |
| `bridge/Bridge/Close/Restrict.lean` | 21 | `hasTy_restrict`:16, `argsTy_restrict`:5 |
| `bridge/Bridge/Typed.lean` | 4 | `bv_ne_apps`:2, `lt_ne_apps`:2 |
| `Nano/Base/V2/Lang.lean` | 4 | `repr_1`:1, `repr_2`:1, `repr_1`:1, `repr_2`:1 |
| `Nano/Expr/EvDet.lean` | 3 | `spine_bv`:1, `spine_lt`:1, `spine_nil`:1 |
| `bridge/Bridge/Real/VType.lean` | 2 | `evB_sh`:2 |
| `bridge/Bridge/GenBuf.lean` | 1 | `termTyu`:1 |
| `Nano/SelfHost/Bridge/SemX.lean` | 1 | `toO_err`:1 |
| `bridge/Bridge/GenBits.lean` | 1 | `termTyb`:1 |
| `bridge/Bridge/GenCases.lean` | 1 | `substB_lit`:1 |

### A3. Reached only from gate roots (BridgeReal lib roots, Testing drivers), not from any headline: 206 declarations, 2610 lines

| file | lines | declarations (name:lines) |
|---|--:|---|
| `bridge/Bridge/Real/AddOne.lean` | 177 | `teleX_tele`:5, `dspine`:6, `dden`:6, `ttransfer`:12, `den_apps`:5, `outParam_univ`:15, `plus_mem`:107, `addOne`:21 |
| `bridge/Bridge/Gen/Frag.lean` | 163 | `auxValue`:9, `genOf`:8, `thmProof`:4, `dedupT`:2, `dedupN`:2, `genFrag`:10, `genOkF_parts`:6, `fragPreSem`:37, `tabOk_frag`:11, `eqsOk_frag`:46, `thmsOk_frag`:9, `general_gen_frag`:19 |
| `bridge/Bridge/Check.lean` | 141 | `chkL_sound`:8, `node_sound`:125, `lookup_mem`:8 |
| `bridge/Bridge/Real/NanoF.lean` | 140 | `ev_litN`:8, `ev_natCases`:12, `lookup_rdF`:4, `lookup_lp`:1, `ev_step`:33, `ev_lp`:16, `ev_callF`:26, `ev_bodyF`:20, `ev_mainF`:20 |
| `bridge/Bridge/Real/NanoR.lean` | 114 | `ev_rd`:30, `ev_plus`:25, `ev_bodyR`:29, `ev_mainR`:30 |
| `bridge/Bridge/Real/NanoLet.lean` | 93 | `apps_ne_lt`:4, `lookup_rd`:3, `ev_addT`:7, `ev_inT`:30, `ev_bodyT`:20, `ev_mainT`:29 |
| `bridge/Bridge/Real/NanoN.lean` | 82 | `ev_len`:24, `ev_bodyN`:29, `ev_mainN`:29 |
| `bridge/Bridge/Real/NanoL.lean` | 80 | `evb_cond`:18, `lookup_rd`:3, `ev_bodyL`:29, `ev_mainL`:30 |
| `bridge/Bridge/Real/NanoP.lean` | 73 | `lookup_rdP`:3, `ev_mkP`:11, `ev_addP`:7, `ev_inP`:20, `ev_bodyP`:13, `ev_mainP`:19 |
| `bridge/Bridge/Real/NanoC.lean` | 68 | `lookup_rd`:4, `ev_bodyC`:34, `ev_mainC`:30 |
| `bridge/Bridge/Real/NanoRDen.lean` | 66 | `tabOk`:30, `thmsOk`:6, `eqsOk`:15, `den_mR`:15 |
| `bridge/Bridge/Real/NanoLDen.lean` | 65 | `thms_ok_all`:1, `thms_ok`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mL`:15 |
| `bridge/Bridge/Real/NanoADen.lean` | 64 | `thmsA_ok_all`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mA`:15 |
| `bridge/Bridge/Real/NanoSDen.lean` | 64 | `thmsS_ok_all`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mS`:15 |
| `bridge/Bridge/Real/NanoFDen.lean` | 64 | `thmsF_ok_all`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mF`:15 |
| `bridge/Bridge/Real/NanoNDen.lean` | 64 | `thmsN_ok_all`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mN`:15 |
| `bridge/Bridge/Real/NanoLetDen.lean` | 64 | `thmsT_ok_all`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mT`:15 |
| `bridge/Bridge/Real/NanoCDen.lean` | 64 | `thmsC_ok_all`:1, `tabOk`:29, `thmsOk`:4, `eqsOk`:15, `den_mC`:15 |
| `bridge/Bridge/Gen/MidTab.lean` | 62 | `midTab`:1, `midTab_ext`:24, `kbOk_mono`:13, `progHeads_keys`:11, `progOnly_mid`:13 |
| `bridge/Bridge/Gen/Check.lean` | 62 | `preSem`:17, `tabOk_gen`:14, `eqsOk_gen`:16, `thmsOk_gen`:11, `natPin_gen`:2, `preOk_gen`:2 |
| `bridge/Bridge/Real/NanoS.lean` | 59 | `srcS`:1, `ev_bodyS`:29, `ev_mainS`:29 |
| `bridge/Bridge/Real/NanoA.lean` | 58 | `ev_bodyA`:29, `ev_mainA`:29 |
| `Nano/Expr/MachExpr.lean` | 56 | `computes_expr`:11, `ExprCorrect`:15, `ExprCorrectLoaded`:15, `correct_expr`:7, `correct_expr_loaded`:8 |
| `bridge/Bridge/Real/LamRegime.lean` | 51 | `lam_regime_ne`:14, `not_mem_piR`:11, `ne_of_stored_neg`:26 |
| `Nano/Expr/Eval.lean` | 50 | `evalX`:33, `evalB`:17 |
| `Nano/Base/V2/Lang.lean` | 48 | `tyOf`:37, `tyT`:11 |
| `Nano/Expr/DecSpec.lean` | 46 | `spineD`:3, `decTy`:8, `binS`:6, `vnP`:2, `piParts`:4, `stripL`:5, `decDef`:18 |
| `bridge/Bridge/Real/NanoDen.lean` | 45 | `any_def`:6, `any_thm`:6, `tabOk`:27, `thmsOk`:6 |
| `bridge/Bridge/Real/LamDemo.lean` | 43 | `rm_forallE`:4, `rm_app`:4, `rm_lam`:4, `bf_eqHead`:2, `stored_g`:18, `stored_ne`:11 |
| `Nano/Expr/Entry.lean` | 39 | `EntryCorrect`:11, `EntryCorrectLoaded`:11, `entry_correct`:8, `entry_correct_loaded`:9 |
| `bridge/Bridge/Real/EngineAdd.lean` | 33 | `tabOk_of`:12, `tabOk`:8, `eqsOk`:13 |
| `bridge/Bridge/Close/Prefix.lean` | 30 | `allSuf_cons`:8, `DF`:3, `df_mono`:4, `df_append`:10, `df_single`:2, `cnsts_spine`:3 |
| `bridge/Bridge/Gen/Infer.lean` | 29 | `dropPi`:5, `boolX`:1, `inferX`:23 |
| `bridge/Bridge/Real/Spine.lean` | 26 | `stored_spine`:14, `stored_den`:12 |
| `Nano/Expr/Chk.lean` | 26 | `decText`:2, `chkD`:2, `entryD`:11, `entryD_loaded`:11 |
| `bridge/Bridge/Close/PreludeX.lean` | 24 | `reflT`:1, `lamD`:1, `pcasesMkPf`:3, `nrecZeroPf`:1, `nrecSuccPf`:3, `deqStmt`:3, `deqPf`:2, `deceqPf`:1, `boolSepMotive`:4, `boolSepPf`:5 |
| `bridge/Bridge/GenMain.lean` | 24 | `general_frag`:24 |
| `bridge/Bridge/Gen/Prog.lean` | 21 | `lamFree`:5, `Norm`:2, `liftId`:2, `genProg`:12 |
| `bridge/Bridge/Real/NanoTiny.lean` | 19 | `srcM`:1, `nilX_eq`:1, `ev_nil`:17 |
| `bridge/Bridge/Real/TySubst.lean` | 19 | `substD_closed`:19 |
| `bridge/Bridge/Real/IndHeads.lean` | 17 | `indStored_of`:17 |
| `bridge/Bridge/Close/FullAux.lean` | 15 | `closeTab_mid`:1, `deqHeads_aux`:1, `thmOk_close`:7, `thmOk_parts`:6 |
| `bridge/Bridge/Close/FullWf.lean` | 14 | `ecl_lamV`:7, `ecl_piV`:7 |
| `bridge/Bridge/Close/PreNames.lean` | 11 | `preNameRoots`:1, `baseSufs`:1, `isBaseInst`:4, `preName`:5 |
| `bridge/Bridge/GenR.lean` | 10 | `evB_R`:6, `evL_R`:4 |
| `bridge/Bridge/Real/EngineLam.lean` | 7 | `Reg1`:7 |
| `bridge/Bridge/Close/Prelude.lean` | 5 | `dropNames`:2, `declName?`:3 |
| `bridge/Bridge/Close/NGood.lean` | 4 | `wfk_N`:4 |
| `bridge/Bridge/EvSkeleton.lean` | 4 | `D_app_inv`:4 |
| `Nano/Expr/ExprSpec.lean` | 3 | `emitProg`:3 |
| `Nano/Parser/ParRun.lean` | 2 | `runParse`:2 |
| `bridge/Bridge/Close/Stored.lean` | 1 | `trS_p`:1 |
| `Nano/Parser/ParInvFlatM.lean` | 1 | `bpush_eq`:1 |

### A4. Outside the Joint closure (REVIEW / DeepMind / gate-only modules): no textual reference anywhere in the repo (static, conservative); unverified (no Sail RV / DeepMind deps here): 330 declarations, 3049 lines

| file | lines | declarations (name:lines) |
|---|--:|---|
| `Nano/Base/V2/Sim.lean` | 245 | `sim_r`:46, `sim_i`:53, `sim_lbu`:20, `sim_sb`:31, `sim_br`:56, `sim_step`:30, `sim_star`:9 |
| `Nano/Base/Compiler/Arr.lean` | 233 | `varsOK7`:5, `movA`:2, `compA`:7, `compAF`:1, `wfA`:8, `RegOK`:2, `setVar`:6, `codeAt_out`:8, `disj_sub`:3, `addr_ok`:15, `code_two`:2, `code_loopA`:4, `len_loopA`:3, `avar_ne_rk0`:2, `execA_ok`:146, `compAF_ok`:19 |
| `bridge/Bridge/Close/FullG6.lean` | 206 | `wfk_liftE`:29, `ecl_liftE`:20, `wfk_apps`:6, `ecl_apps`:6, `wfk_bvarsE2`:9, `ecl_bvarsE2`:9, `wfk_PTe`:3, `ecl_PTe`:2, `wfk_caseBody`:18, `ecl_caseBody`:14, `wfk_cs_lam`:10, `wfk_cs_pi`:10, `wfk_cs_stmt`:23, `ecl_cs_lam`:8, `ecl_cs_pi`:7, `ecl_cs_stmt`:17, `cs_wf_all`:15 |
| `bridge/Bridge/Gen/InferN/Callees.lean` | 199 | `cOf_apps_sub_g`:3, `cOf_apps_sub_arg`:6, `spArgs_mem`:3, `fa2_of_mapM'`:17, `case_app'`:137, `inferN'`:33 |
| `Nano/Base/Riscv/Back/LinkL.lean` | 178 | `retires_of_step`:6, `steps_of_runs`:3, `ofBitVec_inj`:2, `obs_get`:2, `ofBitVec_ofNat`:1, `toUInt64_toNat`:2, `CompileCorrectRV`:19, `correctL`:13, `implements_of_compileL`:130 |
| `Nano/Run/ArmNatTm.lean` | 135 | `condV_lo`:1, `n_push`:29, `condV_hs`:1, `n_binMul`:20, `n_rd`:41, `n_ifHead`:16, `n_loopHead`:14, `n_loopDec`:13 |
| `Nano/Base/Riscv/Back/TopCore.lean` | 119 | `wordBytes_codeBytes`:3, `wordBytes_length`:4, `toNat_add_offset`:3, `readMemory_riscv`:19, `runs_of_steps`:3, `implements1_top`:87 |
| `bridge/Bridge/Close/FullG4.lean` | 112 | `wfk_eapps`:6, `wfk_bvarsE`:7, `wfk_bvarsE2`:7, `WSL`:2, `WSL_auxThm`:5, `WSL_casesThm`:14, `WSL_iteThms`:14, `auxEqs_WSL`:46, `auxEqs_wfk`:5, `wfk_of_thmOk`:6 |
| `Arm/apc/Apc/Mem8.lean` | 104 | `memM`:2, `memV_eq`:1, `ofNat_add'`:2, `pres_w8`:2, `okS_pres`:5, `memM_w8`:12, `memM_w8_ne`:6, `writeBytes_ok`:16, `write64_eq`:4, `bytes_at`:2, `read64_of`:17, `write64_ok`:9, `instrAt_pres`:4, `w64_code`:22 |
| `bridge/Bridge/Close/FullAuxLhs.lean` | 99 | `AuxLhs`:2, `auxLhs_auxThm`:13, `auxLhs_cases`:11, `auxLhs_ite`:5, `auxLhs_auxEqs`:46, `auxLhs_defEqs`:22 |
| `bridge/Bridge/Close/FullG1.lean` | 91 | `auxNameOf_eq_inv`:7, `auxForm_auxThm`:5, `auxForm_cases`:6, `auxForm_ite`:5, `auxForm_auxEqs`:46, `auxForm_defEqs`:22 |
| `Nano/Base/Riscv/Direct/MemModel.lean` | 86 | `readCells`:1, `bytesOf`:1, `get_insert_ne`:2, `readCells_insert_notMem`:4, `nodup_ne`:6, `readCells_insert_idx`:10, `layout_write`:8, `writeCells_get_notMem`:10, `readCells_writeCells_disj`:4, `writeCells_get_mem`:14, `readCells_writeCells`:6, `layout_writeAll`:8, `bytesAt_eq`:2, `storeBytes_eq`:2, `ok_regions`:5, `unchangedOutside_of`:3 |
| `Nano/Base/V2/Flat.lean` | 82 | `FlatPost`:3, `loop_len`:2, `flat_ok`:77 |
| `bridge/Bridge/Close/FullG2.lean` | 74 | `dedupRK_sub`:24, `defRecs_thmRK`:42, `genClose_thmRK`:8 |
| `Arm/apc/Apc/Mach.lean` | 72 | `dec_zero`:2, `dec_dbl`:2, `dec_inc`:2, `ev_zero`:4, `ev_inc`:4, `zero_ok`:4, `dbl_ok`:4, `inc_ok`:4, `gc_ok`:46 |
| `bridge/Bridge/Gen/DefShape.lean` | 67 | `lamX_eq_lamS`:3, `piX_tr`:8, `emitDef_shape`:33, `emitAllL_shape`:13, `emitAll_shape`:5, `emitXs_defShape`:5 |
| `Nano/Base/Compiler/Exp.lean` | 63 | `avar_inj`:1, `v4_val`:2, `toA`:5, `toA_denote`:6, `toA_depth`:4, `toA_varsOK`:7, `mgenE`:1, `mcompile`:1, `genE_ok`:13, `compile_ok`:23 |
| `Nano/Base/Compiler/Mem.lean` | 63 | `bytes_congr`:9, `bytes_upd_out`:3, `bytes_upd_in`:12, `get_of_bytes`:12, `length_bytes`:3, `getD_get`:3, `getD_set_self`:4, `map_set`:6, `getD_mem`:5, `pairwise_get`:6 |
| `Nano/Base/V2/Expr.lean` | 55 | `seq_ok`:17, `ld_slot`:13, `seg_succ`:9, `varC_ok`:16 |
| `Nano/Run/JArmBits.lean` | 54 | `flat_getD`:12, `e68_gen`:33, `e68_g40`:9 |
| `Nano/Base/Compiler/Frame.lean` | 50 | `wr_out`:8, `wr_in`:12, `bytes_getElem`:7, `bytes_wr_self`:6, `bytes_wr_out`:3, `length_le8`:2, `encF`:3, `codeF`:3, `codeF_append`:5, `codeF_one`:1 |
| `Nano/Expr/SelfSrc.lean` | 47 | `noMatch_CE`:1, `noNil_CE`:1, `len_CE`:1, `num_CE`:1, `pOf_C`:4, `SelfInE`:1, `sem_CE`:4, `self_computesE`:5, `SelfExpr`:7, `SelfExprLoaded`:8, `self_expr`:7, `self_expr_loaded`:7 |
| `bridge/Bridge/Real/GenLet.lean` | 46 | `substD_comp`:33, `conv_let`:13 |
| `bridge/Bridge/Close/FullG5.lean` | 44 | `thmRK_aux`:13, `lastArg_apps_snoc`:5, `thmRK_cases`:15, `thmRK_cases_fields`:11 |
| `bridge/Bridge/Close/Fold.lean` | 42 | `extAux`:3, `auxNames`:1, `aux_fold`:38 |
| `bridge/Bridge/Gen/LeanSrc.lean` | 42 | `leanLevel`:11, `levelsS`:2, `spineE`:3, `leanE`:12, `leanX`:10, `thmStmtS`:4 |
| `bridge/Bridge/Close/FullG3.lean` | 35 | `inhE_trS`:2, `consts_inhS`:24, `tyOk_inhS`:9 |
| `Nano/Base/Riscv/Steps/GenMem.lean` | 32 | `step_lb`:4, `step_lh`:5, `step_lhu`:5, `step_lw`:5, `step_lwu`:5, `step_sh`:4, `step_sw`:4 |
| `Nano/Expr/EvalEmit.lean` | 24 | `const_case_nt`:3, `ite_eq_case`:4, `ite_lt_case`:4, `bget_case`:4, `bpush_case`:4, `rd_case`:5 |
| `Nano/Run/JArmView.lean` | 23 | `acode`:23 |
| `Arm/apc/Apc/Sym.lean` | 20 | `dec_blsym`:5, `bcW_K`:5, `bcW_imm`:3, `dec_bcsym`:7 |
| `Nano/Base/Compiler/Logic.lean` | 20 | `next_zero`:2, `next_jmp`:2, `runsTo_loop`:11, `runsTo_while`:5 |
| `Nano/Base/Riscv/Steps/GenALU.lean` | 18 | `step_sra`:2, `step_slt`:2, `step_andi`:2, `step_ori`:2, `step_xori`:2, `step_slti`:2, `step_sltiu`:2, `step_srai`:2, `step_lui`:2 |
| `bridge/Bridge/Gen/General.lean` | 18 | `general_gen`:18 |
| `Nano/Run/JArmBitsL4b.lean` | 16 | `jab_l1_words`:6, `jab_l1_len`:6, `jab_l6_bytes`:4 |
| `Arm/apc/Apc/Agree.lean` | 14 | `agree_add`:1, `agree_sub`:1, `agree_subs`:1, `agree_and`:1, `agree_orr`:1, `agree_eor`:1, `agree_lslv`:1, `agree_lsrv`:1, `agree_asrv`:1, `agree_csel`:1, `agree_csinc`:1, `agree_movz`:1, `agree_addimm`:1, `agree_subsimm`:1 |
| `Nano/Expr/CExprTop.lean` | 14 | `self_expr_C`:14 |
| `Nano/Expr/CExpr.lean` | 13 | `oC_nodup`:3, `mainC'`:2, `mainC`:4, `C_expr`:4 |
| `Nano/Run/NatImgLaws.lean` | 13 | `at_le`:3, `rets_ge`:10 |
| `bridge/Bridge/Real/DecodeL.lean` | 13 | `decodeL`:6, `decodeL_encL`:5, `encL_inj`:2 |
| `Nano/Run/NdTop2.lean` | 12 | `dD_len`:2, `dD_get`:4, `h251_dA`:6 |
| `bridge/Bridge/Close/FullMono.lean` | 12 | `thmOk_mono`:5, `fragThms_ok_ge`:7 |
| `Nano/Codegen/GenArm.lean` | 11 | `a_4`:1, `a_5`:1, `a_6`:1, `a_7`:1, `a_8`:1, `a_12`:1, `a_13`:1, `a_14`:1, `a_22`:1, `a_28`:1, `a_29`:1 |
| `Nano/Run/ArmTarget.lean` | 11 | `blk_jal0`:11 |
| `Nano/Run/EVSComp.lean` | 11 | `toEVHS`:11 |
| `Nano/Run/NdFs.lean` | 11 | `wdT_fs`:11 |
| `Nano/Base/Riscv/Steps/GenMul.lean` | 10 | `step_div`:2, `step_div0`:6, `step_rem`:2 |
| `Nano/Expr/EntryC.lean` | 10 | `namesOK_C`:7, `slice_C`:3 |
| `Nano/Run/Target.lean` | 10 | `sim_star`:10 |
| `bridge/Bridge/Gen/KChunk.lean` | 9 | `RangesFlat`:4, `ranges_flat`:5 |
| `Nano/Run/ArmRA.lean` | 8 | `alu_V`:8 |
| `Arm/apc/Blocks/ExprDM.lean` | 6 | `expr_armDM`:2, `self_expr_armDM`:2, `entry_armDM`:2 |
| `Nano/Base/Riscv/Steps/GenBranch.lean` | 6 | `slt_iff`:1, `ult_iff`:1, `bge_t`:2, `bge_n`:2 |
| `Nano/Base/Compiler/Iface.lean` | 5 | `dite_neg'`:5 |
| `Nano/Expr/CNat.lean` | 5 | `ksC`:1, `wsC`:1, `natC_ok`:1, `emitC_spec`:2 |
| `Nano/Expr/EvalLeaf.lean` | 5 | `eval_lit_nt`:3, `eval_bv`:2 |
| `Nano/Expr/CLeanExpr.lean` | 3 | `C_lean_expr`:3 |
| `Nano/Expr/RvExpr.lean` | 3 | `expr_rv`:1, `self_expr_rv`:1, `entry_rv`:1 |
| `Nano/Run/SignedCmp.lean` | 3 | `bias_lt_iff_slt`:3 |
| `Nano/Base/Riscv/Steps/GenTac.lean` | 2 | `xval_ins`:2 |
| `Nano/Run/NatA/Start.lean` | 2 | `wrS_ne`:2 |
| `bridge/Bridge/Close/FullNames.lean` | 2 | `builtins_eq`:1, `instDecidableEqBool_reserved`:1 |
| `bridge/Bridge/Gen/Demo.lean` | 2 | `progOk_arith`:1, `progOk_loop`:1 |
| `bridge/Bridge/Gen/DemoFrag.lean` | 2 | `progOk_frag1`:1, `sigFlat_frag1`:1 |
| `Arm/apc/Blocks/ArmDM.lean` | 1 | `XAt`:1 |
| `Arm/apc/Blocks/KAddi.lean` | 1 | `toBV_ofNat`:1 |
| `Arm/apc/Blocks/KMem.lean` | 1 | `wr_wk`:1 |
| `Nano/Main/TopOn.lean` | 1 | `compileOn_gen`:1 |
| `Nano/Run/ArmEnc.lean` | 1 | `sampleHex`:1 |
| `Nano/Run/NdWidthB.lean` | 1 | `ofNat_toNat'`:1 |
| `Nano/Run/TmGood.lean` | 1 | `lst_good`:1 |
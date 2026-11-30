# FullOk — SHARED TARGET (keep_round1_fullok)

Maintained by FULLOK-LEAD. Owners push to their own branch (merged with origin/keep_round1_fullok) and report
sha + theorem names; FULLOK-LEAD merges. Updated 2026-11-30 ~09:30Z.

Goal: `sufOften_emitXs : emitXs src = .ok o → Close.SufOften o`. `o' := renameProg o`.
`Ev2 P := ∃ kf0, ∀ kf ≥ kf0, ∃ K0, ∀ K ≥ K0, P K kf`. FullOk / KindOk / LpOk / Ev2 are FROZEN (EXPR-1).

## STATUS: CLOSED (2026-11-30 ~09:40Z)

`Bridge.Close.sufOften_emitXs (h : emitXs src = .ok o) : SufOften o` — no hypotheses, module Bridge.Close.FullLpMain
(also `lpSlice_emitXs`, `progCkE_emitXs`). Chain: itSlice / aux_slice / cs_slice / pdSlice_emitXs / lpSlice_emitXs
→ FullOkMain.fullOkEv_emitXs → sufOften_emitXs.
Hand-off sha to INTEGRATOR: keep_round1_fullok-green-final @47b0ea28 (CLOSE-PORT) = keep_round1_final-green-f
@0a0f633a/@5eeff1fb + keep_round1_fullok @c9f41789; BridgeReal (813 jobs) + Main Joint (958 jobs) green, std axioms.
Remaining (INTEGRATOR): drop hsuf from nano_close & co, clean 5-step check.
Wind-down 2026-11-30 ~10:22Z: coordinator reports final green = 5d2cffd6, all checks passing (not re-verified by
FULLOK-LEAD). FULLOK-LEAD built keep_round1_fullok @c9f41789 standalone: BridgeReal 813 jobs, std axioms, no sorry.
Stale staging branches (superseded, safe to ignore): keep_round1_fullok-stage1, keep_round1_fullok-stage3.

## Slices (4 of 5 closed)

| slice | theorem | owner | where | status |
|---|---|---|---|---|
| it  | `itSlice o'` (Close/FullOkEv) | EXPR-1 | fullok | DONE |
| aux | `aux_slice h` (Close/FullPEv) | CLOSE-PORT | fullok @427da431 | DONE |
| cs  | `cs_slice h` (Close/FullPEv) | CLOSE-PORT | fullok @427da431 | DONE |
| pd  | `pdSlice_emitXs h` (Close/PdNok) | ENTRY-SRC | fullok @427da431 | DONE |
| lp  | `lpSlice_emitXs h` (Close/FullLpMain) | ALT-C | fullok @c9f41789 | DONE |
| glue | `fullOkEv_emitXs h hlp : Ev2 FullOk` (Close/FullOkMain) | EXPR-1 | fullok @427da431 | DONE (hlp = lp slice) |

## lp slice — assembled (updated ~09:35Z)

`lpOk_emitXs2` (Close/FullLpAll2, ALT-C @63ff65e7, now on this branch) leaves only:

| hypothesis | discharged by | status |
|---|---|---|
| hprog | `Gen.ProgMono.emitXs_ren_prog_ge h` (GEN-FACTS) | on this branch |
| hself | `emitXs_loop_selfOk'` (GEN-FACTS, Close/LoopParser), via LoopCtx | glue: ALT-C, inside `lpSlice_emitXs` |
| hkS | `lp_hkS hc` (CLOSE-PORT, Close/FullLpKS) | on this branch |

CANCELLED (do not merge): GEN-FACTS LoopArms / LoopAuxIte, CLOSE-B close-b-fullT / fullT2 FullLpT*, ALT-A
lpOk_emitXs_ge and hdBs_full, ENTRY-SRC lp-ann, PROGCK-ALT-B FullLpA / AuxIte.

## Remaining chain

| step | owner | status |
|---|---|---|
| `lpSlice_emitXs h` (Close/FullLpMain) | ALT-C | DONE (@405e9aa7, merged) |
| `Bridge.Close.sufOften_emitXs h : SufOften o`, module Bridge.Close.FullLpMain (BridgeReal root); also `progCkE_emitXs` | ALT-C | DONE (@405e9aa7, merged; ENTRY-SRC SufOftenEmit cancelled) |
| merge onto keep_round1_final-green-f @0a0f633a, BridgeReal + Main `lake build Joint` | CLOSE-PORT (keep_round1_fullok-green-trial; @fef62af0 already = green 802b8dde + this branch's content, green) | repeat for final sha |
| drop hsuf from nano_close, clean 5-step check | INTEGRATOR | waits on sha |

Build status of this branch: verified by CLOSE-PORT as part of green-trial @fef62af0 (BridgeReal 811 jobs + Joint);
standalone BridgeReal run by FULLOK-LEAD in progress.

## Conventions settled

- AUTHORITATIVE renames: Close/Hd.lean `lfree_*` (pd3; ALT-C's `lf_*_Hd` dropped). NGood: `lfE_*` (CLOSE-PORT). NokComplete keeps its own `lf_*`.
- `closeName_root`: FullAux keeps the name; Close/Names has `closeName_root_Names`.
- Two files named Close/FullLpT.lean existed (ALT-C canonical; CLOSE-B's to be renamed FullLpTB.lean).
- `RK.isLp` is defined only in Close/Prefix; Close/Avoid.lean = green's version (imports Prefix).
- ItClosed.allCE, RecNodup.closeName_isAtR, Avoid `LpOkA` (ALT-C). FullPAuxTab: version from hks @98d84b08.
- green: CLOSE-PORT's FullAux.lean is FullAuxStep.lean.

# FullOk assembly (EXPR-1) — obligation map

Target: `fullOk_emitXs : emitXs src = .ok o → ∃ K kf, FullOk K kf (renameProg o)`. Write `o' := renameProg o`,
`ph := progHeadsF kf o'`, `tabF := closeTab ph = midTab deqHeads ph` (Gen/MidTab, definitional).
Branch `keep_round1_fullok` = close-port 635488f4 + pathnames 0732d67a + gen-facts + nok-complete (lakefile roots unioned).

Shared input: `progOnlyB K kf o'` (`ProgAll.progOnly_names` on `o'`; NamesOk via `namesOk_ren`; progOkB / sigFlatB /
main+reserved sigs of `o'`: GEN-FACTS RenProg). Then `progOnly_mid` (D = deqHeads) gives at `tabF`:
`kbOkB tabF (fragThms kf o')` and `∀ t ∈ fragThms kf o', t.ok tabF fragEqs K`.

| kind | conjunct | source | status |
|---|---|---|---|
| aux t k | `Ts.all (sc 0)`, `tyOk S (sort u)`, `tyOk rhs S` | `Thm.ok` at tabF via `progOnly_mid` (t ∈ allEqs ⊆ fragThms) | available |
| aux | `lhs == apps (const k) (bvarsE |Ts|)` | aux eqs are `auxThm k …` (GenNames AN/auxThm structure) | open, structural (mine) |
| aux | Ts `wfk 0` / `sortTyB`, `wfk S`, `wfk (lamV Ts rhs)`, `wfk stmt`, `ecl …` | GEN-FACTS NGood `auxEqs_good` (ecl/letFree/wfk); sortTyB from tyOk Ts (sort) | GEN-FACTS lemmas; glue open |
| aux | `fragEqs` noC k / t.n; `k, t.n ∉ {False, Eq}`; `tabF Eq` arity 1 | closeName k (renamed: under `nanoProg.`) + decide on fragEqs / fragPre | open, decide-level |
| cs | prod heads in tabF; name side conds | decide on fragPre / closeName | open, decide-level |
| cs | `tyOk A/B (sort)`, `tyOk a0 A`, `tyOk b0 B` (inhE witnesses) | ItTab `infer_trS`/`shT_ok` style on shapes | open |
| cs | `tyOk (envTs++[A,B]).rev S / rhs` | `Thm.ok` of the pair eq (Ts = envTs ++ [A,B]) via `progOnly_mid` | available |
| cs | wfk / ecl / lf rhs / sc 0 S | GEN-FACTS NGood | glue open |
| pd | `nok` | NOK-COMPLETE `nok_complete'`/`nokN` with `annOk` (Gen/Ann `emitXs_ann`) and `DdAll` (Gen/DdAll `emitXs_dd` + Sub induction) | NOK-COMPLETE; inputs available |
| pd | `deqB tabF` | ItTab `deqB_tab` | available (tabB form: check L) |
| pd | auxRecs in tab with empty ps, in L0 | auxHead / `fragTab_aux` (AuxTab) + genClose membership | open (mine) |
| pd | `tyOk (ps.rev) (N n 0 ps.rev b) (trS res)` | InferN `inferN` + `defTab_names` + `fragTab_aux` (DefEqsOk: the def eq's Thm.ok has lhs/rhs at the same type) | available via def eq's Thm.ok |
| pd | `tyOk (trS s) sort` | ItTab `trS_tab` | available |
| pd | wfk / ecl (tr b, piV, pdStmt), noC | GEN-FACTS NGood `wfk_N`, `ecl_tr` | glue open |
| it s | `itB` | GEN-FACTS ItTab `itB_tab` (at `tabB (closeTab ph) L`; FullOk reads `closeTab ph` = tabB with L = []?) | available modulo tabB/closeTab |
| lp | `lpB` | z-part: as pd at the group table A; s-part; noC: GEN-FACTS LoopNoC (`emitXs_allC_nmOk`, selfOk given nsc = `Gen/Calls.emitXs_calls`) | open |
| lp | `LpAv` | `N_cnsts`/`nokTs_cnsts` (GEN-FACTS) | open |

## Done on keep_round1_fullok (EXPR-1)
- `Close/FullAux`: `thmOk_close` (every program eq `ok` at closeTab from progOnlyB), `thmOk_parts` (sc / tyOk S / tyOk rhs),
  `renN_renS`, `renameProg_names`, `namesOk_renameProg`, `deqHeads_ren`.
- `Close/FullAuxLhs`: `auxLhs_defEqs` (non-pair aux eqs: `lhs = apps (const k) (bvarsE |Ts|)`).
- `Close/FullSide`: `fragEqs_noCN` (closeName n → fragEqs.all noC n), `closeTab_eqName`, `closeTab_prod`, `closeTab_pre`.
- `Close/FullIt`: `itB_full` (the `.it` kind at closeTab).

## Structural lemmas for the aux/cs slices (EXPR-1, on this branch)
- FullG1 `auxForm_defEqs`: aux eqs are `auxThm`/`casesThm`; `AuxForm.u` (u = L1, so lcl), `AuxForm.Ts`/`AuxForm.S` (trS shapes).
- FullG2 `genClose_thmRK`: an aux/cs record of genClose comes from `t ∈ allEqs` via `thmRK`.
- FullG3 `tyOk_inhS`, `inhE_trS`, `shOfE_trS`: cs witnesses typed at closeTab.
- FullG4 `auxEqs_WSL`, `wfk_of_thmOk` (rhs/lhs/S/Ts wfk from Thm.ok's sc).
- FullG5 `thmRK_aux`, `thmRK_cases`, `thmRK_cases_fields`: record fields.
- FullG6 `cs_wf_all` (+ parts): wfk/ecl of the cs lamV/piV/csStmt from components.
- Earlier: FullAuxK `auxStepB_of`; FullTy `sortTy_trS`, `deqB_full`; FullSide; FullWf; FullAux `thmOk_close`.

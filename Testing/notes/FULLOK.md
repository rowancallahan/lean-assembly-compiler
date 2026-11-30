# FullOk — SHARED TARGET (keep_round1_fullok; Close/FullOkEv.lean)

For `emitXs src = .ok o`, `o' := renameProg o`, each owner proves ONE slice (all in `Bridge.Close`):

| slice | statement | owner | status |
|---|---|---|---|
| aux | `Ev2 fun K kf => KindOk K kf o' RK.isAux` | CLOSE-PORT (from `auxStepB_of`, Close/FullAuxK) | open |
| cs  | `Ev2 fun K kf => KindOk K kf o' RK.isCs`  | CLOSE-PORT | open |
| pd  | `Ev2 fun K kf => KindOk K kf o' RK.isPd`  | ALT-A (ENTRY-SRC: hty, haux) | open |
| it  | `itSlice o'` | EXPR-1 | DONE |
| lp  | `Ev2 fun K kf => LpOk K kf o'` | ALT-C | open |

`Ev2 P := ∃ kf0, ∀ kf ≥ kf0, ∃ K0, ∀ K ≥ K0, P K kf`. `fullOkEv_of_kinds` gives `Ev2 fun K kf => FullOk K kf o'`
(EXPR-1, DONE). With DFOrder at those fuels this yields `SufOften o` (ALT-C: `allSuf_of_order`).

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

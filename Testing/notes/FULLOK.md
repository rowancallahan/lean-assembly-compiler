# FullOk — SHARED TARGET (keep_round1_fullok; Close/FullOkEv.lean)

Maintained by FULLOK-LEAD (merges into keep_round1_fullok go through FULLOK-LEAD; owners push to their own branch,
merged with origin/keep_round1_fullok, and report sha + theorem names). Updated 2026-11-30.

Goal: `sufOften_emitXs : emitXs src = .ok o → Close.SufOften o` (ALT-C), from
`Ev2 fun K kf => FullOk K kf (renameProg o)` (`fullOkEv_of_kinds`, EXPR-1, DONE). `o' := renameProg o`.
`Ev2 P := ∃ kf0, ∀ kf ≥ kf0, ∃ K0, ∀ K ≥ K0, P K kf`. Statements FullOk / KindOk / LpOk / Ev2 are FROZEN.

## Slices

| slice | statement | owner | branch @ sha | status | open inputs |
|---|---|---|---|---|---|
| it  | `itSlice o'` | EXPR-1 | keep_round1_fullok @1c77819 | DONE | — |
| aux | `Ev2 fun K kf => KindOk K kf o' RK.isAux` | CLOSE-PORT | keep_round1_fullok-auxcs @bd74dab | `auxcs_full` proved; Ev2 restatement open | ENTRY-SRC `ProgCkFacts.emitXs_progCk_facts_ev` |
| cs  | `Ev2 fun K kf => KindOk K kf o' RK.isCs`  | CLOSE-PORT | same | same | same |
| pd  | `Ev2 fun K kf => KindOk K kf o' RK.isPd`  | ALT-A (slice) + ENTRY-SRC (`Ev2 PdNokTy`) | keep_round1_fullok-pd2 @ee1c73c (`pdSlice_emit`), keep_round1_fullok-pd3 @183cae6 (`emitXs_pdNokTy_of`, `pdSlice_of`) | proved modulo entryAnn of o' | GEN-FACTS `emitXs_ann_ren` (@b833b85, landed) — last step: one owner TBD |
| lp  | `Ev2 fun K kf => LpOk K kf o'` | ALT-C | keep_round1_progck-alt-c-fullok @b6e5560 | `lpOk_emitXs` proved from LpParts groups | see below |

## lp groups (ALT-C `LpParts`, Close/FullLp*)

| group | status | input | owner of input |
|---|---|---|---|
| N, H, S, A | proved (FullLpN/H/S/A) | — | — |
| C | open | `emitXs_loop_selfOk'` (keep_round1_gen-facts @84c1829) merged into fullok | FULLOK-LEAD (merge) |
| T | FullLpT proved from annOk / DdAll / AuxIte of the renamed arms | those three on the renamed loop arms, kf ≥ kf0 | GEN-FACTS |
| K | `lpPartsK_full` proved from hkS, hdBs, hsA, hcl; hsA/hcl proved (FullLpK2) | `hkS` (kindB at lpT of the succ arm's aux records, large K) | CLOSE-PORT (assigned; corollary of aux_full/cs_full) |
| K |  | `hdBs` (hdB (lpT o kf) on the heads of lpSAux records) | ALT-A asked; fallback CLOSE-PORT / CLOSE-B |
| — | `hprog : ∃ kf0, ∀ kf ≥ kf0, progOkB kf o'` | ENTRY-SRC progCk facts | ENTRY-SRC |

Open statement issue: `lpOk_emitXs`'s `hparts` is `∀ kf`, inputs hold for `kf ≥ kf0` only (ALT-C to restrict).

## Merge queue into keep_round1_fullok

1. keep_round1_progck-alt-c-fullok (ff) + keep_round1_gen-facts (lakefile roots unioned) — building.
2. keep_round1_fullok-pd3 (contains nok-complete, pd-inputs).
3. keep_round1_fullok-auxcs once it carries the Ev2 form.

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

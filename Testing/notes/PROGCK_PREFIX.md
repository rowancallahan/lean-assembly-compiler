# PROGCK-ALT-B: removing the prefix tables from ProgCk (Close/Prefix.lean, Close/ProgCkSplit.lean)

Branch `keep_round1_progck-alt-b-pn`, based on `keep_round1_close-port` @e6b6710 (position names `N d i Γ x`).
Both files compile (std axioms, no sorry) and are BridgeReal roots.

## What it gives
`ProgCk`'s `allSuf` conjunct checks each record at the table WITHOUT the names of the records after it. The generic
typing lemmas (`inferN`) are stated at the FULL program table. `progCk_of` / `progCkN_of` (ProgCkSplit.lean):

    ProgCk' K kf o = true → FullOk K kf o → DFOrder kf o → ProgCk K kf o = true

* `ProgCk'` = `ProgCk` minus `allSuf` (all other conjuncts unchanged, same order).
* `FullOk`: non-loop records pass `kindB` at `closeTab (progHeadsF kf o)`; loop groups pass `lpB` there and read
  nothing (`LpAv`) of the names of the records AFTER the group (`LpFull`).
* `DFOrder`: `∃ ext, DF ext (RK.reads (sigOf o) kf) (gNames ∘ toG) (genClose kf o) ∧ ext off recNames`.
  `RK.reads` is everything `kindB` reads of the table; `.lp` reads `[]` (its own check is `LpFull`).

## Prefix.lean contents
* restriction: `infer_ag`/`chkArgs_ag`/`tyOk_ag`/`sortTyB_ag` (infer reads the table only at spine heads),
  `nok_ag` (via `nokTs`, the terms `nok` infers), `auxStepB_ag`, `csB_ag`, `pdB_ag`, `itB_ag`, `kindB_ag` (`RK.Av`),
  `lpB_ag` (`LpAv`), `auxInB_ag`, `hdB_ag`, `allSufK_ag`.
* `allSuf_of_full`, `allSuf_of_df`, `allSuf_of_order`, `lpAt_of_full`.
* DF kit: `DF`, `df_mono`, `df_append`, `df_suffix`, `df_dedupRK` (dedupRK keeps DF, given a read record name is
  that record's key), `off_suffix`.
* read bounds (for the order proof): `N_cnsts` (constants of `N d i Γ x` are user consts, `fixedN`, or aux names at
  positions in `[i, i + size x)`, no shapes needed), `nokTs_cnsts` (same for `nok`'s terms), `infer_heads` /
  `tyOk_heads` (a typed term has a table head for each constant), `RK.av_of_reads`, `cnsts`/`avoidC` links.

## Merging notes (CLOSE-PORT / CLOSE-B)
* Additive only: no existing file changed except `bridge/lakefile.toml` (two roots after `Bridge.Close.LoopGroup`).
* `nokTs` mirrors the ported `nok` pattern by pattern; its equation lemmas `nokTs.eq_7/8/9` must keep the numbering
  of `nok.eq_7/8/9` / `N.eq_7/8/9`. If `nok`'s patterns change (e.g. a new node kind), update `nokTs`, `nok_ag`,
  `nokTs_cnsts` and `N_cnsts` the same way.
* `pdB_ag` uses `iterate 11 congr 1` to reach the `auxRecs … .all` conjunct of `pdB`: if conjuncts are added before
  it, adjust the count (the error shows as a non-closing `congr`).
* `RK.Av`/`RK.reads`/`kindB_ag` match on every `RK` constructor; a new kind needs a case (`.lp` is `True`/`[]`).
* `lpB_ag` rewrites `lpB`'s conjuncts in order (`rw [...]`); a change to `lpB` needs the list updated.
* The `close-b` (hash-name) version is on `keep_round1_progck-alt-b` @aae7f97 and is superseded.

## Remaining for a ProgCk-free theorem
* `DFOrder` for every accepted program: ALT-C's (c), from `N_cnsts`/`nokTs_cnsts` + "position in subtree ⇒ record
  earlier in `auxEqs.reverse`" + no forward calls + `df_dedupRK`.
* `FullOk` for every accepted program: EXPR-1's full-table typing (`inferN`) per kind, plus `LpAv` for loops from
  `N_cnsts`/`nokTs_cnsts` (all reads of a loop group are its own names, earlier records, or prelude names).
* `ProgCk'`: the remaining conjuncts, as before (EXPR-1).

## Route-agnostic wiring
`progCk_of_allSuf` / `progCkN_of_allSuf`: `ProgCk'` + ANY proof of the `allSuf` conjunct (this file's `allSuf_of_order`, or ALT-C's `allSuf_prog`, Close/Avoid.lean) give `ProgCk` / `ProgCkN`.

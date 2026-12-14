**PINNED SOURCES.** `Tiny*.lean` and `genl/*.lean` are the source of a pinned export (`TinyG.lean` → `tinyg.ndjson`,
sha256 `EXP_TINYG` in `check_prelude.sh`; the others → their committed `.ndjson`). Any edit, including renames (e.g. of
deprecated lemma names inside proofs), requires re-export and re-pin. Do not include these files in tree-wide cleanups.
Gate: `Testing/scripts/main_checks.sh` steps `prelude` and `prelude_reexport` (`REEXPORT=1 check_prelude.sh`).

# DENOTES-3 acceptance runs (real con-leche @3b37939, Lean 4.35.0-rc3)
* `TinyExp.lean`: program `f x = x + 1` + the theorems the bridge reads (f_eq, f_body, add_one, outParam_eq).
* `tiny.ndjson`: `lean4export TinyExp -- f f_eq f_body add_one outParam_eq g g_eq` (lean4export v4.35.0-rc3).
* `con-leche tiny.ndjson` → `accepted 29 declarations (--verified) (after adding g, g_eq)`.
* `CheckTiny.lean` (REMOVED with the bridge demo layer, proofclean D2: Testing/notes/ARCHIVE.md; was run from `bridge/` with `lake env lean ../Testing/denotes_real/CheckTiny.lean`):
  every record `Real.Tiny.tiny_model` / `Real.AddOne.addOne_model` assume is in the parsed stream EXACTLY
  (kind, name, level params, declared type); `Cached.checkDecls .verified natOpPinSets (preparePrelude ..)` = ok;
  `natLitSupported env = true`.  These are `#eval` checks, not kernel proofs.

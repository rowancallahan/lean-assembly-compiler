# bridge/Bridge/Close — the checker-free close

The headline's model side: con-leche runs ONCE, on the fixed prelude (`Prelude.lean`, `PreludeX.lean`; checked by
`Testing/denotes_real/check_prelude.sh`), and every program's records extend that env without a checker run.

* Entry points: `Final.lean` (`close_prog`, `close_frag`, `PreludeOk`, `envClose`), used by `Main/Joint.lean`;
  `ProgCkEmit.lean` / `ProgCkSuf.lean` / `FullLpMain.lean` (the program check holds for every `emitXs`-accepted program).
* The env: `Gen.lean` (`genClose`, `groupsOf`, `PreOk`, `ProgCkN`), `Rename.lean` (`renameProg`, namespace `nanoProg`),
  `Extend`, `Stores`, `Stored`, `Heads`, `Names`, `Orig`.
* Shared small facts (one copy each): `Common.lean` (names, constants of a term, argument spines, `itRK`, `closeTab`,
  the dedup fold); the renaming's own facts are in `../Common/Ren.lean`.
* Semantics: `Step`/`StepB`/`Phi`/`Typed`/`LamTy`/`Inst`/`Lift` (denotation of records), `Ite`, `Loop*` (fuel loops),
  `Sep.lean` (distinct byte lists denote distinct values).
* FullOk (checks hold at all large fuels): `Full*.lean` (`FullOkMain`, `FullLp*` loop slice, `FullP*`),
  `NokComplete`, `Pd*`, `Avoid*`, `Prefix`, `ProgCkSplit`.

Kind: proof (the generator and checker definitions exist for the proof; nothing here runs in the compiler), except
`Rename.lean` (`renameProg`) and the `PreludeOk` / `envClose` definitions in `Final.lean` / `Gen.lean`, spec definitions of the headline.

| kind | files | lines |
|---|--:|--:|
| spec | 1 | 207 |
| proof | 109 | 21,513 |
| total | 110 | 21,720 |

Lines are `wc -l` over the `*.lean` files of this folder (spec = `Rename.lean`).

Tags in file headers (`CLOSE-B`, `CLOSE-B-ITE`, `CLOSE-B-LOOPS`, `CLOSE-PORT`, `PROGCK-ALT-A/B/C`, `GEN-FACTS`,
`EXPR-1`, `G5`, `INTEGRATOR`) name the work lane that wrote the file. They carry no technical meaning. The lanes'
notes are in `Testing/notes/archive/` (`CLOSE_B.md`, `CLOSE_B_ITE.md`, `CLOSE_B_LOOPS.md`, `CLOSE_PORT.md`,
`PROGCK_PREFIX.md` for ALT-B, `FULLOK.md` and `FINAL_STATUS.md` for the others, `G5_DESIGN.md`).

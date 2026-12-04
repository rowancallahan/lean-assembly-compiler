# bridge/Bridge/Close — the checker-free close

The headline's model side: con-leche runs ONCE, on the fixed prelude (`Prelude.lean`, `PreludeX.lean`; checked by
`Testing/denotes_real/check_prelude.sh`), and every program's records extend that env without a checker run.

* Entry points: `Final.lean` (`close_prog`, `close_frag`, `PreludeOk`, `envClose`), used by `Main/Joint.lean`;
  `ProgCkEmit.lean` / `ProgCkSuf.lean` / `FullLpMain.lean` (the program check holds for every `emitXs`-accepted program).
* The env: `Gen.lean` (`genClose`, `groupsOf`, `PreOk`, `ProgCkN`), `Rename.lean` (`renameProg`, namespace `nanoProg`),
  `Extend`, `Stores`, `Stored`, `Heads`, `Names`, `Orig`.
* Semantics: `Step`/`StepB`/`Phi`/`Typed`/`LamTy`/`Inst`/`Lift` (denotation of records), `Ite`, `Loop*` (fuel loops),
  `Sep.lean` (distinct byte lists denote distinct values).
* FullOk (checks hold at all large fuels): `Full*.lean` (`FullOkMain`, `FullLp*` loop slice, `FullP*`, `FullG1..6`),
  `NokComplete`, `Pd*`, `Avoid*`, `Prefix`, `ProgCkSplit`.
* Demos: `Demo`, `LoopDemo`.

Kind: proof (the generator and checker definitions exist for the proof; nothing here runs in the compiler), except
`Rename.lean` (`renameProg`) and the `PreludeOk` / `envClose` definitions in `Final.lean` / `Gen.lean`, spec definitions of the headline.

| kind | files | lines |
|---|--:|--:|
| spec | 1 | 207 |
| proof | 123 | 23,897 |
| total | 124 | 24,104 |

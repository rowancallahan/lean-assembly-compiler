# SEPARATION — distinct byte lists denote distinct values (overnight lane, PROGCK-ALT-A)

Owner-approved fix (c) of REVIEW.md §Degenerate models. Branch: `keep_round1_decode` (green @802b8dd + DecodeL),
rebased onto INTEGRATOR's final green when it is posted.

## Goal

`encL_sep : Denotes M.cval env φ ρ (encL b) Y → Denotes M.cval env φ ρ (encL b') Y → b = b'` for the model of the
emitted program, exposed on `EmittedModel` so the headline can say `v` is THE byte list whose encoding denotes what
main denotes.

## Plan

1. **Prelude**: add `bool_sep : (false = true) → False` to `Close.preludeX` (proof: `Eq.rec` with the motive
   `fun b _ => Bool.rec True False b`… applied to `True.intro`; all constants are in tinyg's closure) and a
   `preThmB pre (nm "bool_sep") boolSepStmt` conjunct to `PreOk`. tinyg.ndjson does NOT change (preludeX is appended
   Lean-side in `closePre`), so its sha256 stays; `check_prelude.sh` must be rerun because `closePre`/`PreOk` change.
2. **Semantic core** (bridge, new file `Bridge/Close/Sep.lean`):
   * `plug`: a binder-free context (apps over consts/literals) with one hole; `Denotes` of a plugged term depends
     only on the hole's denotation (induction, `Denotes` inversion on `app`).
   * `bool_ne`: with `bool_sep` stored, `⟦Bool.false⟧ ≠ ⟦Bool.true⟧` (`mem` puts its proof in
     `piR _ ⟦false = true⟧ (fun _ => ⟦False⟧)`; `eq_equality` makes the domain `eqv x x`, inhabited; `false_empty`
     makes the codomain `∅`; `app_mem_piR`).
   * `lit_sep`: `⟦lit m⟧ = ⟦lit n⟧ → m = n` via the context `Nat.beq · (lit n)` and `GenIte.conv_natBeq`.
   * `encL_sep`: lengths via the context `lenN ·` and `GenLenN.conv_lenN`; contents via the context
     `ite (rd · (u64 i) == u64 p) 1 0` at shape `nat`, `GenRd.conv_rdG` and `GenIte.conv_iteBeq`.
   All equalities come from `Conv` + `conv_sound` at the frag table (`closeTab`, `Gen.fragEqs`, `Gen.fragThms`), the
   context `close_frag` already builds.
3. **Expose**: one more conjunct of `close_frag`/`close_prog`, a field `sep` of `EmittedModel`, and the
   "NOT stated" docstring line replaced.

## Progress

* (setup) plan written; prelude names checked in tinyg.ndjson: `Bool.rec`, `Bool.casesOn`, `Eq.rec`, `True`,
  `True.intro`, `False` present. Conv lemmas located: `conv_lenN`, `conv_rdG`, `conv_natBeq`, `conv_iteBeq`;
  set-model lemmas: `app_mem_piR`, `Model.false_empty`, `Model.eq_equality`.
* **Step 1 done.**
  * `Close.preludeX` gains `bool_sep : (false = true) → False`, with
    proof `fun h => @Eq.rec.{0,1} Bool false (fun b _ => Bool.rec.{1} True False b) True.intro true h`
    (`boolSepStmt`/`boolSepPf`, Bridge/Close/PreludeX.lean).
  * `PreOk` gains `preThmB pre (nm "bool_sep") boolSepStmt`.
  * #eval checks (NOT proofs, 2026-11-30):
    - AccPreludeX accepts 2837 constants (was 2836).
    - A variant with `True`/`False` swapped in the motive is REJECTED.
    - CheckPrelude.lean (second-opinion-v2's) on `closePre`: `PreOk = true`, acc accepted with 2837 constants.
      check_prelude.sh's EXPECTED_CONSTS must move 2836 → 2837.
    - tinyg.ndjson is unchanged (sha256 42c7672b13bd2fb4…), so TRUST.md's hash stays; only the count changes.
* **Step 2 done** (Bridge/Close/Sep.lean; std axioms, no sorry). Under the engine context (`Stores ds env`,
  `CvalParams`, `natLitSupported`, `TabOk`, `EqsOk`, `ThmsOk ds tab eqs thms`), `GenTabs.tabG ⊆ tab`,
  `thmsAll ⊆ thms`, `iteThms .nt ⊆ thms`, `NanoLDen.eqs ⊆ eqs`, the `Buf` head, and `bool_sep` stored:
  * `bool_ne`: `⟦false⟧ ≠ ⟦true⟧`.
  * `SameDen`, `plug_den`: a term plugged along an application spine denotes according to the plugged term only.
  * `lit_sep`: `Nat` literals separate (`conv_natBeq`).
  * `u64_sep`: `UInt64` literals `< 2^64` separate (`conv_iteBeq` at shape `nat`, i.e. the stored `ite_beq.nat`).
  * `encL_len` (`conv_lenN`), `encL_at` (`conv_rdG`, positions `< 2^64`).
  * `encL_sep (hb : b.length < 2^64) : Denotes (encL b) Y → Denotes (encL b') Y → b = b'`.
    The length bound is needed because `rd` indexes by `UInt64`. For the headline's `v` it comes from the machine
    side (`v.length ≤ call.outputLength`), or `inp.length < 2^64` for the input.
* **Step 3 (bridge side) done.** `close_frag` and `close_prog` gain a last conjunct:
  `∀ b b', b.length < 2^64 → ∀ φ ρ Y, Denotes (encL b) Y → Denotes (encL b') Y → b = b'`.
  * Proved at the final model with `thms := fragThms ++ iteThms .nt`. The `ite` equations are stored by `PreOk`'s
    `basePreEqs`; their `Thm.ok` is checked at `closeTab []` by `decide +kernel` and transferred to `closeTab ph`
    (`thmOk_tab_local`; their constants live in the fixed prefix).
  * `bool_sep` reaches `envClose` by `find_extL_ne`, since no record name is `closeName`'d `bool_sep`.
  * `Bridge.Close.Final` builds.
  * Main/Joint.lean's four `close_prog` destructurings take `henc, -`.
* **Rebased onto final green** `keep_round1_final-green-g` @5d2cffd6 as `keep_round1_separation`. The cherry-picks
  conflicted only in lakefile roots.
* **Step 4 done** (Main/Joint.lean):
  * `EmittedModel` gains the field `sep`: byte lists shorter than `2^64` whose encodings denote the same set are equal.
  * New lemma `EmittedModel.out_unique`: at most one such byte list is what main denotes at an input.
  * The three "NOT stated / NOT STATED" docstring passages (`nano_close_ck`, `nano_correct`, `nano_theorem`) are
    replaced by the SEPARATION statement.
  * check_prelude.sh / check_theorem.sh / CheckPrelude.lean are taken from second-opinion-v2, with the new pins:
    PreludeX.lean sha256 `569db36c265bfb614d663bbdd7a69dbf37670ff068f67dbbeb0dea6b5d9323a8` and 2837 constants.
    tinyg.ndjson is unchanged (`42c7672b…`).

## Checks (keep_round1_separation)
* Incremental build (ALT-A): `lake build Joint` OK (1033 jobs). `#print axioms` gives propext, Classical.choice,
  Quot.sound for:
  * `nano_close`, `nano_close_ck`, `nano_close_ckN`;
  * `nano_close_loaded`, `nano_close_loaded_ck`, `nano_close_loaded_ckN`;
  * `nano_correct`, `nano_correct_loaded`, `nano_correct_lean`;
  * `nano_theorem`, `nano_theorem_loaded`;
  * `EmittedModel.out_unique`, `Close.encL_sep`.
* (6) check_prelude.sh (SECOND-OPINION, on keep_round1_decode @3a1b699 with the same PreludeX.lean, incremental
  build): tinyg sha ok, PreludeX sha `569db36c…`, REEXPORT reproduces tinyg.ndjson,
  "PreludeOk: acc ACCEPTED (2837 constants, 2451 declarations), ok PreOk = true", exit 0, 2m32.
* (7) check_theorem.sh for `nano_correct` (ALT-A, incremental build of keep_round1_separation @092d2947; Lean
  4.35.0-rc3; con-leche 3b37939f built from the package):
  * axioms propext, Classical.choice, Quot.sound;
  * (L) `leanchecker --fresh Joint` exit 0, 8m07;
  * (C) `leanexport Joint -- Joint.nano_correct`: 14,036,055 lines, sha256 `1874c71d…`;
    `con-leche --verified` accepted 41,838 declarations, check 68.7 s, peak RSS 1.56 GiB.
  * `leanexport` must be on PATH (toolchain bin) for the script.
* (1)–(5) clean runs (PIPE-4, keep_round1_separation @092d2947, bridge/.lake/build and Main/.lake/build deleted
  first):
  1. `lake build Joint`: PASS, 579 s.
  2. axioms, standard only, for nano_close, nano_close_loaded, nano_correct, nano_correct_loaded, nano_theorem,
     nano_theorem_loaded, nano_correct_lean, ev_exists, `EmittedModel.out_unique`, `Close.encL_sep`.
  3. `leanchecker --fresh Joint`: PASS, 506 s.
  4. `lake build BridgeReal`: PASS, 346 s.
  5. CloseE2E: PASS, 36 s. 16/16 programs `ProgCkN true; ProgCkE true`; `PreOk true`; closePre 2451 declarations,
     which install 2837 constants (check 6).
  ALL 7 CHECKS PASS on @092d2947, i.e. on 5d2cffd6 + separation.
* **Rebased onto halt3** (`keep_round1_halt3` @1c1da69) as `keep_round1_separation2`; the rebase was clean, and the
  incremental `lake build Joint` passes. On @d9ce5f9e (ALT-A, incremental build; checker binaries from the rc3
  toolchain; con-leche 3b37939f built from the package):
  * (6) `REEXPORT=1 check_prelude.sh` with the pins in the script: tinyg and PreludeX sha ok; the re-export
    reproduces tinyg.ndjson; "PreludeOk: acc ACCEPTED (2837 constants, 2451 declarations), ok PreOk = true"; exit 0.
  * (7) `check_theorem.sh … nano_correct`: axioms standard; `leanchecker --fresh Joint` exit 0 (8m12); export
    14,036,137 lines (sha256 `124c3c5d…`); `con-leche --verified` accepted 41,839 declarations (check 65.8 s,
    peak 1.58 GiB); exit 0.
  * (1)–(5): requested from PIPE-4 on @d9ce5f9e.
* **Rebased onto green 543c3de** (halting merged; HALT's notice) as `keep_round1_separation3` @ef0adb8b. The rebase
  was clean. Clean run by ALT-A, with `bridge/.lake/build` and `Main/.lake/build` deleted first; checker binaries
  from the rc3 toolchain; con-leche 3b37939f:
  1. `lake build Joint`: PASS (1033 jobs), 636 s.
  2. `#print axioms`: [propext, Classical.choice, Quot.sound] for all 14 theorems: `nano_close`, `nano_close_ck`,
     `nano_close_ckN`, `nano_close_loaded`, `nano_close_loaded_ck`, `nano_close_loaded_ckN`, `nano_correct`,
     `nano_correct_loaded`, `nano_theorem`, `nano_theorem_loaded`, `ev_exists`, `EmittedModel.out_unique`,
     `Close.encL_sep`, `nano_correct_lean`.
  3. `leanchecker --fresh Joint`: exit 0, 485 s. `--fresh JointLean`: exit 0, 479 s.
  4. `lake build BridgeReal`: PASS, 314 s.
  5. CloseE2E: 16/16 `ProgCkN true; ProgCkE true`; `PreOk true` (pre and closePre, 2451 declarations), 37 s.
  6. `REEXPORT=1 check_prelude.sh`: tinyg and PreludeX sha256 ok; the re-export reproduces tinyg.ndjson;
     "PreludeOk: acc ACCEPTED (2837 constants, 2451 declarations), ok PreOk = true"; exit 0.
  7. `check_theorem.sh … nano_correct`: axioms standard; `leanchecker --fresh Joint` exit 0 (7m49); export
     14,036,137 lines, sha256 `124c3c5d…`; `con-leche --verified` accepted 41,839 declarations (check 59.0 s,
     peak 1.56 GiB); exit 0.
  * ALL 7 CHECKS PASS on @ef0adb8b.
  * NOT run here: the ARM modules JointCloseDM / JointCloseSail (their dependencies are not in this container).
    They apply `nano_correct_loaded` / `nano_theorem_loaded` as terms, and those statements are unchanged, so they
    should build. They still need a confirming build by S5.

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

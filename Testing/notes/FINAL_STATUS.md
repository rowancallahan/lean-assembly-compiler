# FINAL_STATUS — the integration lines

Maintained by INTEGRATOR.

* **keep_round1_final-green**: the always-building line. Nothing is merged here before it builds.
* **keep_round1_final**: everything stacked, including work not yet ported to close-port (currently red: ALT-A's
  Close/Heads.lean, Orig.lean, Stored.lean are on close-b's names). Its own FINAL_STATUS.md lists what is stacked.
* keep_round1_final-green-f: the staging branch the last fast-forward came from.

## Green: contents

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | 635488f4 | Close/* on position names; ite/dd lifted (Ite.decX, dropHead); new tinyg |
| keep_round1_close-b | aa759627, 8ede561d | dedupRK by record equality; C1: `close_frag`/`close_prog` 5th conjunct (`encL bs` denotes), `DenotesMainV`, `encL_den_unique`; R6/C3 docstrings |
| keep_round1_pathnames | 5e51f24c | Gen/*: emitXs runs DsSpec.ds + isMain + namesB; progOnly_all', emitXs_renDom, emitXs_chk, emitXs_slice, NamesOk, Ann, Calls, MidTab |
| keep_round1_entry-src-joint, -joint2 | 5beab24e, f4a07c3c | Main/Joint*.lean + Nano/Expr/EntrySrc.lean only: no chkD, `compile ⟨src⟩`, `NoCap src`, conclusion `Finishes` |
| keep_round1_progck-alt-a3 | 15dd291 | ALT-A on close-port: Close/Names, Heads, Orig, Stored, Hd; `ProgCk0` = 7 conjuncts (closeName, hdB, heads, m, thmIn, defIn derived) |
| keep_round1_progck-alt-b-green | ecb3519 | Close/Prefix.lean (equality dedup), ShNInj.lean, RecNodup.lean (`recNames_emitXs`); ProgCkSplit.lean (alt-b-pn2 42b5cdae, adapted to `ProgCk0`) |
| keep_round1_gen-facts | 9b7910e | Gen/RenProg (`emitXs_ren_prog`, no side hypothesis), ShapeB (`emitXs_shapeB_ren`), ProgMono, EmitScope; Close/NGood, ItClosed, ItTab, LoopNoC; brings pathnames 6382cc54 (reserved ∋ instDecidableEqBool) |
| keep_round1_progck-facts, -align | 6f05eabc, b2f8e702 | ENTRY-SRC: Gen/ProgCkFacts (`emitXs_progCk_facts`, `_ev`), Close/ProgCkSuf (`SufE`, `SufOften`, `progCkE_of_suf`) |
| keep_round1_progck-alt-c-green, -greenc | 012f0a52, 4dc5c615 | ALT-C on green: Close/Avoid*.lean (13 files), ALT-B's LoopAvoid, LoopSuf; `allSuf_prog`, `avoidP_ren`, `allSuf_emitXs'`, `allSuf_emitXs_full` |

Integration files (INTEGRATOR): Close/ProgCkEmit.lean (`ProgCkE`, `progCkN_of_emit`); `progCkE_of_suf` adapted to the 4-conjunct `ProgCkE`; `ProgCk0'`/`ProgCk'`/`ProgCkN'` in
Close/ProgCkSplit.lean follow ALT-A3's `ProgCk0`; Close/Final.lean = ALT-A3's + CLOSE-B's 5th conjunct.

| keep_round1_fullok (+ -hks, -stage3; via keep_round1_fullok-green-trial fef62af0, CLOSE-PORT's merge) | 5138175… | FullOk at all large fuels for every accepted program: Close/Full*.lean, FullP*.lean (namespace Close.P), NokComplete, PdNok, FullOkMain (`fullOkEv_emitXs`); Gen/DdAll; `emitXs` additionally requires `ddAllB` (every `ite`'s decision term is the emitter's) |
| keep_round1_progck-alt-c-fullok2 | 405e9aa7 | ALT-C: loop slice, Close/FullLpMain: `lpSlice_emitXs`, `sufOften_emitXs`, `progCkE_emitXs` |
| keep_round1_nano-correct | b0e562c9 | REVIEWER: `ev_exists`, `EmittedModel`, `nano_correct`, `nano_correct_loaded`, `nano_correct_dm`, `nano_correct_sail` |
| keep_round1_nano-headline | bbe93d1c | REVIEWER: `nano_theorem`, `nano_theorem_loaded`, `nano_theorem_dm`, `nano_theorem_sail` (the owner's style: explicit binders, grouped hypotheses; = `nano_correct*`); docstrings: trust boundary, NOT STATED, SET THEORY |
| keep_round1_nano-lean2 | e9d1a5cd | ENTRY-SRC: Main/JointLean.lean only (`FrontEndOk`, `nano_correct_lean`), Joint lib root `JointLean`, NANO_LEAN.md |
| keep_round1_trust-settheory | fbf6a317 | SECOND-OPINION + REVIEWER: Testing/TRUST.md (its status paragraph still cites f82ecbb7) |

Not on green: keep_round1_halt (owner-approved Spec change for halting; merged as its own step after `ProgCkE` is gone).

## Green: verified

Criteria: `lake build BridgeReal`; CloseE2E (PreOk, ProgCkN, ProgCkE true on all 16 programs); `lake build Joint`;
`#print axioms` = [propext, Classical.choice, Quot.sound]; `lake env leanchecker --fresh Joint` exit 0 — from a CLEAN
`.lake/build`.

**f9ee5129** (the commit that drops the last program hypothesis), clean run in INTEGRATOR's container, build dirs deleted
first, Lean 4.35.0-rc3: `lake build Joint` pass (1031 jobs); `#print axioms` of `Joint.nano_close`, `nano_close_loaded`,
`nano_correct`, `nano_correct_loaded`, `ev_exists`, `nano_close_ck`, `nano_close_loaded_ck`, `nano_close_ckN`,
`nano_close_loaded_ckN`, `Bridge.Close.sufOften_emitXs`: each [propext, Classical.choice, Quot.sound];
`lake env leanchecker --fresh Joint` exit 0, no output; `lake build BridgeReal` pass (813 jobs);
CloseE2E: PreOk true (prelude and closePre), `ProgCkN true; ProgCkE true` on all 16 programs, no `emit failed`.
ARM (S5, Main/lakefile-arm.toml, JArmStepA local patch) at f9ee5129: `joint_close_dm`, `nano_correct_dm`,
`joint_close_sail`, `nano_correct_sail` build (1527 jobs), each [propext, Classical.choice, Quot.sound].
Self-host (slot 6) at f9ee5129: 13 targets + full root `lake build` pass, review_axioms OK.
**5d2cffd6** (f9ee5129 + `nano_theorem*`, Main/JointLean.lean, Testing/TRUST.md), clean run on PIPE-4, build dirs deleted
first: `lake build Joint` (Joint + JointLean) pass; `#print axioms` of `Joint.nano_close`, `nano_close_loaded`,
`nano_correct`, `nano_correct_loaded`, `nano_theorem`, `nano_theorem_loaded`, `nano_correct_lean`, `ev_exists`: each
[propext, Classical.choice, Quot.sound]; `lake env leanchecker --fresh Joint` exit 0 and `--fresh JointLean` exit 0
(one module per call: leanchecker refuses `--fresh` with two); `lake build BridgeReal` pass; CloseE2E 16/16, PreOk true ×2.
`leanchecker --fresh JointCloseDM` and `--fresh JointCloseSail` at f9ee5129 (S5, ARM lakefile): exit 0 each.
Not built at 5d2cffd6: `nano_theorem_dm`, `nano_theorem_sail` (the ARM instances of `nano_theorem`; two-line wrappers).
con-leche (SECOND-OPINION, fresh worktree): at 555b8bcf `nano_close` / `nano_close_loaded` exports accepted
(38117 / 38118 declarations, `--verified`); the run at f9ee5129 was requested and is not recorded here.

Earlier clean 5-step runs on this line: 7cd3f66b, 6bf0ed36, 555b8bcf, 85b82374.
The `ExprSpec.emit.eq_def` rejection once reported at 445450a4 was a stale incrementally built `Correct.olean`; it does
not reproduce on a clean build.

## Statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨src⟩ = some compiled → inp.length < 2^64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect machine startState call compiled.code inp →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧ DenotesMainV M inp v

theorem nano_correct (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o, ∀ compiled inp startState call,
      compile ⟨src⟩ = some compiled → NoCap src inp → StartCorrect machine startState call compiled.code inp →
      memoryNeeded compiled inp ≤ call.workLength →
      ∃ v, S.MainDenotes inp v ∧ (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState)
```

`nano_theorem` / `nano_theorem_loaded` (the headline form): `nano_correct` / `nano_correct_loaded` with every binder explicit,
the hypotheses grouped (`emitXs src = .ok o ∧ Close.PreludeOk pre envPre`; the run's premises as one conjunction),
`input` / `out` for `inp` / `v`.
`nano_correct_lean` (Main/JointLean.lean): `nano_correct` with the front-end step as the hypothesis `FrontEndOk`.

`nano_close_loaded`, `nano_correct_loaded`: `CompileCorrectLoaded machine Xp Wp compile` and one more premise
`LoaderMaps Xp Wp startState call compiled.code`.
`JointCloseDM.joint_close_dm`, `nano_correct_dm` = the `_loaded` forms at `Proven.Top.armDM`, `compileNano`
(H := `C_correct_native_release_armDM`); `JointCloseSail.joint_close_sail`, `nano_correct_sail` = the plain forms at
`Proven.Top.armSail` (H := `C_correct_native_release_armSail`).
Their hypotheses are exactly: `hemit : emitXs src = .ok o` and `hpre : Close.PreludeOk pre envPre`.

Evaluable forms at caller-given fuels `{K kf}` (kept; no `∃ kf` in the conclusion):
`nano_close_ck` / `nano_close_loaded_ck`: `hprog : Close.ProgCkE K kf o = true`;
`nano_close_ckN` / `nano_close_loaded_ckN`: `hprog : Close.ProgCkN K kf o = true` (what CloseE2E.lean evaluates).

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`. **Reached**: nothing else is assumed about the program.

How each conjunct of the old program check `ProgCkN` (and `chkD`) went:

| was a hypothesis | theorem that replaced it |
|---|---|
| `chkD o` | ENTRY-SRC `entrySrc` / `entrySrc_loaded` (via `emitXs_slice`); conclusion is the full `Finishes` |
| `(renDom o).all (∉ builtins)` | EXPR-1 `ProgAll.emitXs_renDom` |
| `closeName`, `hdB`, `progHeadsF ⊆ recNames`, `m ∈ recNames`, `thmIn`, `defIn` | ALT-A (Close/Names, Heads, Stored, Orig, Hd), derived inside `close_frag` / `close_prog` |
| `(recNames R).Nodup` | ALT-B `recNames_emitXs` |
| `shapeB`, `sigFlatB` | GEN-FACTS `emitXs_shapeB_ren`, `emitXs_ren_prog` |
| `fragThms ok`, `progOkB`, `kbOkB` | ENTRY-SRC `emitXs_progCk_facts_ev` (all large fuels) |
| `allSuf` | `Close.sufOften_emitXs` (Close/FullLpMain): EXPR-1 `fullOkEv_emitXs` from the five slices (aux/cs: CLOSE-PORT, pd: ALT-A + ENTRY-SRC, it: GEN-FACTS/EXPR-1, loops: ALT-C `lpSlice_emitXs`), ALT-B Prefix / ALT-C Avoid for the order |
| the fuels `K kf` | chosen inside (`Close.progCkE_of_suf`) |

The theorems are stated for any `(V : Type w) [SetTheory V]`, as con-leche's own `model_exists` is; con-leche has no
hypothesis-free instance of `SetTheory` (see Testing/TRUST.md, "Set theory").

What the statement still rests on, by design: `CompileCorrect` (discharged per machine in JointCloseDM / JointCloseSail),
the prelude fact `PreludeOk` (checked once on tinyg.ndjson by check_prelude.sh), and the premises of the run
(`compile ⟨src⟩ = some compiled`, `NoCap src inp`, `StartCorrect`, the two size bounds; `Ev` in `nano_close`, not in `nano_correct`).

Open items outside this file's scope: the self-host (slot-6) rebuild for EXPR-1's `ddAllB` change to `emitXs`;
keep_round1_halt (halting Spec change); `Nano/Run/JArmStepA.lean` 4.35 fix (local patch for the ARM build, see Main/ARM_BUILD.md).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk, ProgCkN, ProgCkE true on all programs
- `lake env leanchecker --fresh Joint` (Main/)
- Main/JointCloseDM.lean, JointCloseSail.lean: S5, on the 4.35 ARM packages

# FINAL_STATUS — the integration lines

Maintained by INTEGRATOR.

* **keep_round1_final-green**: the always-building line. Nothing is merged here before it builds.
* **keep_round1_final**: everything stacked, including work not yet ported to close-port (currently red: ALT-A's
  Close/Heads.lean, Orig.lean, Stored.lean are on close-b's names). Its own FINAL_STATUS.md lists what is stacked.
* keep_round1_final-green-e: staging (currently: + the FullOk branches of EXPR-1, CLOSE-PORT, ALT-A/ENTRY-SRC, ALT-C).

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

Not on green: keep_round1_halt (owner-approved Spec change for halting; merged as its own step after `ProgCkE` is gone).

## Green: verified

Criteria: `lake build BridgeReal`; CloseE2E (PreOk, ProgCkN, ProgCkE true on all 16 programs); `lake build Joint`;
`#print axioms` = [propext, Classical.choice, Quot.sound]; `lake env leanchecker --fresh Joint` exit 0 — the checker runs
from a CLEAN `.lake/build`.

Clean 5-step runs (build dirs deleted first), all passing: 7cd3f66b (PIPE-1), 6bf0ed36 (PIPE-8), 555b8bcf (PIPE-3: the
first sha with the fuel-internal `nano_close`), 85b82374 (INTEGRATOR's container: Joint, axioms of the six theorems,
`leanchecker --fresh Joint` exit 0, BridgeReal, CloseE2E 16/16). The tip adds to 85b82374 only Main/lakefile-arm.toml,
Main/lake-packages-arm.json, Main/ARM_BUILD.md (S5: plain `lake build Joint` still passes with them present).
Earlier: bb690993, f82ecbb7, 5c29b66a, bbfeaf66 (leanchecker exit 0 at each). The `ExprSpec.emit.eq_def` rejection reported
at 445450a4 was a stale incrementally built `Correct.olean` in the reporter's tree; it does not reproduce on a clean build.
con-leche on the export: requested from SECOND-OPINION at 555b8bcf; no result recorded here yet.
`joint_close_dm`, `joint_close_sail`: built by S5 at 555b8bcf with Main/lakefile-arm.toml, std axioms each; S5's
`leanchecker --fresh` on those two modules: no result recorded here yet.
* Main/JointCloseDM.lean / JointCloseSail.lean need S5's ARM packaging of Main/lakefile.toml +
  lake-manifest.json (keep_round1_main-dm) and the JArmStepA fix (keep_round1_lean435), which are not on this branch: Main/lakefile.toml stays ARM-free so that `lake build Joint` works from a bare
  checkout (the ARM deps are path deps outside the repo). S5 is preparing Main/lakefile-arm.toml.

## Statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre)
    (hsuf : Close.SufOften o) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨src⟩ = some compiled → inp.length < 2^64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect machine startState call compiled.code inp →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧ DenotesMainV M inp v
```

`Close.SufOften o := ∀ kf1, ∃ kf, kf1 ≤ kf ∧ ∀ K1, ∃ K, K1 ≤ K ∧ SufE K kf o = true`; `SufE K kf o` is `ProgCkN`'s `allSuf`
conjunct (on `renameProg o`, at fuels `K kf`). The fuels are chosen inside the proof (`Close.progCkE_of_suf`).

`nano_close_loaded`: `CompileCorrectLoaded machine Xp Wp compile` and one more premise `LoaderMaps Xp Wp startState call compiled.code`.
`JointCloseDM.joint_close_dm` = `nano_close_loaded` at `Proven.Top.armDM`, `compileNano` (H := `C_correct_native_release_armDM`);
`JointCloseSail.joint_close_sail` = `nano_close` at `Proven.Top.armSail`, `compileNano` (H := `C_correct_native_release_armSail`).
Their hypotheses are exactly: `hemit : emitXs src = .ok o`, `hpre : Close.PreludeOk pre envPre`, `hsuf : Close.SufOften o`.

Evaluable forms, at caller-given fuels `{K kf}` (no `∃ kf` in the conclusion):
`nano_close_ck` / `nano_close_loaded_ck`: `hprog : Close.ProgCkE K kf o = true` (allSuf, fragThms ok, progOkB, kbOkB);
`nano_close_ckN` / `nano_close_loaded_ckN`: `hprog : Close.ProgCkN K kf o = true` (the whole check CloseE2E.lean evaluates).

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`.
Beyond the target: only `hsuf : Close.SufOften o` (`allSuf` at arbitrarily large fuels).
In the `_ck` form: `hprog : Close.ProgCkE K kf o = true`, 4 conjuncts on `renameProg o`:

| conjunct of ProgCkE | removed by | state |
|---|---|---|
| `allSuf …` (= `SufE`) | ALT-C `allSuf_emitXs'` (Close/AvoidSelf.lean): from `hk` (kindB of every non-loop record at the full table: EXPR-1 full-table typing / NOK-COMPLETE), `hlp` (`LpOk` per loop group), `hFL` (fragment constants ∈ `Calls.FL`: EXPR-1), `hdef` (no def name is a fragment constant: reserved) | lemma on the line (also `allSuf_emitXs_full`, Close/LoopSuf.lean: from `hk`, `hfull` (lpB at the full table), `hFL`); the inputs are not yet proved for all programs, in the "for all large K, kf" form `SufOften` needs. ALT-C assembles `sufOften_emitXs : emitXs src = .ok o → SufOften o`; when it lands, `hsuf` goes and the target is reached |
| `fragThms.all ok`, `progOkB kf`, `kbOkB` | ENTRY-SRC `emitXs_progCk_facts_ev` (for all kf ≥ kf0, K ≥ K0(kf)) | discharged in `nano_close` (`progCkE_of_suf`) |

Proved for every accepted program and substituted (`Close.progCkN_of_emit`): `(renDom o).all (∉ builtins)` (EXPR-1
`emitXs_renDom`), `(recNames R).Nodup` (ALT-B `recNames_emitXs`), `shapeB` (GEN-FACTS `emitXs_shapeB_ren`), `sigFlatB`
(GEN-FACTS `emitXs_ren_prog`).
Derived inside `close_frag`/`close_prog` (ALT-A3): `closeName`, `hdB`, `progHeadsF ⊆ recNames`, `m ∈ recNames`, `thmIn`, `defIn`.
Removed: `chkD o` (ENTRY-SRC `entrySrc` via `emitXs_slice`; the conclusion is the full `Finishes`).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk, ProgCkN, ProgCkE true on all programs
- `lake env leanchecker --fresh Joint` (Main/)
- Main/JointCloseDM.lean, JointCloseSail.lean: S5, on the 4.35 ARM packages

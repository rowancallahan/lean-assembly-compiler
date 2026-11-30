# FINAL_STATUS — the integration lines

Maintained by INTEGRATOR.

* **keep_round1_final-green**: the always-building line. Nothing is merged here before it builds.
* **keep_round1_final**: everything stacked, including work not yet ported to close-port (currently red: ALT-A's
  Close/Heads.lean, Orig.lean, Stored.lean are on close-b's names). Its own FINAL_STATUS.md lists what is stacked.
* keep_round1_final-green-c: the next candidate for green.

## Green: contents

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | 635488f4 | Close/* on position names; ite/dd lifted (Ite.decX, dropHead); new tinyg |
| keep_round1_close-b | aa759627, 8ede561d | dedupRK by record equality; C1: `close_frag`/`close_prog` 5th conjunct (`encL bs` denotes), `DenotesMainV`, `encL_den_unique`; R6/C3 docstrings |
| keep_round1_pathnames | 5e51f24c | Gen/*: emitXs runs DsSpec.ds + isMain + namesB; progOnly_all', emitXs_renDom, emitXs_chk, emitXs_slice, NamesOk, Ann, Calls, MidTab |
| keep_round1_entry-src-joint | 5beab24e | Main/Joint*.lean + Nano/Expr/EntrySrc.lean only: no chkD, `compile ⟨src⟩`, `NoCap src`, conclusion `Finishes` |
| keep_round1_progck-alt-b-final | 247d61c | Close/Prefix.lean (equality dedup); Close/ProgCkSplit.lean as of alt-b-pn2 42b5cdae (candidate 5c29b66a) |

## Green: verified

At f82ecbb7 (all rows above except ALT-B's): `lake build BridgeReal` pass; CloseE2E: PreOk true, closePre PreOk true,
ProgCkN true on all 16 programs; `lake build Joint` pass;
`#print axioms Joint.nano_close`, `Joint.nano_close_loaded`: [propext, Classical.choice, Quot.sound].
At e9738db0: `Bridge.Close.Prefix`, `Bridge.Close.ProgCkSplit` build. Full run at 5c29b66a: pending.
Main/JointCloseDM.lean / JointCloseSail.lean: sent to S5 at f82ecbb7; pending.

## Statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨src⟩ = some compiled → inp.length < 2^64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect machine startState call compiled.code inp →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧ DenotesMainV M inp v
```

`nano_close_loaded`: `CompileCorrectLoaded machine Xp Wp compile` and one more premise `LoaderMaps Xp Wp startState call compiled.code`.
`JointCloseDM.joint_close_dm` = `nano_close_loaded` at `Proven.Top.armDM`, `compileNano` (H := `C_correct_native_release_armDM`);
`JointCloseSail.joint_close_sail` = `nano_close` at `Proven.Top.armSail`, `compileNano` (H := `C_correct_native_release_armSail`).
Their hypotheses are exactly: `hemit : emitXs src = .ok o`, `hpre : Close.PreludeOk pre envPre`, `hprog : Close.ProgCkN K kf o = true`.

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`.
Beyond the target: `hprog : Close.ProgCkN K kf o = true` (K, kf free).

`ProgCkN K kf o = (renDom o).all (∉ builtins) && ProgCk K kf (renameProg o)`; `ProgCk` on green has 11 conjuncts.

| conjunct | removed by | state |
|---|---|---|
| `(renDom o).all (∉ builtins)` | EXPR-1 `ProgAll.emitXs_renDom` | lemma on green; substituted on keep_round1_final, not yet here |
| `(recNames R).all closeName` | ALT-A (alt-a2 fd49d9c) / ALT-C `recNames_root` | waits for alt-a3 (port to close-port) |
| `(recNames R).Nodup` | ALT-A (next) | open |
| `R.all (g.all (hdB tabF))` | ALT-A (alt-a3) | waits for alt-a3 |
| `allSuf …` | ALT-B `progCk_of` : `ProgCk' ∧ FullOk ∧ DFOrder → ProgCk` (ProgCkSplit.lean); `FullOk`: EXPR-1 full-table typing + NOK-COMPLETE; `DFOrder`: ALT-C/ALT-B (Avoid* port, `df_dedupRK`) | split lemma in candidate; `FullOk`, `DFOrder` not yet proved for all programs |
| `progHeadsF ⊆ recNames`, `m ∈ recNames` | ALT-A (`heads_rec`, `m_progHead`) | waits for alt-a3 |
| `allEqs ⊆ basePreEqs ∪ thmIn R` | ALT-A (`stored_rec`) | waits for alt-a3 |
| `o.all defIn` | ALT-A (`orig_rec`, via `shapeB`); `shapeB`: EXPR-1 `emitXs_defShape` | waits for alt-a3 |
| `fragThms.all ok`, `progOkB`, `sigFlatB`, `kbOkB` | EXPR-1 `progOnly_all'` (on `o`; the `renameProg o` facts: GEN-FACTS, `progOnly_names`) | lemma on green; not yet substituted |

Removed already: `chkD o` (ENTRY-SRC `entrySrc` via `emitXs_slice`; the conclusion is the full `Finishes`).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk and ProgCkN true on all programs
- Main/JointCloseDM.lean, JointCloseSail.lean: S5, on the 4.35 ARM packages

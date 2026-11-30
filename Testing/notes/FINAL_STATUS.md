# FINAL_STATUS — integration branch `keep_round1_final`

Maintained by INTEGRATOR. One branch on which the final theorems build; contributors are merged in as they land.

## Merged (in order)

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | e0af201d | base: Close/* on position names |
| keep_round1_progck-alt-b-pn | f564dd6b | Close/Prefix.lean: allSuf_of_order, N_cnsts, nokTs_cnsts |
| keep_round1_close-b | aa759627 | dedupRK by record equality, re-exported tinyg prelude |
| keep_round1_pathnames | 81efc3cb | Gen/Local, Gen/DefShape; emitXs runs DsSpec.ds, requires main + namesB |
| keep_round1_progck-alt-a | 4a9559da | ProgCk: heads / m∈recNames dropped, defIn → shapeB (Close/Heads, Close/Orig) |
| keep_round1_progck-alt-c | af56b9c3 | Close/Avoid.lean: kindB_off, allSuf_full |

Not yet on origin: keep_round1_entry-src, keep_round1_nok-complete.

## Build status of the tip

PENDING (first build of the six-way merge dispatched to the PIPE runners; this section is replaced by the result).

## Current statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre envPre} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨decText o⟩ = some compiled → inp.length < 2^64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect … → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs … ∧ readMemory … = some v) ∧ DenotesMain M inp v
```

`nano_close_loaded` is the same with `CompileCorrectLoaded` and an extra `LoaderMaps` premise.
`H` is discharged per machine in Main/JointCloseDM.lean / JointCloseSail.lean.

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`.

Still present beyond the target: `hchk : chkD o = true`, and `hprog : ProgCkN K kf o = true` (with free `K kf`).

| hypothesis / conjunct | removed by | state |
|---|---|---|
| `chkD o` | ENTRY-SRC (keep_round1_entry-src) | branch not pushed yet |
| ProgCkN: `(renDom o).all (¬ builtin)` | unassigned (INTEGRATOR does not know an owner) | open |
| ProgCk 1: `(recNames R).all closeName` | unassigned | open |
| ProgCk 2: `(recNames R).Nodup` | ALT-C | open |
| ProgCk 3: `R.all (g.all (hdB tabF))` | ALT-A | open |
| ProgCk 4: `allSuf …` | ALT-B (`allSuf_of_order`) + ALT-C (DF, `allSuf_full`); needs nok ⇒ NOK-COMPLETE | lemmas merged, not yet applied to all accepted programs |
| ProgCk 5: def names Nodup, dot-free | EXPR-1 (`ProgAll.emitXs_names`) | lemma exists; not yet substituted |
| ProgCk 6: `allEqs ⊆ basePreEqs ∪ thmIn R` | ALT-A | open |
| ProgCk 7: `o.all shapeB` | EXPR-1 (`emitXs_defShape`, Gen/DefShape.lean) | lemma merged; not yet substituted (statement is over `o`, ProgCk is over `renameProg o`) |
| ProgCk 8: `fragThms.all ok` | EXPR-1 (`progOnly_all`) | open |
| ProgCk 9: `progOkB` | EXPR-1 (`progOnly_all`) | open |
| ProgCk 10: `sigFlatB` | unassigned | open |
| ProgCk 11: `kbOkB` | unassigned | open |
| `K`, `kf` free | fixed once allSuf/thmOk are proved for a concrete fuel | open |

Already removed (was a hypothesis, now derived in `close_frag`): `progHeadsF ⊆ recNames`, `m ∈ recNames`, `o.all defIn` (ALT-A, via Close/Heads `heads_rec`/`m_progHead` and Close/Orig `orig_rec`).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk and ProgCkN true on all E2E programs
- Main/JointCloseDM.lean, JointCloseSail.lean: built by S5 on the 4.35 ARM packages

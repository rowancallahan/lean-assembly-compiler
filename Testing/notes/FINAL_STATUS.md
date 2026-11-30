# FINAL_STATUS — integration branch `keep_round1_final`

Maintained by INTEGRATOR. One branch on which the final theorems build; contributors are merged in as they land.

## Merged (in order)

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | e6b67104 | base: Close/* on position names; ite/dd restriction lifted (Ite.decX); new tinyg |
| keep_round1_close-b | aa759627 | dedupRK by record equality, re-exported tinyg prelude |
| keep_round1_progck-alt-a2 | 161a194c | ProgCk': heads / m∈recNames / names dropped, defIn → shapeB (Close/Heads, Close/Orig) |
| keep_round1_pathnames | faf1241d | Gen/Local, DefShape, MainSig; emitXs runs DsSpec.ds + isMain + namesB; progOnly_all', emitXs_inv, emitXs_renDom |
| keep_round1_progck-alt-b-pn | 615eb35d | Close/Prefix.lean, Close/ProgCkSplit.lean: ProgCk', FullOk, DFOrder, progCk_of, progCkN_of |

Integration edits (not from a contributor): `ProgCk'` in Close/ProgCkSplit.lean follows ALT-A2's `ProgCk` (ALT-B wrote it
against the pre-ALT-A2 conjunct list); Main/Joint*.lean take `ProgCkN'` + `FullOk` + `DFOrder`.

Candidate, on branch keep_round1_final-altc until it builds: keep_round1_progck-alt-c @7c0ebbf2 (Close/Avoid.lean, `allSuf_prog`;
written on the pre-port base f864daf7).
Not merged on purpose: keep_round1_progck-alt-a (superseded by alt-a2).
History note: alt-a 4a9559da and alt-c af56b9c3 are ancestors of this branch (an earlier tip merged them); alt-c's files must
be taken explicitly when merging it.
Not yet on origin: keep_round1_entry-src-joint (ENTRY-SRC), keep_round1_nok-complete.

## Build status of the tip

PENDING (first build of this merge line dispatched to the PIPE runners; this section is replaced by the result).

## Current statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre envPre} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN' K kf o = true)
    (hfull : Close.FullOk K kf (Close.renameProg o)) (hdf : Close.DFOrder kf (Close.renameProg o)) :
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

Still present beyond the target: `hchk : chkD o = true`, `hprog : ProgCkN' K kf o = true`, `hfull : FullOk K kf (renameProg o)`,
`hdf : DFOrder kf (renameProg o)` (with free `K kf`). `ProgCkN' = (renDom o ∌ builtins) ∧ ProgCk' (renameProg o)`; `ProgCk'` is
`ProgCk` without `allSuf`.

| hypothesis / conjunct | removed by | state |
|---|---|---|
| `chkD o` | ENTRY-SRC (Joint edit: entrySrc compiles the source) | edit not received yet |
| ProgCkN': `(renDom o).all (¬ builtin)` | EXPR-1 (`ProgAll.emitXs_renDom`) | lemma merged; not yet substituted |
| ProgCk': `(recNames R).all closeName` | ALT-C (C1 `recNames_root` + PreOk) | open |
| ProgCk': `(recNames R).Nodup` | ALT-C | open |
| ProgCk': `R.all (g.all (hdB tabF))` | ALT-A | open |
| `FullOk K kf (renameProg o)` | EXPR-1 (full-table typing `inferN` per kind) + `LpAv` for loops from `N_cnsts`/`nokTs_cnsts`; NOK-COMPLETE (nok) | open |
| `DFOrder kf (renameProg o)` | ALT-C (order proof on Prefix.lean; `df_dedupRK`) | open |
| ProgCk': `allEqs ⊆ basePreEqs ∪ thmIn R` | ALT-A | open |
| ProgCk': `o.all shapeB` | EXPR-1 (`emitXs_defShape`) | lemma merged; not yet substituted |
| ProgCk': `fragThms.all ok` | EXPR-1 (`progOnly_all'`) | lemma merged; not yet substituted |
| ProgCk': `progOkB` | EXPR-1 (`progOnly_all'`) | lemma merged; not yet substituted |
| ProgCk': `sigFlatB` | EXPR-1 (`progOnly_all'`, part of progOnlyB) | lemma merged; not yet substituted |
| ProgCk': `kbOkB` | EXPR-1 (`progOnly_all'`, part of progOnlyB) | lemma merged; not yet substituted |
| `K`, `kf` free | fixed once allSuf/thmOk are proved for a concrete fuel | open |

Already removed (was a hypothesis, now derived in `close_frag`): `progHeadsF ⊆ recNames`, `m ∈ recNames`, `o.all defIn`, and the def-names Nodup / dot-free conjunct (not needed with dedup by equality) (ALT-A2, via Close/Heads `heads_rec`/`m_progHead` and Close/Orig `orig_rec`).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk and ProgCkN true on all E2E programs
- Main/JointCloseDM.lean, JointCloseSail.lean: built by S5 on the 4.35 ARM packages

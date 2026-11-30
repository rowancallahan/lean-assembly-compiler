# FINAL_STATUS — integration branch `keep_round1_final`

Maintained by INTEGRATOR. One branch on which the final theorems build; contributors are merged in as they land.

## Merged (in order)

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | 635488f4 | base: Close/* on position names; ite/dd restriction lifted (Ite.decX); new tinyg |
| keep_round1_close-b | aa759627 | dedupRK by record equality, re-exported tinyg prelude |
| keep_round1_progck-alt-a2 | ae3b0985 | ProgCk: heads / m∈recNames / names / thmIn dropped, defIn → shapeB (Close/Heads, Orig, Stored) |
| keep_round1_pathnames | 5e51f24c | Gen/Local, DefShape, MainSig, InferN/Callees; emitXs runs DsSpec.ds + isMain + namesB; progOnly_all', emitXs_renDom, emitXs_chk, emitXs_slice; NamesOk (namesOk_emitXs, namesOk_ren, progOnly_names), Ann (emitXs_ann); Calls, MidTab |
| keep_round1_entry-src-joint | 5beab24e | only Main/Joint*.lean + Nano/Expr/EntrySrc.lean: no chkD, compile ⟨src⟩, NoCap src, conclusion `Finishes` (full CompileCorrect run) |
| keep_round1_progck-alt-b-pn2 | effdde8 | Close/Prefix.lean, Close/ProgCkSplit.lean: ProgCk', FullOk, DFOrder, progCk_of(_allSuf), progCkN_of(_allSuf) |
| keep_round1_progck-alt-b-final | 247d61c | Prefix.lean for equality dedup (`df_dedupRK` unconditional) |

Integration edits (not from a contributor): `ProgCk'` in Close/ProgCkSplit.lean follows ALT-A2's `ProgCk` @ae3b0985 (ALT-B wrote
it against the pre-ALT-A2 conjunct list); Main/Joint*.lean take `ProgCkN'` + `FullOk` + `DFOrder`.

Candidate, on branch keep_round1_final-altc until it builds: keep_round1_progck-alt-c @7c0ebbf2 (Close/Avoid.lean, `allSuf_prog`;
written on the pre-port base f864daf7).
Superseded, not in the tree: keep_round1_progck-alt-a, keep_round1_progck-alt-b-pn.
History note: alt-a 4a9559da and alt-c af56b9c3 are ancestors of this branch (an earlier tip merged them); alt-c's files must
be taken explicitly when merging it.
Pending: keep_round1_nok-complete.

## Build status

Two lines:
* **keep_round1_final-green** = close-port 635488f4 + pathnames 5e51f24c + entry-src-joint 5beab24e (Joint/EntrySrc only): the
  always-building line. Its nano_close has ONE hypothesis beyond the target: `ProgCkN K kf o`. Clean check at 1aeb3d1a
  pending (PIPE-4, and locally).
* **keep_round1_final** (this branch): everything stacked. RED until these ports onto close-port land (Prefix.lean: ALT-B's fix 247d61c merged, unbuilt):
  - ALT-A2 Close/Heads.lean (:52 `RK.lp` is 9-ary on close-port: `iz isu`; :62/:80 `split` on `auxNameOf?`; :132 `auxEqs` args),
    Orig.lean, Stored.lean (:195 `.lp`): written on close-b's hash names.
  - ALT-B Close/Prefix.lean:492 `dedupRK xs = xs.foldl ddStep []` by rfl: `ddStep` dedups by key, `dedupRK` (close-b aa759627)
    by record equality; `df_dedupRK` must be redone.
  - ALT-C Close/Avoid.lean (side branch keep_round1_final-altc): :196 `nok_off` needs a `decX_off` (Ite.decX); :213/:226/:329/:337
    no `.lp` case; :264 `allSuf_full` needs `lpB (tabOff …)` for `.lp`. AvoidRhs/Ord/Aux import it.
  ProgCkSplit.lean and the Joint restatement below depend on Prefix.lean, so they are unbuilt.
* CloseE2E (runs at 3edfae07, 97ba659e, 4b93adc4, a256f51d): PreOk true; ProgCkN true on all 14 programs; closePre PreOk true.

## Current statement (Main/Joint.lean on keep_round1_final; unbuilt)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCk' K kf (Close.renameProg o) = true)
    (hfull : Close.FullOk K kf (Close.renameProg o)) (hdf : Close.DFOrder kf (Close.renameProg o)) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨src⟩ = some compiled → inp.length < 2^64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect … → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧ DenotesMain M inp v
```

`nano_close_loaded` is the same with `CompileCorrectLoaded` and an extra `LoaderMaps` premise.
`H` is discharged per machine in Main/JointCloseDM.lean / JointCloseSail.lean.

Also kept (REVIEWER N1): `nano_close_ck` / `nano_close_loaded_ck`, the same statements from the single evaluable Bool
`Close.ProgCkN K kf o = true` (the form CloseE2E.lean `#eval`s), since `FullOk` / `DFOrder` are Props.

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`.

Still present beyond the target: `hprog : ProgCk' K kf (renameProg o) = true`, `hfull : FullOk K kf (renameProg o)`,
`hdf : DFOrder kf (renameProg o)` (with free `K kf`). `ProgCk'` is `ProgCk` without `allSuf` (8 conjuncts, listed below).
On the green line the single remaining one is `ProgCkN K kf o = true`.

| hypothesis / conjunct | removed by | state |
|---|---|---|
| ProgCk': `(recNames R).all closeName` | ALT-C (C1 `recNames_root` + PreOk) | open |
| ProgCk': `(recNames R).Nodup` | ALT-C | open |
| ProgCk': `R.all (g.all (hdB tabF))` | ALT-A | open |
| `FullOk K kf (renameProg o)` | EXPR-1 (full-table typing `inferN` per kind) + `LpAv` for loops from `N_cnsts`/`nokTs_cnsts`; NOK-COMPLETE (nok) | open |
| `DFOrder kf (renameProg o)` | ALT-C (order proof on Prefix.lean; `df_dedupRK`) | open |
| ProgCk': `o.all shapeB` | EXPR-1 (`emitXs_defShape`) | lemma merged; not yet substituted |
| ProgCk': `fragThms.all ok` | EXPR-1 (`progOnly_all'`) | lemma merged; not yet substituted |
| ProgCk': `progOkB` | EXPR-1 (`progOnly_all'`) | lemma merged; not yet substituted |
| ProgCk': `sigFlatB` | EXPR-1 (`progOnly_all'`, part of progOnlyB) | lemma merged; not yet substituted |
| ProgCk': `kbOkB` | EXPR-1 (`progOnly_all'`, part of progOnlyB) | lemma merged; not yet substituted |
| `K`, `kf` free | fixed once allSuf/thmOk are proved for a concrete fuel | open |

Already removed: `chkD o` (ENTRY-SRC `entrySrc` / `entrySrc_loaded`, via `emitXs_slice`; REVIEWER R1/R2: the conclusion is now the
full `Finishes`). `(renDom o).all (¬ builtin)` (EXPR-1 `ProgAll.emitXs_renDom`, applied in Joint). Derived in `close_frag`: `allEqs ⊆ basePreEqs ∪ thmIn R` (ALT-A2, Close/Stored `stored_rec`), `progHeadsF ⊆ recNames`, `m ∈ recNames`, `o.all defIn`, and the def-names Nodup / dot-free conjunct (not needed with dedup by equality) (ALT-A2, via Close/Heads `heads_rec`/`m_progHead` and Close/Orig `orig_rec`).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk and ProgCkN true on all E2E programs
- Main/JointCloseDM.lean, JointCloseSail.lean: built by S5 on the 4.35 ARM packages

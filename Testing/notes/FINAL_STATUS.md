# FINAL_STATUS — the integration lines

Maintained by INTEGRATOR.

* **keep_round1_final-green**: the always-building line. Nothing is merged here before it builds.
* **keep_round1_final**: everything stacked, including work not yet ported to close-port (currently red: ALT-A's
  Close/Heads.lean, Orig.lean, Stored.lean are on close-b's names). Its own FINAL_STATUS.md lists what is stacked.
* keep_round1_final-green-c: staging for green.

## Green: contents

| branch | sha | what |
|---|---|---|
| keep_round1_close-port | 635488f4 | Close/* on position names; ite/dd lifted (Ite.decX, dropHead); new tinyg |
| keep_round1_close-b | aa759627, 8ede561d | dedupRK by record equality; C1: `close_frag`/`close_prog` 5th conjunct (`encL bs` denotes), `DenotesMainV`, `encL_den_unique`; R6/C3 docstrings |
| keep_round1_pathnames | 5e51f24c | Gen/*: emitXs runs DsSpec.ds + isMain + namesB; progOnly_all', emitXs_renDom, emitXs_chk, emitXs_slice, NamesOk, Ann, Calls, MidTab |
| keep_round1_entry-src-joint, -joint2 | 5beab24e, f4a07c3c | Main/Joint*.lean + Nano/Expr/EntrySrc.lean only: no chkD, `compile ⟨src⟩`, `NoCap src`, conclusion `Finishes` |
| keep_round1_progck-alt-a3 | 15dd291 | ALT-A on close-port: Close/Names, Heads, Orig, Stored, Hd; `ProgCk0` = 7 conjuncts (closeName, hdB, heads, m, thmIn, defIn derived) |
| keep_round1_progck-alt-b-green | ecb3519 | Close/Prefix.lean (equality dedup), ShNInj.lean, RecNodup.lean (`recNames_emitXs`); ProgCkSplit.lean (alt-b-pn2 42b5cdae, adapted to `ProgCk0`) |
| keep_round1_gen-facts | d4971c3 | Gen/RenProg (`emitXs_ren_prog`, needs hB), ShapeB (`emitXs_shapeB_ren`), EmitScope; Close/NGood, ItClosed, ItTab, LoopNoC |

Integration files (INTEGRATOR): Close/ProgCkEmit.lean (`ProgCkE`, `progCkN_of_emit`); `ProgCk0'`/`ProgCk'`/`ProgCkN'` in
Close/ProgCkSplit.lean follow ALT-A3's `ProgCk0`; Close/Final.lean = ALT-A3's + CLOSE-B's 5th conjunct.

Not on green: keep_round1_progck-alt-c (Avoid*.lean: needs `decX_off` and `.lp` cases on close-port; ALT-C is porting).

## Green: verified

At afa38bc7 (INTEGRATOR's container, one clean run): `lake build BridgeReal` pass; CloseE2E: PreOk true, closePre PreOk true,
ProgCkN true and ProgCkE true on all 16 programs; `lake build Joint` pass; `#print axioms` of `Joint.nano_close`,
`nano_close_loaded`, `nano_close_ck`, `nano_close_loaded_ck`: [propext, Classical.choice, Quot.sound].
Earlier shas of the line, on the PIPE runners: eae59454, 1aeb3d1a, e9738db0 (clean 4/5-step runs), f82ecbb7, 2dcfdd98.

OPEN: `leanchecker --fresh Joint` (and con-leche) reject `nano_close` on this line at `ExprSpec.emit.eq_def` (found by
SECOND-OPINION at 445450a4; from the pathnames `emit` change). CLOSE-PORT is fixing it. Until that fix is merged and
`leanchecker --fresh Joint` passes, this line is green for `lake build` + `#print axioms` only.
Main/JointCloseDM.lean / JointCloseSail.lean: with S5 (sent f82ecbb7; statements have changed since); not yet built here.

## Statement (Main/Joint.lean)

```
theorem nano_close (V) [SetTheory V] {machine} {compile}
    (H : CompileCorrect machine compile) (src : List UInt8) {o}
    (hemit : emitXs src = .ok o)
    {pre envPre} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkE K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ φ ρ, Denotes M.cval _ φ ρ (tr (genDef d).val) (M.cval (trName d.1) φ)) ∧
      ∀ compiled inp v startState call,
        compile ⟨src⟩ = some compiled → inp.length < 2^64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) → StartCorrect machine startState call compiled.code inp →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧ DenotesMainV M inp v
```

`nano_close_loaded`: `CompileCorrectLoaded machine Xp Wp compile` and one more premise `LoaderMaps Xp Wp startState call compiled.code`.
`nano_close_ck` / `nano_close_loaded_ck`: the same with `hprog : Close.ProgCkN K kf o = true` (the whole evaluable check).
`JointCloseDM.joint_close_dm` = `nano_close_loaded` at `Proven.Top.armDM`, `compileNano` (H := `C_correct_native_release_armDM`);
`JointCloseSail.joint_close_sail` = `nano_close` at `Proven.Top.armSail`, `compileNano` (H := `C_correct_native_release_armSail`).
Their hypotheses are exactly: `hemit : emitXs src = .ok o`, `hpre : Close.PreludeOk pre envPre`, `hprog : Close.ProgCkE K kf o = true`.

## Hypotheses: target vs now

Target: only `Close.PreludeOk pre envPre` and `emitXs src = .ok o`.
Beyond the target: `hprog : Close.ProgCkE K kf o = true` (K, kf free), 5 conjuncts on `renameProg o`:

| conjunct of ProgCkE | removed by | state |
|---|---|---|
| `allSuf …` | ALT-B `progCk0_of` : `ProgCk0' ∧ FullOk ∧ DFOrder → ProgCk0` (ProgCkSplit.lean) or ALT-C `allSuf_prog`; `FullOk`: EXPR-1 full-table typing + NOK-COMPLETE; `DFOrder`/avoidance: ALT-C port, ALT-B (`df_dedupRK`, `lpAv_of_reads`) | split lemma on green; `FullOk`, `DFOrder` not proved for all programs |
| `fragThms.all ok` | EXPR-1 `progOnly_all'` (on `o`; needs the `renameProg o` form and the fixed `K kf`) | open |
| `progOkB kf (renameProg o)` | GEN-FACTS `emitXs_ren_prog` (∃ kf; hypothesis hB: no def named `instDecidableEqBool`, from EXPR-1's reserved fix, pathnames 6382cc54) | lemma on green; not substituted (hB, and kf is existential there) |
| `sigFlatB (renameProg o)` | GEN-FACTS `emitXs_ren_prog` (same hB) | lemma on green; not substituted |
| `kbOkB` | EXPR-1 `progOnly_all'` (renameProg form) | open |

Proved for every accepted program and substituted (`Close.progCkN_of_emit`): `(renDom o).all (∉ builtins)` (EXPR-1
`emitXs_renDom`), `(recNames R).Nodup` (ALT-B `recNames_emitXs`), `shapeB` (GEN-FACTS `emitXs_shapeB_ren`).
Derived inside `close_frag`/`close_prog` (ALT-A3): `closeName`, `hdB`, `progHeadsF ⊆ recNames`, `m ∈ recNames`, `thmIn`, `defIn`.
Removed: `chkD o` (ENTRY-SRC `entrySrc` via `emitXs_slice`; the conclusion is the full `Finishes`).

## Checks after each merge

- `lake build BridgeReal` (bridge/), `lake build Joint` (Main/)
- `#print axioms Joint.nano_close`, `Joint.nano_close_loaded` = propext, Classical.choice, Quot.sound
- `lake env lean ../Testing/denotes_real/CloseE2E.lean` from bridge/: PreOk, ProgCkN, ProgCkE true on all programs
- `lake env leanchecker --fresh Joint` (Main/)
- Main/JointCloseDM.lean, JointCloseSail.lean: S5, on the 4.35 ARM packages

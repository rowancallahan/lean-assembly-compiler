# CLOSE_B: removing the per-program con-leche run from the end-to-end theorem (scope + first pieces)

Branch `keep_round1_close-b`, off `keep_round1_denotes-4` @8c43e44. New code is in `bridge/Bridge/Close/*`.
Everything builds, with std axioms only (propext, Classical.choice, Quot.sound), no sorry, no Spec/ or con-leche
change.

## 1. What `accepted` gives `general_gen_frag` / `general_frag`
Every use goes through three con-leche lemmas:
1. `model_exists'` (via `checkDecls_sound`): `∃ M : Model V env, CvalParams M`.
2. `checkDecls_consts`: every def/thm record of `ds` is stored in `env` at its declared type, up to binder data
   (`AnnotOf`). Users: `headSem_rec`/`headSem_defn` (TabOk), `stored_tele`, `etransfer` (ThmsOk → Conv, EqsOk).
3. `checkDecls_step_mem`: the pinned and inductive blocks are installed. Users: `natLit_of_accepted`, `eq_stored`,
   `indStored_blocks`. These are prelude facts only, since no generated record is an inductive.

**Key observation.** con-leche's `Model` (`ConLeche/Denotes.lean:270`) has four fields: `cval`, `mem`,
`false_empty` and `eq_equality`. It has no δ clause. `general_frag` holds in every model (`hsem : ∀ M`). So the
semantic content acceptance adds is: *the stored `n_eq`/`k_eq` equations follow from the defs' original values*.
A checker-free statement therefore needs a δ-faithfulness clause
(`∀` generated defn `n := v`, `Denotes v (M.cval n)`). Without it, a model that merely satisfies the equations says
nothing about the emitted defs.

Fuel never enters this route, because there is no checker run. con-leche's own extension lemma
(`declStep_preserves`) does not help: its `DeclRun` premise is the checker run record (`inferTypeCore` at fuel
`F`), not a fuel-free derivation.

## 2. Plan and estimates
The prelude stays as ONE fixed acceptance (`checkDecls pre = .ok envPre`), not a per-program one.

| piece | status | estimate |
|---|---|---|
| (a) `Model.extend` by a fresh constant (def or thm), δ-faithful | **done** (`Extend`, `Typed`) | — |
| (a') engine hypotheses survive (CvalParams, natLit, TabOk, EqsOk) | **done** (`Mono`, `Phi`) | — |
| (b) env construction: envPre + generated `ConstantInfo`s, explicit binder data | `stores_ext` done; assembly open | 0.5–1 d |
| (c) `Stores ds env` instead of `accepted` in the head/transfer kit | `Stores`, `stored_tele'`, `headSem_rec'` done; rest mechanical | 0.5–1 d |
| (d) semantic typing of the ORIGINAL def values (λ, `Nat.rec`, `Prod.casesOn`, `ite`/Decidable) | open: the engine's heads are non-dependent | 2–4 d |
| (e) truth of `n.eq` (original value = N-form) and of the casesOn aux eqs: §8.15's option (a) | open: **hardest** | 3–5 d |
| let-aux / ite-branch-aux records (β-only equations) | **done** (`aux_step`, `aux_stepB`, `aux_fold`) | — |

Remaining total ≈ 6–10 days. A cheaper intermediate would be δ-faithfulness to the N-form instead of the original
values: (e) shrinks to casesOn/rec ι, about 3 days. It does not certify the original emitted `Expr`.

## 3. What is proved (bridge/Bridge/Close)
- `Extend`:
  - `Model.extend`: a fresh non-table constant (≠ False, Eq) with `X φ ∈ ⟦type⟧` gives a `Model` of `c :: env`.
  - `den_ext`: old denotations survive.
  - `extend_defn`: the δ-faithful definition step.
  - `extend_params`: `CvalParams` survives.
- `Stores`:
  - `Stores ds env`, the conclusion of `checkDecls_consts`;
  - `stores_of_accepted`, `stored_tele'`, `headSem_rec'`;
  - `stores_ext`: a checker-free push keeps `Stores`.
- `Typed`: `extend_typed`, the def step for any value the engine types (`HasTy`), δ-faithful.
- `AuxEq`:
  - `app_lamV` (β along λ-telescopes), `den_bvarsE`, `inhab_piV` (∀-intro);
  - `aux_eq_true`: `∀ Ts, k Ts = rhs` is true where `k` is valued by `λ Ts. rhs`;
  - `extend_thm`.
- `Mono`: `natLit_ext`, `den_back` (backward transport for terms avoiding the new name, `noC`), `tabOk_ext`, `eqsOk_ext`.
- `Phi`: `den_phi`. A term with closed levels and `.never` binders denotes the same set at every `φ`, so new values
  can be chosen once and `CvalParams` survives.
- `LamTy`: `hasTy_weak`, `lamV_ty`, `aux_hval`.
- `Step` / `StepB`:
  - `aux_step`: the generator's two records for an aux equation (`k := λ Ts. rhs`, `k.eq`) extend a model. All four
    engine hypotheses are kept, plus δ, transport and unchanged-elsewhere clauses.
  - `auxStepB`: every side condition as one Bool.
- `Fold`: `aux_fold`, the step over a list with fresh, distinct names.
- `Demo`: `auxStepB` holds on `oFrag1`'s two generated let-aux equations. This is a failing-on-false `#eval`: kernel
  `decide` gets stuck at `kname`'s hash, which is the same limit as GenOkF.

## 4. Not covered / next
- Program defs with their ORIGINAL values, and their `n.eq` / `n.zero` / `n.succ`: pieces (d) and (e).
- `Prod.casesOn` aux (`kc env (Prod.mk a b) = rhs`, value `λ env p. Prod.casesOn p …`): needs `Prod.casesOn` ι in
  the model, i.e. a generic prelude ι theorem with a λ minor, plus regime facts.
- ite-branch aux (`kb`): β-only like let-aux, so `aux_step` applies if `kb.eq` has the lhs shape `kb (bvarsE n)`.
  Not tested on a real program.
- The final assembly: envPre + `aux_fold` + program defs, then `general_frag` restated over `Stores` (c) with the
  δ clause in the conclusion.

## 5. Resumed (owner: do the route). Target and design
Target: `joint_gen` with the per-program `accepted` replaced by ONE fixed prelude acceptance (`checkDecls pre = .ok
envPre`, run once) plus the Bool checks. The conclusion keeps certifying the ORIGINAL emitted defs through a δ clause
(each generated defn `n := v` has `Denotes v (M.cval n)`).

Design:
- No stream `ds` per program. `env := envGen o envPre` is a fold of `ConstantInfo`s built from `o`, and its model is
  built by `Model.extend`.
- Record order, per def: the def (ORIGINAL value; fuel loops as genDef's Nat.rec form), then its aux defs (inner
  first), then its theorems.
- (d)/(e) for non-loop program defs come from ONE induction, "Denotes (N e) X → Denotes (tr e) X", in the δ-faithful
  model. It needs the aux defs' δ and congruence, and no ι.
- ι is needed only for the casesOn-aux equation and for loops. It comes from the prelude records in `preludeX`.

Status (all std axioms, no sorry):
- A. The head/transfer kit and all case sections take `Stores ds env`. `GenMain.general_frag_M` is the general
  theorem in a given model.
- B. `Close.preludeX`: pcases_mk, nrec_zero/succ, deq_*_eq. Accepted with tinyg by #eval (2835 consts); a false
  variant is rejected (Testing/denotes_real/AccPreludeX.lean).
- C. `Close.Inst`: resetMeta telescope inversion, `regime_of_two`, `graph_ne`.
- `Close.PCases`:
  - `pcases_typed`: typing of a `Prod.casesOn` application from its stored universe-polymorphic type.
  - `pcases_iota`: ι at a constructor from the stored pcases_mk.
  - The regimes of the function-typed binder domains (motive, mk/f) are derived from witness instances whose
    codomains contain ∅ and unit. This is pure set theory, with no stored separators.
Next: the casesOn-aux step (`kc` def + `kc.eq`; needs a liftE lemma and the Prod/Prod.mk level alignment through
CvalParams), the N→tr induction, loops (Nat.rec: the pinned natRecA type is exact), assembly.

### 5.1 Progress (later the same day)
Proved (std axioms, no sorry):
- `Lift`: semantics of the generator's liftE.
- `PairAt`: Prod.casesOn typing and ι at level 0, levels aligned by CvalParams.
- `CasesStep`/`DefThm`: `defthm_step` (generic def + theorem step) and `cases_step` (casesOn aux records).
- `NTr`: `ntr`, Denotes (N Γ e) Y → Denotes (tr e) Y for every node kind. The aux δ is the list `auxRecs`; the
  extra per-node Bool is `nok`.
- `PDef`: `pdef_step`, a NON-LOOP program def with its ORIGINAL value, δ-faithful, plus its true `n.eq`.

Assembly plan:
- Records per def, in order: aux defs of the body, inner first (`auxRecs` reversed), each with its equation; then
  the def and `n.eq`; then any `iteThms` instances whose names the prelude lacks.
- Tables grow along the fold, `tab_i` = prelude heads + heads added so far. The Bool checks run on the full table
  and move to `tab_i` by a restriction lemma: a term that mentions no later name types the same.
- Prelude facts come from the ONE acceptance of `pre` (natLit, TabOk on fragPre, EqsOk on fragEqs, the stored
  casesOn/pcases_mk, Eq, Prod heads). They are transported along the steps.
- At the end: Stores (pre ++ gen records) envGen, TabOk on the full table, then `GenMain.general_frag_M` plus the
  δ clauses.
Open: fuel loops (Nat.rec form), `==` ite (deq unfold), ite instances at new shapes.

### 5.2 Status: the end-to-end statement without a per-program checker run (2026-11-30)

`Bridge.Close.close_frag` (bridge/Bridge/Close/Final.lean). It uses std axioms only.
* Hypotheses: `acc : checkDecls .verified pins pre = .ok envPre` (the prelude is checked ONCE) and the Bool check
  `CloseOk K kf o pre = true`.
* Conclusion: a model `M` of `envClose envPre kf o` (the prelude env extended without the checker by the records
  of `genClose`) with:
  - `CvalParams`;
  - δ for every def of `o` (`Denotes (tr val) (M.cval (trName n))`);
  - the run denotation of `general_gen_frag`.
* Main/Joint.lean `joint_close` is `joint_gen` in this form.

How it is built:
* `RecFold.rec_fold` is a generic fold over record pairs. It grows `Stores` (`stores_ext`) and the table: at each
  step the table is the full table minus the names not yet added (`tabB`), and the new head comes from
  `headSem_defn` on the grown `Stores`.
* `Kinds` has three record kinds, each with one Bool check:
  - `aux` (let/ite aux, `aux_stepB`);
  - `cs` (`Prod.casesOn` aux, `cases_step`);
  - `pd` (program def with its ORIGINAL value, `pdef_step`: (d) via `ntr`, (e) by β + `ntr`).
* `Base`/`BB` is the fold invariant (model facts, the stored `Prod.casesOn`/`pcases_mk`, `Eq`, δ of the records
  present).
* `PreM` holds the prelude facts with `m` excluded (`m` is the program's record).
* `Lists` holds freshness from `checkDecls_skels`.

Order: the records are deps-first (per def: reversed aux equations, then the def). This differs from
`genFrag`'s order (defs, auxs, eqs). The def values are the same.

Evaluation: `CloseOk` is true on 8 GenFragE2E programs, by #eval (`Testing/denotes_real/CloseE2E.lean`).

Not covered yet, and `CloseOk` is false for these:
* fuel loops (`n.zero`/`n.succ`);
* ite instance equations at shapes the prelude lacks (pair-result ite; `==` needs `deq_u64_eq`).

### 5.3 Status after merging ITE/LOOPS work (2026-11-30, keep_round1_close-b @ee130377)

* **Final statement**: `Joint.nano_close` (machine-generic), `nano_close_loaded`, and `JointCloseDM.joint_close_dm`.
  `joint_close_dm` builds on a merge with keep_round1_main-dm. Hypotheses:
  - the source is accepted (`emitXs src = .ok o`, `chkD o`);
  - `pre := Close.closePre tinyg` (Close/Prelude.lean: tinyg.ndjson minus m/m_eq, ++ preludeX, preparePrelude), with
    `accPre` and `PreOk pre`, the ONE external prelude fact, checked by check_prelude.sh on the same bytes;
  - `ProgCk K kf o`, program-only, reading no stream (EXPR-1 to prove it ∀ program);
  - `hIdeq`, TEMPORARY (DEQHEAD).
  The conclusion carries δ for every emitted def.
* **The fold is over groups** (`Ent` = def | thm): aux, cs, pd, `.it s` (per-shape ite records, ITE's
  `iteThms_step`). `.ld`/`.le` (loops) are pending from LOOPS.
* **The table** is `closeTab` = fragPre ++ {Decidable, instDecidableEqBool} ++ program heads. `==` is via ITE's
  `dec_tr`; `DeqOk` comes from `deqB` per pd record.
* **Freshness without the stream**: `preName` (Close/PreNames.lean, the prelude's 422 root names; generated by
  PreRoots.lean, checked in PreOk).
* **Evaluation**: `PreOk (closePre tinyg) = true`, and `ProgCk = true` on 10 programs (frag0, frag1, rdite, pair,
  pairs, tiny, let2, calls, pite, beq): Testing/denotes_real/CloseE2E.lean, #eval.
* **Kernel-deciding PreOk** on the 8 MB prelude is not feasible. The owner accepted `accPre ∧ PreOk` as the
  external prelude fact.

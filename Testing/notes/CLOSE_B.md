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

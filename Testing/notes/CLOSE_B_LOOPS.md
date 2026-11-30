# CLOSE_B_LOOPS: fuel-loop program defs in the checker-free route

Branch `keep_round1_close-b-loops`, off `keep_round1_close-b` @aedb971. Code: `bridge/Bridge/Close/Loop.lean`,
`bridge/Bridge/Close/LoopDemo.lean`. Std axioms only (propext, Classical.choice, Quot.sound), no sorry, no Spec/ or
con-leche change. The lakefile is NOT changed: `Bridge.Close.Loop` and `Bridge.Close.LoopDemo` still have to be added
to the `BridgeReal` roots (checked here with `lake env lean`).

## 1. Shape: two steps, not one
A loop def `n` is stored as `λ fuel ps. Nat.rec (λ _. Π ps, R) (λ ps. z') (λ k ih ps. s') fuel ps` (`Gen.genDef`).
The aux defs of the succ body `s` call `n` (every `ite` branch is a `kb` aux), so the order is forced:

1. `loop_def_step`: needs `ADel` for `z` only. Gives the model over `ext env (defn n)` with CvalParams, natLit,
   TabOk, EqsOk, unchanged-elsewhere, transport, and δ for `n` (const and value).
2. the aux defs of `z` (before or after 1) and of `s` (after 1): CLOSE-B's steps.
3. `loop_eqs_step`: needs δ for `n`, `ADel` for `z` and `s`, the stored `nrec_zero` / `nrec_succ`. Gives the model
   over `ext (ext env n.zero) n.succ`. `loop_eqs_true` is the truth of the two statements alone.

`LoopCk.mono` carries the checks of step 1 to the model of step 3.

## 2. What is proved
- `nrec_typed`, `nrec_iota_zero`, `nrec_iota_succ`: `Nat.rec` at the set level from its stored type (up to binder
  data, `resetMeta = nrecTyD ru`) and the stored `nrec_zero` / `nrec_succ`. Regimes by `regime_of_two`.
- `loop_val_typed` (d) and `loop_eqs_den` (β, ι, η via `eta_lamV` / `lamR_eta`) over abstract minor bodies.
- `den_remap`: `Gen.remap` on denotations, including the self-call `n (bv k)` ↦ `bv ih`.
- `zero_body`, `succ_body`: the minor bodies' values from the N-forms (`sound` + `ntr` + `den_move` + `den_remap`).
- `natSem`, `den_substB_fwd`, `def_step`, `thm_step`, `val_step`.
- `den_restrict`: backward transport between two models across several new constants (for `succTyped_of_temp`'s
  `hback` after a fold).

## 3. Hypotheses that are new (relative to `pdef_step`)
- **No fuel in the bodies**: `wfk rest.length (tr z)` and `wfk (rest.length+1) (tr s)`. This is not a proof
  convenience. `genDef`'s minors map the fuel variable to the OUTER `fuel`, so if a body mentioned it,
  `n (succ k)` would unfold to a `Nat.rec` whose minors read `succ k` while `n k`'s read `k`, and `n.succ` would be
  false. `bodyOkB` does not check this today.
- **`SuccTyped`** (in `LoopCk`): the succ minor's body `tr s'` is typed for every `ih ∈ ⟦Π rest, res⟧`. It is needed
  to type the original value and for ι. It cannot come from `ntr` in the pre-`n` model: `N s` mentions `n` and aux
  defs that call `n`. `succTyped_of_temp` reduces it to: for each `ih`, a model where `n` is valued by a function
  constantly `ih` on `Nat` (`val_step` builds that base) and the aux defs of `s` are δ-valued, plus back-transport of
  `tr s'` (which avoids the new names). **Not discharged**: it needs CLOSE-B's aux fold run in that temp model.
- **Generator identity**: the steps are stated over `loopValX`, `stmtZ`, `stmtS`. That these equal
  `tr (genDef …).1.val` and `defEqs`' statements is a Bool check per program (`LoopDemo.loopCkB`), not a theorem.

## 4. Tested
`LoopDemo`: `#guard loopCkB 50 NanoF.oF "lp"`: every Bool side condition of the two steps, and the three generator
identities, hold on the real loop `lp`. The semantic hypotheses (`ADel`, `SuccTyped`, the stored prelude records)
are NOT exercised by this check, and no end-to-end loop program has been run through the two steps.

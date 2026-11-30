# CLOSE_B_LOOPS: fuel-loop program defs in the checker-free route

Branch `keep_round1_close-b-loops`, off `keep_round1_close-b` @aedb971, with `keep_round1_close-b` @559d412 merged
in (a WIP commit of CLOSE-B: `Close.Gen`/`Lists`/`Final` do not compile there). Code:
`bridge/Bridge/Close/Loop.lean`, `LoopTemp.lean`, `LoopGen.lean`, `LoopDemo.lean`; test
`Testing/denotes_real/LoopE2E.lean`. Std axioms only (propext, Classical.choice, Quot.sound), no sorry, no Spec/ or
con-leche change. The lakefile is NOT changed: `Bridge.Close.LoopTemp` and `Bridge.Close.LoopGen` still have to be added to the `BridgeReal` roots (checked here with `lake env lean`).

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
  defs that call `n`. It is **derived** in `LoopTemp.succTyped_fold`, from CLOSE-B's own fold state at the loop's
  position (`Base`, `Stores`, the table without the loop and the succ body's aux records) and Bool checks: for each
  `ih` the loop name is added as a constant valued by `λ _. ih` (`val_step`, not its δ-value), the succ body's aux
  record kinds are added by `rec_fold` / `kind_step` (CLOSE-B's `allSuf` / `hdB` checks, with the loop's head in the
  table), `succ_body` types the body there, and `den_restrict` + `den_back` bring the value back. The temp model
  is for typing only.
- **Generator identity**: proved in `LoopGen`. `genDef_loopVal`: `tr (genDef nS ty val).1.val = loopValX …` for a
  loop-shaped `val`; `defEqs_loop`: `defEqs`' first two theorems are named `n.zero` / `n.succ` and have the statements
  `stmtZ` / `stmtS`.

## 4. The fold interface (`LoopKinds.lean`, on `keep_round1_close-b` @9974c94)
- `LoopBase env`: `Nat.rec` stored with `resetMeta = nrecTyD ru`, levelParams `[ru]`; `nrec_zero`, `nrec_succ` stored at
  their `preludeX` statements. `loopBase_extG`. `preLoopB pre` (the two theorems, `preThmB`) and
  `loopBase_of V acc hmem hpin h` (acceptance + the Nat pin record + `preLoopB`): `Nat.rec` is the pinned `natRecA`,
  which is not a `Stores` entry, so `loopBase_of` takes the acceptance, not `Stores`.
- `ldG nS rest res z s hint`, `leG nS rest res z s`: the two groups.
- `ldB tabS tab eqs K sig kf L0 nS rest res z s Ls` and
  `ld_step hint hx hb hst hdeq hL hd htab htabS hfr hfrS : StepOut tab eqs M (ldG …)`.
  `tabS` / `Ls` are the table and record kinds for the succ body's aux defs; `htabS` is `TabOk M` at
  `tabOff tabS (loop name ∪ recNames (Ls.map RK.toG))`, `hfrS` their freshness.
  `ld_step'` also returns `SuccTyped M2 nS rest res s` for the new model.
- `leB tab eqs K sig kf L0 nS rest res z s` and
  `le_step hx hb hst hdeq hL hd htab hS hfr : StepOut tab eqs M (leG …)`, with `hS : SuccTyped M nS rest res s`.
- **`SuccTyped` must be carried from the def group to the equations group.** It cannot be re-derived at the
  equations group (the loop and the aux defs are no longer fresh). `ld_step'` gives it for the def group's model
  and `SuccTyped.mono` moves it along any later step's transport, so the fold's invariant has to hold it.
- **Import cycle**: `ld_step` uses `kindB` / `kind_step` / `allSuf` for the succ body's aux records, so
  `LoopKinds` imports `Kinds` and `Lists`. The `.ld` / `.le` arms therefore cannot live inside `Kinds.RK`; they
  need a second kind layer above `LoopKinds`.

## 5. Tested
- `lake build Bridge.Close.LoopKinds Bridge.Close.LoopGen Bridge.Close.LoopDemo` succeeds (the modules are in the
  `BridgeReal` roots).
- `LoopDemo`: `#guard loopDemoB 50 NanoF.oF "lp"` (side conditions + generator identities as Bool).
- `Testing/denotes_real/LoopE2E.lean` (#eval, not a proof), on emitted programs, at the tables of the groups'
  positions (`closeTab` minus the names not yet added):

| program | succ-body aux kinds | `ldB` | `leB` |
|---|---|---|---|
| `loop` (`lr n x (a+1)`) | 0 | true | true |
| `loopl` (`let b := …; lq n x (b*2)`) | 1 | true | true |
| `loopi` (`if a < 5 then lw n (a+1) else a`) | 2 | true | true |

## 6. Not done
- The `.ld` / `.le` arms are not in CLOSE-B's `RK` / `kindB` / `kind_step`, `genClose` does not emit loop groups, and
  the fold's invariant does not carry `SuccTyped`. So no loop program has gone through `close_frag` end to end; the
  Prop hypotheses of `ld_step` / `le_step` (`Base`, `Stores`, `LoopBase`, the tables' `TabOk`, δ, freshness) are
  only stated.
- `preLoopB` has not been evaluated on the real prelude stream.
- `bodyOkB` (the Ev side) still does not check that `z` and `s` avoid the fuel variable; `ldB` / `leB` do.

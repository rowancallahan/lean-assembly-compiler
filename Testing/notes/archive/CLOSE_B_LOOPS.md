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

## 4. Tested
- `LoopDemo`: `#guard loopCkB 50 NanoF.oF "lp"`.
- `Testing/denotes_real/LoopE2E.lean` (#eval, not a proof): `loopCkB` is true on the emitted programs `loop`,
  `loopl` (a `let` in the succ body), `loopi` (an `ite` in the succ body). `loopCkB` = every Bool side condition of
  the two steps.
- At f32a6f0 (CLOSE-B's pair-based fold) the Bool form of `succTyped_fold`'s hypotheses, `succCkB`, was also true on
  the three programs (0 / 1 / 2 succ-body aux records), at the table of the loop's position. After CLOSE-B's
  group-based fold (559d412) `succTyped_fold` was ported and its hypotheses are Props (`hall`, `hhd`, `hkey`,
  `haux`); `succCkB` was removed because `Close.Gen` (allSuf, defRecs) did not compile at that commit. It has NOT
  been re-run against the ported statement.

## 5. Not done
- The loop is not wired into `genClose` / `CloseOk` / `close_frag`. `rec_fold` adds def+theorem PAIRS; a loop is a
  def, then other pairs, then two theorems, so the fold needs a def-only / theorem-only record (or the loop def
  paired with `n.zero`, which only needs `z`'s aux defs, and `n.succ` as a lone theorem).
- So no loop program has gone through the two steps end to end; the semantic hypotheses (`ADel`, the stored
  `Nat.rec` / `nrec_zero` / `nrec_succ` records, the fold state of `succTyped_fold`) are only stated.
- `preCasesB`-style checks that the prelude stores `Nat.rec` with `resetMeta = nrecTyD ru`, levelParams `[ru]`, and
  `nrec_zero` / `nrec_succ` with their `preludeX` statements, are not written.
- `bodyOkB` should also check that `z` and `s` do not mention the fuel variable.

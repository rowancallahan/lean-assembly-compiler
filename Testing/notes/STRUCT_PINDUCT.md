# STRUCT_PINDUCT: parser properties as `p_induct` instances with named clause cases

Branch `keep_round1_pinduct`, base `keep_round1_final-green` @ 52b8f82f. Proof side only: `ParSpec`, the generator
input, the parser and every headline statement are unchanged.

## What changed

1. `Nano/Parser/ParInduct.lean`
   * motives are fuel-indexed (`Nat → MotE` …): a clause's hypotheses are at `f`, its conclusion at `f + 1`, so a
     motive can talk about a second parse at the same fuel (needed for the tail-flag properties);
   * the three fall-through clauses (`ExprCl.bin`, `AppCl.atom`, `AppCl.call`) carry the equation
     `pX (f + 1) … = next function …` (`hft`), so a property about another flag value can rewrite instead of unfolding;
   * `p_induct` is a direct induction on fuel (`∀ f, HE ME f ∧ …`); `pLoop_induct` for `pLoop` alone;
     `p_fuel_le` / `p_fuel` deleted.
2. Every parser property is one `p_induct` call in the same shape:
   `refine p_induct ?E ?B ?L ?A ?C ?G ?T ?U f <;> intro f <;> constructor`, which names the 27 clause goals
   `E.let_ … U.more`; then one default tactic per property (pass-through / leaf / nothing asked), then
   `case X.name => …` only for clauses that need their own argument.
   * `ParSerLen.len_all`, `SelfOKP.sm_all`, `MainTyP.p_all`, `NoContZ.pAll`, `ParInduct.nd_all`: were 8 step theorems
     + own fuel induction each (first three) or one structure literal listing every field;
   * `ParSpecTail` (`flip_all`, `down_all`, `nobot_all`, `up_all`) and `ParSpecLen.lenTy_all`: were `unfold` +
     `repeat' split` re-traces of the 8 functions, twice per two-parse theorem. Now each clause of one parse
     evaluates the other parse forward (`simp only [pExpr, hw, hs, …]`).
   * removed helper lemmas: `pLoop_ne_bot`, `pCallDef_ne_bot`, `nobot_E/P/A`, `pLoop_len`, `pCallDef_len`, `pLoop_sp`,
     `QE..QU`, `SE..SU`. `tl_same` is now `pExpr`-only with result `(r' = r) ∧ (nx'' = nx')` (no outside user);
     `tl_down`, `tl_up_ex`, `nobot`, `lenTy`, `pExpr_len`, `pExpr_sm` statements unchanged.

## Measured (52b8f82f → 7713109)

`git diff --shortstat`: 7 files, +715 / −1076.

| file | lines before | after |
|---|---|---|
| Nano/Parser/ParInduct.lean | 596 | 594 |
| Nano/Parser/ParSerLen.lean | 358 | 349 |
| Nano/Parser/SelfOKP.lean | 305 | 286 |
| Nano/Parser/MainTyP.lean | 722 | 721 |
| Nano/Parser/ParSpecTail.lean | 599 | 333 |
| Nano/Parser/ParSpecLen.lean | 111 | 50 |
| bridge/Bridge/Gen/NoContZ.lean | 345 | 342 |

Re-trace sites (tactic lines that unfold one of the 8 parse functions; `inv` = at a hypothesis / `unfold` /
`eq_def`, i.e. walks the match tree; `fwd` = goal-only `simp` with the clause's facts), inv/fwd:
ParInduct 16/0 → 17/5 (the one place that should walk the tree), ParSpecLen 7/2 → 0/0, ParSpecTail 28/6 → 2/23
(the 2 are `pLoop_noop_ex`). `ParRun*` (machine-level simulation of the compiled parser) unchanged, out of scope.

Build: module times ParSpecTail 12 s → ~2.4 s, ParSpecLen 5.7 s → 0.3 s; no slowdown seen. No Main-only cold A/B
build was timed (only a cold base build incl. con-leche: 13m54s wall).

## Files a new parser alternative touches (count method)

Method: in a scratch worktree, add the alternative to `ParSpec` only, then build
`Nano.Parser.{ParSerLen,SelfOKP,ParSpecLen,DBPar} Bridge.Gen.NoContZ Nano.Ownership.OwnWF` (closure of all parser
property files) with `lake build -K`, fix the file that fails with the smallest edit, repeat until green; count files
edited. Two alternatives:
* H1, a leaf atom: `pAtom … (.k 77 :: r) => some (.prim 5 [], .s .ls, r, nx)`;
* H2, a `pExpr` alternative: `pExpr (f+1) cx tl (.k 78 :: r) nx => pExpr f cx tl r nx`.

| | before | after |
|---|---|---|
| H1 | 6: ParSpec, ParInduct, ParSerLen, SelfOKP, MainTyP, NoContZ | 3: ParSpec, ParInduct (field, step line, `nd_all` case), MainTyP (typing case) |
| H2 | 7: the six above + ParSpecTail (`tl_same`, `tl_up_ex` re-traces broke) | 4: ParSpec, ParInduct (field, step line), ParSerLen (1 case), ParSpecTail (`flip_all`, `up_all`: 1 case each) |

"after" is built and green up to the property layer. "before": ParInduct and ParSpecTail failures were observed; the
four structure-literal users were not reached by the build (ParInduct fails first) and are counted by construction (a
structure literal with a missing field). Beyond the property layer H2 then stops in `ParRunExprMain` (the compiled
parser must implement the alternative): same before and after, not counted.

What the count hides: before, a failure was "missing field" / a broken `repeat' split`; now it is
`unsolved goals case E.skp` in exactly the properties that need an argument for the clause.

## Limits

* Clause cases still `intro` positionally: a clause that gains a hypothesis shifts those lists.
* Defaults are per property and tuned to today's clauses; a default that happens to close a new clause closes it
  silently (it is still a proof).
* `pLoop_noop_ex` still unfolds `pLoop`. `ParRun*` / `ParInv*` untouched.
* NdCG `inv_ite/invT_ite`, `inv_site/invT_site` pairs: not done. Not the same kind of change: it needs `CG`/`CT`
  merged into one inductive with a mode index, in the code generator, not a parser-proof refactor.

## Checks

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` at 7713109 (container without `../deps`, qemu-user, aarch64 gcc):

| step | result |
|---|---|
| generated | PASS (222 inputs/outputs as recorded; `:out` rows unchanged) |
| spec | PASS (16 files) |
| joint | PASS (Joint + JointLean build; 8 finals on [propext, Classical.choice, Quot.sound]) |
| leanchecker | PASS (`--fresh` Joint, JointLean; 1001 s) |
| nocap | PASS |
| bridge | PASS (standalone `lake build BridgeReal`) |
| close_e2e | PASS (16/16) |
| prelude | PASS |
| leanc | PASS (LeanC regenerates identically; CLean builds) |
| prelude_reexport | SKIP (no `leanexport`) |
| arm | SKIP (S5) |
| rv, mathlib | SKIP (no `../deps/sail-riscv-lean-435`) |
| nk_lean | SKIP (not in this tree) |
| x86 | FAIL: `../deps/kraken` not present |
| root | FAIL: `../deps/sail-riscv-lean-435` not present |
| selfhost | FAIL: `qemu-riscv64`, `aarch64-linux-gnu-gcc` not installed (its sub-steps gen, subset, ast PASS) |
| fuzz_lean, fuzz_qemu, fuzz_j | FAIL: need the selfhost ARM build / qemu-user (exit 127) |

Every FAIL is a missing tool or dependency of this container; none reached code. Not run here, to run on a full
machine: ROOT targets, X86, selfhost fixpoints, fuzz, ARM. Touched files in the ARM closure (not ARM-checked):
`Nano/Parser/{ParInduct,ParSerLen,SelfOKP,MainTyP,ParSpecTail,ParSpecLen}.lean`, `bridge/Bridge/Gen/NoContZ.lean`.
No `sorry`/`admit`/`native_decide`/axioms added; nothing under `Spec/` touched.

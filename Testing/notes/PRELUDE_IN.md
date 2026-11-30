# PRELUDE_IN: can `accPre` be removed? (scope only, 2026-11-30)

Branch `keep_round1_prelude-in`, off `keep_round1_close-b` @cfcd785. Measurement and reading only: no Lean was built
(this container has no toolchain and no con-leche checkout; con-leche was read from a source clone at the pinned rev
3b37939). Nothing below is machine-checked. Day estimates are judgement, not measurement.

Question: `close_frag` / `joint_close` keep one external hypothesis,
`accPre : checkDecls .verified pins pre = .ok envPre`. Can a `Model V envPre` be built inside Lean instead?

## 1. Short answer

* **(A) as stated (basis + every prelude declaration by CLOSE-B steps): no.** Three independent blockers, §3.
* **(B) shrink + hand model: possible, 15–25 days, low confidence, and it weakens what the theorem says**, §4.
* **(C) keep the checker but run it inside Lean's kernel, one declaration per theorem: the cheapest candidate,
  4–7 days IF kernel evaluation is fast enough. That is unmeasured.** A half-day spike decides it, §5.
* con-leche does have a per-step lemma (`declStep_preserves`), but its premise is the run record, §2.

## 2. What con-leche offers per step

* `Cached.checkDecls_sound` = `checkDecls_fullyChecked` + `fullyChecked_sound` → `installRun_model`, which is the
  fold `foldPM` (`Model/Fold.lean:186`) over `declStep_preserves` (`Model/Fold.lean:141`), from
  `EnvModelOk.empty` (the EMPTY env: `Nat`, `Eq`, … are stream records too).
* `declStep_preserves : EnvModelM V μ env → LfpCover mp [] → EtaFamiliesClosed env →
  DeclRun μ F (DeclIndRunDispatchK μ F env) env d env₂ → EnvModelOk V μ env₂`. It is public and callable.
* `DeclRun` by kind:
  | kind | premise | checker run inside? |
  |---|---|---|
  | `basisDecl` / pinned `indDecl` (Eq, Nat, Empty, False) / `quotDecl .type` | `DeclBasisRun`: freshness + the pinned constants consed | **no**: stored data only |
  | `defnDecl`, `thmDecl`, `opaqueDecl` | `inferTypeCore μ env F …= .ok`, value/type agreement | yes (fuel `F`) |
  | `axiomDecl` | `ConstantValRun` + guards | yes (type check only) |
  | other `indDecl` | `DeclBlockRun`: nine conjuncts, among them the formers'/ctors' stage runs, `nestSeeds … = .ok`, `checkBlockRec … = .ok` | yes |
* `checkDeclRun_ofEnvFactsK` turns `checkDecl μ (fueledOps μ F) pins env d = .ok env₂` into that `DeclRun`.
* **There is no run-free lemma for a non-pinned inductive block.** `declBlock` (`Model/Inductives/DeclBlockStep.lean:69`)
  takes `DeclBlockRun`. Below it are generic kits (`FixKit`, `SumKit`, `BlockDatum`, `GenRec*`), but they are
  parameterised by the data the run produces. `Model/Inductives` + `Semantics/Inductives` are 69,604 lines; the
  basis files (`Model/Basis*.lean`) 7,747.
* These steps carry `EnvModelM` (graded carrier: `type_reads`, `mem_type`, `defn_reads`, `nat_heads`, `nat_ops`,
  `div_mod`, `eq_law`, `caps_ok`, `rec_rules`, …) plus `LfpCover` and `EtaFamiliesClosed`. CLOSE-B's steps carry
  con-leche's 4-field `Model` plus `CvalParams`. `Model.ofEnvModelM` goes one way only. So the two step families
  compose in one order only: all con-leche steps first, then CLOSE-B steps.

## 3. Counts, and why (A) fails

`Testing/denotes_real/tinyg.ndjson` (8.0 MB, 155,804 lines), counted by script:

| record kind | count |
|---|---|
| theorems | 1324 |
| definitions | 984 |
| inductive blocks | 127 (150 ctors, 129 recursors) |
| quot records | 4 |
| axioms | 3 |
| opaque | 1 |
| constants | 2722 (2835 accepted with `preludeX` and con-leche's built-ins) |

Inductive blocks: 2 pinned by con-leche (Eq, Nat; False is pinned too), 125 that take the uniform block step.
Among those: recursive List, Nat.le, Nat.le.below, List.Mem, Acc, Lean.Name, Lean.RArray,
Nat.Internal.Linear.Expr; indexed families (Nat.le, HEq, Int.NonNeg, List.Mem, Acc, Nat.le.below); one nested
block (Lean.Syntax, 3 recursors); about 95 structures/classes (HAdd, Std.IsLinearOrder, …).

Blockers for (A):
1. **Inductives.** 125 blocks have no run-free install (§2). A semantic install without `DeclBlockRun` would be a
   re-derivation of a large part of `Model/Inductives`, for Acc, indexed and nested blocks too.
2. **Defs and theorems are not covered by the existing steps.** `defthm_step`, `aux_step`, `cases_step`,
   `pdef_step` take the semantics as hypotheses: `hty` (the value denotes a member of the type) and `htruth` (the
   statement is inhabited). They are stated for `levelParams = []` at `φ = 0`. For generated records these are
   proved by the engine (`ntr`, β, the stored ι theorems). For the prelude they would have to be proved for 984
   universe-polymorphic defs and 1324 theorems whose proof terms are `omega`/`simp` output, `Eq.rec`, `Acc.rec`.
   Proving those without a checker is proving a kernel sound, which is con-leche.
3. **Order.** Stream order interleaves inductives with defs. After the first CLOSE-B step only a `Model` is left,
   and no con-leche step accepts it (§2).

## 4. (B) Shrink the prelude and build the model by hand

What the bridge reads from the prelude is statement-level: heads at stored types, stored equations, `Stores`,
`natLitSupported`, the pinned `Eq`. `Model` has no δ clause, so no def value and no proof term is read semantically.

Closures of the 146 export roots of `TinyG.lean` (129 theorems, 17 defs), by script:

| closure | constants | inductive blocks |
|---|---|---|
| through types only | 247 = 129 thm + 82 def + 30 inductive formers + 6 ctors, **0 recursors** | 30 |
| + def values | 574 (294 def, 159 thm, 55 ctors, 9 recs) | 56 |
| + proofs (what the checker needs) | 2618 | 127 |

The 30 formers in the type closure: Nat, Eq (pinned), List, Bool, Decidable, UInt8, UInt64, LT, BEq, OfNat and 20
operator classes (Add, HAdd, …, ShiftRight). Constructors: Nat.zero/succ, Bool.true/false, List.nil/cons.
`preludeX` adds Prod, Prod.mk, Prod.casesOn, Nat.rec and 5 theorems.

Route: basis by con-leche's run-free steps (`declStep_preserves` at `basisDecl`), `Model.ofEnvModelM`, then about
115 constants added by `Model.extend` with chosen sets (UInt64 = naturals below 2^64, List = finite sequences,
classes = their one field, each def a curried graph), each with a membership proof, and about 134 equations proved
true in set theory.

Missing pieces: an extension step for universe-polymorphic constants (with `CvalParams`); extension by
`inductInfo`/`ctorInfo` records (for `IndStored`); `natLitSupported` and the Nat-op heads without the pin run;
~115 membership proofs; ~134 truth proofs.

Estimate: **15–25 days, confidence low (about 40%)**. Calibration: `PCases`/`PairAt` (typing + ι for one
inductive) took about a day.

Cost in meaning, independent of effort: `envPre` stops being "the Lean prelude that con-leche accepted". It becomes
a hand-picked signature whose 134 equations hold by our own set-theoretic proofs. Today `M` is constrained by all
1324 stored Lean theorems; after (B) only by those 134. The statement keeps its shape and says less.

## 5. (C) Evaluate the acceptance in Lean's kernel (recommended to test first)

`accPre` is a closed decidable statement once `pre` is a literal. It can be proved, not assumed, with std axioms
only, by kernel evaluation (`decide +kernel`; NOT `native_decide`, which adds `Lean.ofReduceBool`). This does run
the checker, inside Lean's kernel, so it answers "remove the hypothesis", not "avoid the checker".

Shape that parallelises and caches:
* Use the uncached fold, whose state is the `Env` only: one theorem per record,
  `checkDecl .verified (fueledOps .verified F) pins env_{i-1} d_i = .ok env_i`, with `env_i` an explicit literal
  (generator dumps the annotated constants from one `#eval` run). 2443 independent theorems, built in parallel.
* Fold them with `declStep_preserves` (via `checkDeclRun_ofEnvFactsK`) → `EnvModelOk` → `Model.ofEnvModelM`.
* The bridge's other uses of `acc` (`stores_of_accepted`, `natLit_of_accepted`, `indStored_blocks`, `eq_stored`,
  `find_none_of_skel`) are stated over `Cached.checkDecls`. With a literal env they become `decide` facts on
  `env.find?`; they need restating (about 1 day).
* The cached fold in one `decide` is the alternative: no restating, but one monolithic, non-incremental evaluation
  through `Std.HashMap` memo tables.

Estimate **if the spike passes: 4–7 days, confidence about 50%**: literal generator 1 d, per-record theorems and
build plumbing 1–2 d, fold glue 1 d, restated prelude facts 1 d, wiring into `close_frag`/`joint_close` 0.5–1 d.

**Hardest blocker (unmeasured): kernel evaluation speed of con-leche's checker.** The compiled-interpreter run of
the cached fold takes about 2.5 min for 2835 constants (`AccPreludeX.lean`). Kernel reduction of the same code is
slower by a factor I cannot estimate without running it; the uncached `fueledOps` path is slower again. The worst
records are the `omega`/`simp` proof terms, the `Nat.div`/`Nat.mod` pin certificates, and `checkBlockRec` on the
125 blocks. If a handful of records do not finish, (C) fails as a whole, because 2618 of the 2722 constants are in
the checker closure of the roots (§4): the stream cannot be cut without rewriting the proofs.

Mitigation that combines with (B)'s measurement: rewrite the 129 root proofs by hand over a small lemma base (no
`omega`, no `simp`). The checker closure then moves from 2618 toward the 574 of the def-value closure (56 blocks).
That is 2–4 extra days and removes most of the heavy proof terms.

Spike (0.5 day, needs the bridge build): a literal for the first ~40 records (basis, Nat, List, UInt64 chain) and
three hard ones (`ite_lt`, `len_cons`, one `Nat.div` pin), each under `decide +kernel`, timed.

## 6. Recommendation

1. Run the §5 spike. It is the only number missing.
2. If it passes, do (C); consider the proof rewrite to shrink the stream.
3. If it fails, the choice is between keeping `accPre` (one fixed, program-independent run, already reproducible by
   `AccPreludeX.lean`) and (B). (B) costs 3–5 weeks and replaces a checked Lean prelude by a hand model, so
   keeping `accPre` is the better trade unless a hypothesis-free statement is required.
4. (A) is not worth further time.

## 7. Not checked

* No Lean build; every claim about con-leche is from reading source, not from elaboration.
* The export-root list was taken from the `lean4export` line of `TinyG.lean` (146 names); `preOkM`'s exact head and
  theorem lists were not diffed against it.
* Whether an uncached-fold accept can be turned back into a `Cached.checkDecls` accept (would save the restating
  in §5) was not searched.
* Kernel evaluation time: not measured at all.

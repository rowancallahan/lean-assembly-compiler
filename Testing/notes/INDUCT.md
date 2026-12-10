# INDUCT: one induction principle for the parser, one for the emitter

Branch `keep_round1_induct`, from `keep_round1_final-green` @ b6a83f8a. Items D and E of ABSTRACT_SURVEY (§4.3), P2 and P3 of
PROOF_AUDIT. Goal: "structure over size": a new grammar clause or emit clause is stated in ONE place and each property
proves only its own argument for it. No statement changed; no `Spec/`, Gen or C source changed; no new axiom.

## 1. What was built

### D: `Nano/Parser/ParInduct.lean` (parser, 8 mutual functions `pExpr … pTup`)

* Motives: one relation per function between its arguments and its successful result (`MotE MotB MotL MotC MotG MotU`);
  `HE ME f` = "`ME` holds of every successful `pExpr` at fuel `f`" (same for the other seven).
* Obligations: one structure per function, one field per grammar clause, stated on the sub-results: the sub-calls as
  equations (at the fuel of the recursive calls), the clause's side conditions, the motives of the sub-results.
  `ExprCl` (let_, letp, ite, bin), `BinCl` (op, one), `LoopCl` (ret, shift, bin), `AppCl` (prim, atom, cont, self, call),
  `CallCl` (call), `ArgsCl` (nil, cons), `AtomCl` (num, lnil, bnew, var, inp, const, paren, tup), `TupCl` (last, more):
  27 clauses. Clauses whose arguments were identical in all users are merged (the three "return unchanged" exits of `pLoop`
  are `ret`; the three fall-throughs of `pApp` to `pAtom` are `atom`; `pBin`'s two non-re-parse exits are `one`, with the
  side condition `hno`).
* `pExpr_step … pTup_step`: fuel `f` → `f + 1` for one function from its clause structure. The `unfold` / `split` /
  `Option.bind_eq_some_iff` / `Option.map_eq_some_iff` plumbing is here, once per function.
* `p_fuel_le`, `p_fuel`: the 8-way fuel induction and the 8 base cases, once (steps over all smaller fuels / over the
  previous fuel: the two forms the users state their steps in).
* `p_induct`: clauses for all fuels ⟹ all 8 motives at every fuel (= `p_fuel` of the 8 steps).

Users. The five named ones keep every theorem name and statement (`qE_step … q_all`, `sE_step … s_all`,
`pE_step … p_all`): each step is `pX_step { clause := … } hyps`, each `*_all` is `p_fuel(_le)` of the 8 steps. A sixth
user found by grep, `bridge/Bridge/Gen/NoContZ.pAll` (same induction, one 190-line theorem), is ported to `p_induct`
directly (statement unchanged).

`DBPar.QL` takes its `PAr a` hypothesis before the parse equation, so it is not literally of the form `HL ML f`; `ql_iff`
(2 lines) converts. Everything else matches by unfolding (`QE f` is definitionally `HE ME f`; the motives are inferred).

### E: `Nano/Expr/EmitInduct.lean` (emitter `emit` / `args` / `emitSelf` of ExprSpec)

* Motives `ME : MotN` (for `emit`) and `MA : MotA` (for `args`); `EH cx ME e`, `AH cx MA as`.
* Obligations (16): `ConstCl LocCl BinCl IteCl LetCl LetPairCl PairCl CallCl SelfCl NilCl PrimCl ContCl ContPairCl
  ArgsNilCl ArgsConsCl`, each stated on the sub-results with the checks the clause passed (operand shapes, `agree`,
  `fresh`, the fuel binder of a self call, …). `cx.self` and `primInfo p` appear through their projections, so users no
  longer destructure them.
* `emit_const … emit_cont`, `args_nil`, `args_cons`: one node kind from its obligation(s) and the motives of its
  children (the `rcases h : emit … <;> rw [h] at …` plumbing, once per kind); `emit_pair_other`, `emit_loop`: the
  rejected forms, for any motive.
* `emit_rec` / `args_rec`: the structural recursion over `Na` / `List Na`, with the 11 `.cont (…)` patterns Lean needs
  for termination, once.
* `EmitCl cx ME MA` (all obligations as fields) and `emit_induct : EmitCl cx ME MA → (∀ e, EH cx ME e) ∧ (∀ as, AH cx MA as)`.

Users (bridge `Gen/Calls`, `Gen/EmitScope`, `Gen/NoFuel`, `Gen/XshOk`): each now has its two motives as `abbrev`s
(`CM/CA`, `SM/SA`, `NM/NA`, `XM/XA`), ONE theorem `emit_cl : EmitCl cx … where const := … bin := … …` and
`emit_calls` / `emit_sc` / `emit_ok` `:= (emit_induct emit_cl).1` (names and statements of these unchanged; `EP`, `AP`
unchanged). The 14 per-file `*_case` lemmas and the per-file mutual recursion are gone (no user outside the four files;
`args_calls`, `args_sc`, `NoFuel.args_ok` had no user and were dropped). `NoFuel.EP` quantifies its guard index `j`
before the emit equation; `emit_ok` reorders the binders (1 line).

Not ported (not asked, noted for later): `bridge/Bridge/Close/LoopNoCEmit.lean` holds two more copies of the 14 emit
cases (`*_case_c`, `*_case_s`, properties `EPc`, `EPs`); `Nano/Parser/ParSpecLen.lenTy` and `ParSpecTail`
(`tl_same`, `tl_down`, `nobot`, `tl_up_ex`) are fuel inductions over 4 to 8 of the parser functions, some relating two
parses (tail flag on / off), which `p_induct`'s one-parse motives do not cover as stated.

## 2. Lines (wc -l)

| file | before | after | Δ |
|---|--:|--:|--:|
| `Nano/Ownership/OwnWF.lean` | 385 | 247 | −138 |
| `Nano/Parser/SelfOKP.lean` | 453 | 307 | −146 |
| `Nano/Parser/MainTyP.lean` | 935 | 722 | −213 |
| `Nano/Parser/DBPar.lean` | 373 | 217 | −156 |
| `Nano/Parser/ParSerLen.lean` | 516 | 358 | −158 |
| D, the five named users | 2,662 | 1,851 | −811 |
| `bridge/Bridge/Gen/NoContZ.lean` (sixth user) | 462 | 345 | −117 |
| `Nano/Parser/ParInduct.lean` (new) | 0 | 491 | +491 |
| **D total** | 3,124 | 2,687 | **−437** |
| `bridge/Bridge/Gen/Calls.lean` | 1,174 | 961 | −213 |
| `bridge/Bridge/Gen/EmitScope.lean` | 547 | 342 | −205 |
| `bridge/Bridge/Gen/NoFuel.lean` | 732 | 520 | −212 |
| `bridge/Bridge/Gen/XshOk.lean` | 754 | 539 | −215 |
| E, the four users | 3,207 | 2,362 | −845 |
| `Nano/Expr/EmitInduct.lean` (new) | 0 | 480 | +480 |
| **E total** | 3,207 | 2,842 | **−365** |
| **D + E** | 6,331 | 5,529 | **−802** |

The user files' remaining lines are their own lemmas, the def / program level proofs (`pDef_*`, `pDefs_*`,
`emitDef_*`, `emitXs_*`: not touched), and the clause arguments. The estimates were 2.7k → 1.5–1.9k (D) and 1.1k →
0.55–0.8k for the case lemmas alone (E); measured on whole files: D 2,662 → 1,851 + 491, E 3,207 → 2,362 + 480.
Other edits: `lakefile.toml` (`Chain434` roots regenerated by `chain434_roots.py`: + `Nano.Parser.ParInduct`),
`bridge/lakefile.toml` (`NanoExpr` globs: + `Nano.Parser.ParInduct`, `Nano.Expr.EmitInduct`).

## 3. Places to touch

"Re-trace" = a proof that unfolds one of the functions and walks its `match` / `bind` tree
(`unfold pExpr|pBin|pLoop|pApp|pCallDef|pArgs|pAtom|pTup`; for the emitter `simp only [emit …]`, `unfold emit`,
`simp only [args]`, `emitSelf`), counted by grep at b6a83f8a and at this branch's head.

| | before | after |
|---|---|---|
| parser: re-traces of the 8 functions in the ported files | 48 in 6 files (8 per property) | 8 in 1 file (`ParInduct`) |
| parser: files to touch for a new grammar clause, among the six properties | `ParSpec` + 6 property files, each: find the place in its copy of the `split` tree, redo the `obtain`s, then the argument | `ParSpec` + `ParInduct` (1 field, 1 step line) + 6 property files, each: 1 field with its argument |
| parser: the fuel induction + 8 base cases | 6 copies (`q_all` ×3, `s_all`, `p_all`, `pAll`) | 1 (`p_fuel_le`) |
| emitter: re-traces of `emit` / `args` / `emitSelf` in the ported files | 72 in 4 files (18 per property) | 18 in 1 file (`EmitInduct`) |
| emitter: files to touch for a new emit clause, among the four properties | `ExprSpec` + 4 files, each: a new `*_case` lemma with its own unfolding (or new branches inside one) + a line of its mutual recursion | `ExprSpec` + `EmitInduct` (1 obligation, its lines in the node lemma, 1 `EmitCl` field) + 4 files, each: 1 field |
| emitter: the recursion over `Na` (30 lines, 11 `cont` patterns) | 4 copies | 1 (`emit_rec`) |

So the FILE count for a new clause goes from 7 to 8 (parser) and from 5 to 6 (emitter): one more, the principle. The
number of places where the control flow of the function has to be followed goes from 6 to 1 and from 4 to 1.
Not in these counts, unchanged: the machine-level parser proofs (`ParRun*`, `ParInv*`: they follow Par1's code, one
function each), `ParSpecLen`, `ParSpecTail`, `LoopNoCEmit` (36 re-traces of `emit`), `Nano/Expr/Correct.lean`.

## 4. How a property is written now

Parser (a step of ParSerLen; the whole `let` clause of `qE_step`):

```lean
theorem qE_step (f : Nat) (hB : ∀ g ≤ f, QB g) (hE : ∀ g ≤ f, QE g) : QE (f + 1) := by
  refine pExpr_step { let_ := ?_, letp := ?_, ite := ?_, bin := ?_ } (hB f (Nat.le_refl f)) (hE f (Nat.le_refl f))
  · intro cx tl x r nx w tw r2 nx1 s b tb r3 nx3 _ _ _ nw nb
    simp only [L, Nd.ser, List.length_cons, List.length_append] at nw nb ⊢; omega
  …
theorem q_all : ∀ f, ∀ g ≤ f, QE g ∧ QB g ∧ QL g ∧ QA g ∧ QC g ∧ QG g ∧ QT g ∧ QU g :=
  p_fuel_le qE_step qB_step qL_step qA_step qC_step qG_step qT_step qU_step
```

Emitter (EmitScope, three of the 15 fields):

```lean
theorem emit_cl : EmitCl cx SM SA where
  const := fun _ _ _ => scX_lit _ _ _
  bin := fun _ _ _ _ _ _ _ _ _ _ na nb => scX_binX _ _ na nb
  call := by
    intro bs exp i as d xs _ _ _ (na : ∀ x ∈ xs, scX bs.length x = true)
    simpa [scX_apps, scX] using na
  …
theorem emit_sc : ∀ e : Na, EP cx e := (emit_induct emit_cl).1
```

A new clause: add the field (ParInduct / EmitInduct) and its line in the step / node lemma there; every user then stops
building with "fields missing: `name`" at its structure instance and needs the new clause's own argument, nothing else.
A changed side condition of an existing clause: the field's statement and the step proof; users change only if they
bound that hypothesis by name.

## 5. Limits, honest

* The file count for a new clause does not go down: it is the same users plus the one principle file. What goes down is
  the number of places that re-trace the function's control flow (§3), and what a user has to write for the clause.
* Clause hypotheses are positional in the users (`intro … _ _ _ nw nb`). Adding a hypothesis to a clause shifts those
  lists in every user of that clause (a build error at each, fixed by one more `_`).
* The clause statements repeat the terms the definitions build (e.g. the `Prod.casesOn` application of `let (a, b)`): a
  change of an emitted term is made in `ExprSpec.emit` and in `EmitInduct` (2 places, before: `emit` only, with every
  user's `simp`/`exact` seeing the new term implicitly). This is the price of stating clauses on sub-results.
* `p_induct` itself (all 27 clauses in one call) is used by `NoContZ.pAll` only; the five named users go through
  `pX_step` + `p_fuel(_le)` because their step theorems had to keep their names and statements.

## 6. Checks

Gate: `ROOT=1 X86=1 Testing/scripts/main_checks.sh` at 59195a5 (code = 3834ab9), exit 0, 80 min.

| step | result | detail |
|---|---|---|
| generated | PASS | 221 inputs/outputs as recorded |
| joint | PASS | Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker | PASS | leanchecker --fresh Joint, JointLean: exit 0 |
| nocap | PASS | ExprSpec.noCap_iff builds; standard axioms |
| bridge | PASS | lake build BridgeReal: exit 0 |
| close_e2e | PASS | 16/16 fragments true; PreOk true |
| arm | SKIP | JointCloseDM + leanchecker: needs ARM=1 (S5) |
| x86 | PASS | image_check: 27939 instructions, 0 mismatches |
| root | PASS | 8 theorems, axioms as pinned (includes DBPar) |
| selfhost | PASS | SELFHOST GATE PASSED |
| fuzz_lean | PASS | 25 probes, 0 FAIL, 3 narrow |
| fuzz_qemu | PASS | OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | 344 pairs |
| mathlib | PASS | 728 cases OK |
| leanc | PASS | LeanC regenerates identically; CLean builds |
| nk_lean | SKIP | not in this tree |

Cold-build A/B (`Main`: `lake build Joint JointLean`, fresh worktrees, con-leche prebuilt, one run each):

| | wall | sum of module times |
|---|--:|--:|
| b6a83f8a | 543 s | 1,819 s (426 modules) |
| 3834ab9 | 543 s | 1,804 s (428 modules) |

No slowdown. Slower modules: MainTyP 8.7 → 12 s, XshOk 8.0 → 9.0 s. New: ParInduct 5.3 s, EmitInduct 2.3 s.
DBPar is outside the Joint closure and is not timed by the A/B.

ARM-closure (JointCloseDM) files touched, NOT checked here (arm SKIP): all twelve —
Nano/Parser/{ParInduct,SelfOKP,MainTyP,DBPar,ParSerLen}.lean, Nano/Ownership/OwnWF.lean,
Nano/Expr/EmitInduct.lean, bridge/Bridge/Gen/{Calls,EmitScope,NoFuel,XshOk,NoContZ}.lean.
Each of them compiles (root and bridge builds above); the JointCloseDM build and its leanchecker run are owed to S5.

Not touched: Spec/, Gen/C sources, Sail/DeepMind/Kraken models, CMP-TABLE files.

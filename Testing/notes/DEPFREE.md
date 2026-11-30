# DEPFREE — a prelude checker in nano's subset, proved against con-leche (plan, 2026-11-30, PROGCK-ALT-A)

Owner's task: write a checker `nk` in nano's subset and prove it sound against the ONE con-leche fact the chain uses,
"`checkDecls .verified` accepts, hence a model exists" (`Close.PreludeOk.acc`), only for the constructs the prelude
uses. CLOSE-A option B, narrowed. This is a plan, sent before much code is written.

## 0. The target theorem

```
theorem nk_sound (bytes : List UInt8) (h : nkCheck bytes = true) :
    ∃ pre envPre, Close.closePre bytes = .ok pre ∧ Cached.checkDecls .verified closePins pre = .ok envPre
```

* With `PreOk pre = true` (also checked inside `nkCheck`, a syntactic `Bool` already in Lean, so it can be compiled
  as is), this is `Close.PreludeOk pre envPre`.
* Every downstream use is unchanged: `model_exists'`, `stores_of_accepted`, `natRec_of_accepted`, …
* `nkCheck` is an ordinary Lean function in nano's subset. Compiled by nano, the machine theorem says the code
  computes `nkCheck bytes`. So a machine run that answers 1 gives `PreludeOk` with no Lean-compiled binary in the loop.

**Why refinement of `Cached.checkDecls`, not a new model proof.**
* con-leche's soundness (`model_exists` → `Cached.checkDecls_sound` → `checkDecls_fullyChecked` →
  `fullyChecked_sound`) is stated over ACCEPTING RUNS of its cached functions:
  * `InstallRun` is phase A's chain of `annotDeclStep`s;
  * `GroupChecked` is phase B's `checkPending` from a fresh memo state.
* There is no theorem relating the pure reference checker (`Kernel/CheckDecl.lean: checkDeclsPure`) to the cached
  one, and no soundness theorem for the pure one.
* So the cheapest sound target is: "`nkCheck` accepts ⇒ con-leche's cached checker accepts the same declarations".
* A new model construction from scratch would redo con-leche's ~200k lines of model theory.

**Form of each simulation lemma: PARTIAL refinement.**
* `nk_f (enc x) = some (enc y) → f x = .ok y`, i.e. `nk` may give up (`none`, then a global reject) anywhere, but
  whenever it answers, con-leche answers the same.
* Soundness never needs completeness. Completeness on tinyg is a test (§3), not a theorem.
* This is what makes "only the constructs the prelude uses" possible: a branch the prelude never takes is implemented
  in `nk` as `none`.

## 1. What has to be mirrored (con-leche @3b37939f, measured)

Entry `Cached/Installed.lean:452 checkDecls`:
* **phase A**: `ds.foldlM annotDeclStep` (install, annotate, pending records);
* **phase B**: `checkPendingList` (re-check each record from a fresh memo state: `infer`, sort, `defeq` at
  `checkFuel = 100000`).

| piece | con-leche code (lines) | used by the prelude? |
|---|---|---|
| levels: subst, simplify, `leq` (fuel 10000), `isEquiv`, zeroness | `Kernel/Level.lean` (≈ 400) | yes: `param`/`succ`/`max`/`imax` all occur (tinyg: 11/16/21/8 level nodes) |
| expr ops: instantiate / abstract / lift / loose bvars / `annotate` (let elimination) / level instantiation | `Cached/ExprOpsC.lean` 1421 + `Kernel/ExprOps.lean` 3021 | yes (612 `letE`, 160 `proj`) |
| core: whnf (beta, delta, iota, proj, Nat-literal ops), infer, defeq (lazy delta, eta, struct-eta, proof irrelevance, offsets) | `Cached/CoreC.lean` 2029 (twin of `Kernel/Core.lean` 2115) | yes; which ARMS fire is measured in milestone M0 |
| memo state | `Cached/StateC.lean` 447 (`CheckCM := StateT CState CheckM`) | `nk` keeps NO memo; see risk R2 |
| declaration kinds | `Cached/ParsedC.lean` 307, `Installed.lean` 571 | tinyg: 984 def, 1324 thm, 3 axiom, 1 opaque, 4 quot, 127 inductive blocks |
| Nat-op pins (div/mod/gcd/land/lor/xor/shiftL/shiftR certificates) | `Kernel/Checker.lean` ≈ 300, `NatOpPins.lean` (generated) | yes (the Nat basis) |
| inductive installation: recognition, telescope, positivity, recursor generation, struct projection tables | `Kernel/Inductives/*` 6229 + `Cached/CheckerC.lean` 191 | yes: 127 blocks (Nat, List, Prod, Bool, Eq, …); only the SHAPES these use |
| reader: ndjson bytes → `Array Declaration` | `Frontend/*` | yes; CLOSE-A's `ndr.lean` (142 subset lines) already matches con-leche's parse on tinyg (structural hashes, byte-identical) |
| strings | `strVal` literals: 148 nodes | `strLitToConstructor` is needed only if a defeq/infer on a string literal fires (M0 decides) |

## 2. Milestones

Each milestone ends with: `nk` code in the subset, its Lean refinement lemmas (standard axioms, no sorry), and a
differential test (§3).

* **M0 — measure (≈ 3–5 d).**
  * Instrument a COPY of con-leche (local branch, never pushed upstream) to log, per declaration of tinyg ++
    preludeX:
    - which `whnfCore`/`infer`/`defeq` arms fire;
    - which inductive shapes are recognised;
    - which pins are used;
    - max fuel used, max expr size, total allocation.
  * Output: the exact arm list `nk` must implement.
  * Run con-leche on its own source as well, to see the margin.
  * Also decide the input route. tinyg is 8.0 MB and `Spec`'s `StartCorrect.inputSmall` is ≤ 2^20 bytes. Options:
    - (a) an owner Spec change raising the bound;
    - (b) chunked input with the tables carried between runs (CLOSE-A's chunking, needs a glue lemma);
    - (c) a compact binary encoding of the prelude produced by a proven encoder.
    M0 measures (c)'s size.
* **M1 — levels (first slice, ≈ 5–8 d).**
  * Mirror `Kernel/Level.lean`: `subst`, `simplify`, `leqCore`/`rest`/`imaxRules`/`byCases` (fuel 10000),
    `leq`, `isEquiv`, `isNeverZero`, `zeronessOf`, `instantiateLevelParams`, `allParamsDefined`.
  * Representation: levels as nodes in a `Buf` arena (tag word + child indices), names as interned `UInt64` ids.
  * Refinement relation `LvRel arena i l` ("node `i` of the arena encodes `l`").
  * Lemmas `nk_leq_sound : nkLeq a i j = some b → LvRel a i l → LvRel a j r → Level.leq l r = some b`, and one per
    function.
  * Pure, first-order, fuel-bounded functions with `Option` results: the smallest complete exercise of the method
    (arena encoding, partial refinement, fuel matching).
* **M2 — expressions (≈ 15–25 d).**
  * Expr arena; `instantiate`, `abstract`, `lift`, `hasLooseBVars`, `instantiateLevelParams`, `annotate` (let
    elimination).
  * `ExprRel` over the arena; lemmas per function against `ExprOpsC`.
* **M3 — core (≈ 30–50 d).**
  * whnf / infer / defeq, only the arms M0 lists, at the SAME fuel discipline (`checkFuel = 100000`), so that
    `nk`'s answer is con-leche's answer, not merely "a" correct answer.
  * Each `nk` call returns `none` where con-leche would consult its memo in a way `nk` cannot mirror.
* **M4 — declarations without inductives (≈ 10–15 d).**
  * Phases A and B for def/thm/opaque/axiom/quot plus the Nat-op pins.
  * Lemma: `nkFold` accepting ⇒ `InstallRun` and `∀ i, GroupChecked` (hence `checkDecls … = .ok`, via
    `checkDecls`' own unfolding: the two phases are `foldlM`s).
* **M5 — inductives (≈ 25–40 d).**
  * Recognition, telescope, positivity, recursor and rule generation, struct projection tables.
  * Only the block shapes M0 lists. A block of an unlisted shape makes `nk` reject.
* **M6 — assemble (≈ 10–15 d).**
  * `nk_sound`; `nkCheck` compiled by nano (needs packed output / per-buffer κ if the code exceeds 2^21 bytes: CLOSE-A
    §5 estimates several MB);
  * the per-program `Ev = Lean value` certificate for `nkCheck` (as `Cert.sem_C`/`C_lean` for C);
  * the machine theorem: running the code answers 1 ⇒ `PreludeOk`.

**Total**: ≈ 100–160 d of one agent. CLOSE-A's option B estimate was 100–185 d; narrowing to the prelude's arms and
shapes trims the top. The proofs dominate. Slow, steady pace: M0 and M1 first, then re-estimate.

## 3. Differential testing against the con-leche binary on tinyg

Three levels, each automated, each run in CI style on every `nk` change.

1. **Function level** (from M1).
   * A Lean harness (`#eval`, interpreted, or a compiled test exe) runs con-leche's function and `nk`'s mirror on the
     same inputs and compares `decode (nk (enc x))` with `f x`:
     - the inputs are every level / expr / defeq query that con-leche's instrumented run (M0) logs on tinyg ++
       preludeX;
     - plus random terms, and mutations of logged queries.
   * Any `some` answer that differs is a soundness bug (the lemma would be false).
   * `none` answers are counted: completeness on tinyg must reach 100% before M6.
2. **Declaration level** (from M4).
   * Per declaration of tinyg ++ preludeX: accept/reject and a structural hash of the installed constant (type, value,
     generated recursors), `nk` vs con-leche (`Cached.checkDecls` on the prefix).
   * CLOSE-A's reader already compares structural hash rows byte for byte.
3. **Whole run** (from M6).
   * `nkCheck` as nano machine code (nanorun, then QEMU/Sail) on tinyg vs `con-leche --verified` (2837 constants
     accepted).
   * Negative controls:
     - the swapped-motive `bool_sep` variant (con-leche rejects it, `nk` must too);
     - the false `nrec_succ` variant;
     - 100 single-byte mutations of tinyg (the verdicts must agree, and `nk` must never accept where con-leche
       rejects).

## 4. Risks

* **R1: fuel and order fidelity.** con-leche's answers depend on its exact fuel and dispatch order. `nk` must match
  them where it answers. The partial form helps: `nk` may stop earlier, never later.
* **R2: memo.** con-leche's cached core threads `CState` (memo tables). For `nk`'s refinement, results must not
  depend on memo contents. Either:
  - (a) con-leche already proves memo transparency (an invariant `CSOK…` appears in the soundness proofs; M0 checks
    whether a result-level lemma exists); or
  - (b) refine against the run with an EMPTY memo at each call, if con-leche's semantics allow (phase B already
    starts every record from `{}`).
  This is the main unknown; it is resolved in M0 before M1's proofs.
  **Resolved by design (2026-11-30).**
  * `CState` (`Cached/StateC.lean:102`) memoizes:
    - `whnfCore` (two modes), `whnf`, `infer`, `inferIO`, `defeq`, `annot` and `lsimp` results;
    - constant types and values and rule right-hand sides at level instances, all in `Std.HashMap`s;
    - `flushC` clears them at fixed points.
  * Because the core is fuel-bounded, a memo hit can answer where a fresh run at the remaining fuel would not.
    Transparency would need a fuel-monotonicity theorem that I did not find.
  * So `nk` MIRRORS the memo: functional association maps with the same lookup / insert / flush points. The
    refinement relation includes `MemoRel` (each `nk` map relates entry-wise to con-leche's map).
  * HashMap facts are used only through `get?`/`insert`/`{}`; to be checked that no code iterates a memo.
  * Cost: memory, bounded by the same flush points.
* **R3: input size** (8 MB vs the 2^20 Spec bound): an owner decision in M0 (§2).
* **R4: code size and memory.** nano has a bump allocator and no GC. M0 measures con-leche's total allocation on tinyg.
  If it is too large for the proven RAM window, `nk` needs arena reuse between declarations (natural: each record is
  checked from a fresh state).
* **R5: con-leche moves.** Pin to `3b37939f`. Any con-leche update re-runs §3 and may break lemmas.

## 5. First slice (approved by the coordinator 2026-11-30: M0 + M1, slowly; R3 waits for the owner; Spec/ untouched)

* M0's arm/shape log on tinyg ++ preludeX (instrumented local con-leche copy). The R2 question is answered with it.
* M1's `nkLeq`/`nkIsEquiv` in the subset, with the arena encoding, `LvRel`, and the two refinement lemmas.
* M1's differential test on every level comparison con-leche performs on tinyg.


## 7. Goal widened (owner, 2026-11-30): check ALL our proofs, as a coverage ladder

The design is unchanged: per-function partial refinement of con-leche's cached checker, so `nk` may give up and its
coverage grows monotonically. The target theorem generalises from the prelude to any export:

```
nkCheck bytes = true → ∃ ds env, parse bytes = .ok ds ∧ Cached.checkDecls .verified pins ds = .ok env
```

`model_exists` then gives the model for that export.

**The ladder.** Each rung is a differential-test target and a coverage number (§3):

| rung | input | declarations | status |
|---|---|---|---|
| L1 | the prelude (`closePre tinyg`) | 2451 decls, 2837 constants | first target (milestones M0–M6 above) |
| L2 | growing slices of the Joint export | dependency-closed prefixes of `Joint.nano_correct`'s export: the bridge, then Nano/Expr, then Spec/Arm | after L1 |
| L3 | the full final-theorem exports | `nano_correct` / `nano_close` / `nano_theorem*` | last |

**Measured: the `nano_correct` export** (the one SECOND-OPINION / check 7 ran; leanexport, 2026-11-30):

| quantity | L1 prelude (tinyg) | L3 `nano_correct` export | factor |
|---|---|---|---|
| bytes / lines | 8.0 MB / 155,804 | **777 MB / 14,036,137** | ≈ 97× |
| declarations | 2443 | **41,839** (17,653 def, 23,639 thm, 533 inductive blocks, 7 opaque, 3 axiom, 4 quot) | 17× |
| expr nodes (hash-consed DAG) | ≈ 138 k | **≈ 13.4 M** (app 11.1 M, lam 1.38 M, forallE 0.70 M, letE 131 k, proj 6.4 k) | ≈ 97× |
| names | 14,659 | 581,339 | 40× |
| Nat literals | 59 | 198, the largest **65 bits** | — |
| con-leche native (`--verified`, one export) | 2.2 s, 0.07 GiB peak RSS | **check 65.8 s, 1.58 GiB peak RSS** | ≈ 30× / 23× |

**What L2/L3 need beyond L1.**
1. **Constructs.**
   * 533 inductive blocks against 127. Coverage of the inductive shapes (structures, nested and mutual blocks,
     indexed families from Spec/Arm) is measured by the callgrind run on the full export (running now; §6 method).
   * Nat literals above 64 bits: `reduceNat` and `litToCtorIfNat` on multi-word naturals. `nk` needs limb arithmetic
     on `Buf`s (CONLECHE_SUBSET.md G6), proved against `Nat` ops.
   * More `letE` (annotate) and projections; the same code paths, more volume.
2. **Input size.**
   * 777 MB against Spec's `StartCorrect.inputSmall` (2^20 bytes): ≈ 740× over. Chunking with the checker state
     carried between runs is not viable, because the state is the whole environment (≈ GBs).
   * L3 needs a STREAMING input interface in the spec (read the next block of the export from the machine), or one
     much larger input bound. This is an owner/Spec decision (R3, now required for L2/L3; L1 needs it too at 8 MB).
   * A compact binary pre-encoding of the export by a proven encoder could cut the size by perhaps 3–5× (ndjson is
     verbose), but not by 740×.
3. **Memory.**
   * con-leche peaks at 1.58 GiB for this export.
   * nano has a bump allocator with no reclamation, inside the proven RAM window (the ARM machines' window is
     `0x80000000..0xC0000000`, 1 GiB).
   * L3 therefore needs either:
     - (a) a compact `nk` representation: arena words instead of Lean objects (likely 3–5× smaller than con-leche's
       heap: no headers, no hash-map slack, names interned); or
     - (b) reclamation at declaration boundaries: phase B checks every record from a fresh state, so per-record
       scratch can be dropped and only the environment kept; or
     - (c) a larger proven RAM window.
   * (a)+(b) is the plan. The environment itself (≈ 13.4 M nodes × ≈ 4 words × 8 B ≈ 430 MB) fits, but not with
     room for copies.
4. **Run time.**
   * con-leche natively: 66 s.
   * nano code is unoptimised; estimate 10–100× slower, i.e. 10 min to 2 h per export on hardware, and much longer
     under nanorun/QEMU. Acceptable for a once-per-release check.
   * The differential tests (§3) run per declaration, so they can be sharded.

**Effect on the plan.**
* M0–M6 (L1) stand.
* New milestones after M6:
  - **M7** (L2): multi-word Nat; the remaining inductive shapes from the L3 coverage run; declaration-boundary
    reclamation. Differential runs on growing dependency-closed slices of the Joint export.
  - **M8** (L3): streaming input (needs the Spec decision); a full run per final theorem against
    `con-leche --verified`.
* M7 and M8 are not estimated until the L3 coverage run is in. A first guess is +40–80 d, mostly M7.

## 6. Status

### M0, part 1: function coverage on tinyg (2026-11-30)

**Method.**
* `valgrind --tool=callgrind` on the UNMODIFIED native `con-leche --verified --jobs=1 tinyg.ndjson`
  (con-leche 3b37939f, Lean 4.35.0-rc3), so no source instrumentation was needed.
* The incoming call counts are aggregated per compiled function.
* Raw data: `Testing/depfree/m0/calls.json` (name → calls) and `uncalled.json`.
* Natively: 2.2 s, peak RSS 0.07 GiB, 2443 declarations accepted. Under callgrind: 10.6 G instructions.

**Coverage.** 687 of the 910 con-leche functions compiled into the binary are called (closures excluded):
* `Cached_*`: 139 of 174;
* `Frontend_*`: 92 of 159;
* `Driver_*`: 22 of 89.

**Fires** (calls):

| area | functions and call counts |
|---|---|
| whnf | `whnfCoreStepI` 118,725; `whnfStepI` 23,757; `unfoldDefinitionI` 95,684 |
| defeq | `quickDefEqI` 82,446; `defeqOffsetI` 53,782; `defeqBodyI` 49,706; `lazyDeltaReductionI` 16,174 |
| Nat literals | `reduceNatI` 88,915; `litToCtorIfNatI` 12,929 |
| infer | `inferSpineI` 72,478; `inferBodyIOI` 9,477; `inferBodyI` 7,455; `annotateBodyI` 5,033 |
| projections | `reduceProjCoreI` 26,224; `projCertI` 10,788 |
| iota | `iotaRecI` 8,471; `iotaCertsIAux` 32,064 |
| irrelevance | `propIrrelI` 33,125; `proofIrrelI` 135; `stuckIrrelI` 137 |
| structure certificates | `structEtaCertI` 270; `structUnitCertI` 133 |
| levels | `Level.simplify` 62,991; `Level.isEquiv` 16,055; `Level.leqCore` 15,061; `Level.leq` 322; `imaxRules` 53; `byCases` 83 |
| declarations | `checkPending` 2,295; `checkDeclC` 149; `checkBlockKS` 124 (inductive blocks); `checkBasisDeclC` 5; `certifyNatEqs` 7; `checkDivModPinF` 7 |
| inductive installation | nested positivity (`nestPos`, `Expr.nestOcc*`); struct field sorts |

**Never fires on tinyg** (89 checker-side functions; `nk` may implement these as `none`):
* `strLitToConstructor`: string literals are only type-inferred, never unfolded;
* the reduce-op pins (`ofReduceOp`, `ofReducePinA`, `reduce*PinGuard/Stored`, `checkReducePinF`), `trustCompilerOkF`;
* `checkShapelessS`; `projIndexedStructLike`; `structEtaProjCertsI`; `whnfTelescope` in the sum telescope;
* `Expr.mentionsConst*` / `mentionsAnyConst` (the non-nested positivity path);
* `checkOpaqueValC`, `checkThmValC`, `checkDefnValC`: these cached-path names do not fire, because phase A defers and
  phase B's `checkPending` does the work;
* error-message builders.

**Conclusion.** The prelude exercises almost the whole core (whnf, infer, defeq with all certificate families, iota,
projections, Nat literals) and the inductive installer, nested positivity included.
* Narrowing to "what the prelude uses" trims the edges: strings, reduce-op pins, shapeless blocks, indexed
  structure-like projections.
* It does not trim the core. The M3 and M5 estimates stand.

**Next in M0.**
* Arm-level counts inside the big matchers (callgrind sees functions, not match arms): a `dbg_trace` copy of
  `CoreC.lean`, only if M3 needs it.
* The memo-iteration check for R2.
* The total allocation for R4 (`--tool=massif`, or the RSS above: 0.07 GiB peak).

### M1 design note: no general recursion in nano's subset (2026-11-30)

**The constraint.**
* nano's subset has tail self-calls only, inside fuel loops (`CONTINUE`, EXPR.md §1).
* Calls to OTHER defs are fine; non-tail self-recursion is not.
* Every tree-recursive con-leche function therefore needs a loop form.

**Two techniques, both first-order.**
1. **Bottom-up tabulation over the arena.**
   * The arena is append-only and children are pushed before parents, so `child index < parent index` always holds.
   * A function defined by structural recursion becomes ONE forward pass `k = 0, 1, …, size-1` filling a parallel
     result `Buf` (`res[k] := F(node k, res[children])`).
   * This covers `simplify`, `subst`, `allParamsDefined`, `isNeverZero`, `instantiateLevelParams` and, in M2,
     `instantiate`/`lift`/`hasLooseBVars`.
   * Proof: a loop invariant `∀ j < k, Rel (res[j]) (f (decode j))`, one induction.
   * Cost: every node is computed, not only the reachable ones. The arena per query is small, so this is fine.
2. **Explicit work stack** for genuinely branching recursion (`leqCore`: the `max` arms make two dependent calls;
   later `whnf`/`infer`/`defeq`).
   * Frames live in a `Buf`; continuations are defunctionalised into tags.
   * The fuel is con-leche's own fuel, so the step count matches.
   * Proof: a simulation between the stack machine and the recursive definition (a frame-stack invariant).
   * This is the expensive part, and M1's `leqCore` is its pilot.
* `Int` offsets (`leqCore`'s `diff`) are encoded as `UInt64` with a bias of 2^63. All diffs stay within ±fuel.

**Decision point after M1.** If the explicit-stack proofs cost much more than direct structural proofs, extend nano's
subset with non-tail recursion on fuel (CONLECHE_SUBSET.md G5: front 5–10 d, proof 10–15 d), compiler side, before M3.
M1's measurements decide it.
